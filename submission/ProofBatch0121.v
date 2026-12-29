From Candidate Require Import ProofBatch0084 ProofBatch0091 ProofBatch0092 ProofBatch0093 ProofBatch0080 ProofBatch0090 ProofBatch0034 ProofBatch0067 ProofBatch0014 ProofBatch0018 ProofBatch0007 ProofBatch0003 ProofBatch0054 ProofBatch0058 ProofBatch0001 ProofBatch0000 ProofBatch0021 ProofBatch0083 ProofBatch0066 ProofBatch0022 ProofBatch0024 ProofBatch0039 ProofBatch0004 ProofBatch0120 ProofBatch0013 ProofBatch0057 ProofBatch0011 ProofBatch0086 ProofBatch0035 ProofBatch0077 ProofBatch0006 ProofBatch0002 ProofBatch0046 ProofBatch0085 ProofBatch0089 ProofBatch0023 ProofBatch0073 ProofBatch0038 ProofBatch0072 ProofBatch0040 ProofBatch0064 ProofBatch0012 ProofBatch0047 ProofBatch0062 ProofBatch0059 ProofBatch0087 ProofBatch0053 ProofBatch0082 ProofBatch0055 ProofBatch0045 ProofBatch0028 ProofBatch0063 ProofBatch0096 ProofBatch0081 ProofBatch0025 ProofBatch0051 ProofBatch0100 ProofBatch0111 ProofBatch0005 ProofBatch0061 ProofBatch0065 ProofBatch0052 ProofBatch0036 ProofBatch0095 ProofBatch0114 ProofBatch0097 ProofBatch0094 ProofBatch0098 ProofBatch0060 ProofBatch0102 ProofBatch0026 ProofBatch0101 ProofBatch0019 ProofBatch0076 ProofBatch0043 ProofBatch0071 ProofBatch0044 ProofBatch0070 ProofBatch0010 ProofBatch0037 ProofBatch0056 ProofBatch0032 ProofBatch0041 ProofBatch0020 ProofBatch0069 ProofBatch0078 ProofBatch0074 ProofBatch0075 ProofBatch0107 ProofBatch0106 ProofBatch0108 ProofBatch0088 ProofBatch0099 ProofBatch0009 ProofBatch0049 ProofBatch0116 ProofBatch0103 ProofBatch0113 ProofBatch0119 ProofBatch0104 ProofBatch0105.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.

Module QcKC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbDa BBCopy QbRV Qi4 Qb6 Qdg QbQ5 Qau Qj8 Qfb Qb3 Qan QaJ Qc4 QaX Qbe Qap Qb4 Qak QaF QbM Qaj QcO QbQ7 QoC QbB Qa4 QQ QbQ6 QaL QUf QTL QE0 QbP Qcm QbQ4 Qab QjZ Qai Qcz QaE QnH QJ QcKB Qkt QcK7 Qaa QaR QN QG Qat Qlx Qad Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Lemma Yi0Z input ctxt s0 k a u v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->
Ymr a v ->eval a Yaq=Some(ValWord(n2w v)) ->
evaluate(YA,a)=(None,u) ->mapped a ->Y8 a ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
Ydw a u ev rec/\Yad u ev.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap.
pose proof(YcD a ev rec L)as Lo.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- exact(Yg7T input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap Lo L Buf Arena
(YRP start a M(Yae guestAst _ s0 D)Site)Body).
- destruct(YuG a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+exact(Yg7N input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg7N input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg7K input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg7Q input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap Lo L Buf Arena Lc Gc Gc2 Alc Rfc Body).
- pose proof(YfNS a u ev rec Fetch Ma Fr Gap L Buf Arena Body)as B.
split;[exact B|].
destruct(YfVK a u Ma Arena Fetch Body
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
- exact(Yg7D input ctxt s0 k a u rev ev rec D Site Fetch Ma Fr Gap L Buf Arena Body).
- destruct(Ye4U a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+exact(YfOY true a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
+exact(YfOY false a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
Qed.

Lemma Yi0a input ctxt s0 k lower head x y j pc(b:word 8)
bs tx msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->lower<=clock y ->
source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->
~YbS(dec_clock x)y j ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
Ymr(Ybm(Ya5(dec_clock x))pc)(w2n b) ->
w2n YG<=w2n bs ->Y7 x bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->
YbR start y/\Ynr bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge R Prefix.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
split.
- refine(YgC7 input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(Yi0Z input ctxt s0 k _ u(w2n b)ev rec D M Site Test Fetch Call Ma Arena Live Buf Fr Gap).
- pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qcm.YeQ x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(YlR _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(YnJ _ _ _(proj1 Mi)Run W)as[Finish|(q&u&byte&cost&Q&_&Call&_&End&_)];[contradiction|].
rewrite Pc in Q;injection Q as<-.
set(a:=Ybm(Ya5(dec_clock x))pc)in*.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yer x a ev rec eq_refl Live)as Entry.
pose proof(YcD a ev rec Entry)as Small.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:Y8 a)by exact(Ymq start x Yca lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(proj1(Yi0Z input ctxt s0 k a u(w2n b)ev rec D M Site Test Fetch Call Mi Arena Entry Buf Fr Gap))
as((Et&More) &Obs).
pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0L u y bs tx msg fence first End _).
refine(Yi0E bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(Yip x a ev rec _ eq_refl Spill)))Nest(proj1 Et)(proj1(proj2 Et))Obs _
(Yi0L x a bs tx msg fence first eq_refl Keys)).
pose proof(Ya1 x a bs tx msg fence first eq_refl owns R)as Ra.
pose proof Ra as(hp&old&fresh&warm&Hp&Al&Max&_).
destruct(YgFf input ctxt s0 k a u(w2n b)ev rec hp D Site Test
(YRP start a M(Yae guestAst _ s0 D)Site)Mi Arena Entry Buf Fetch Fr Small Gap Hp Max Call)
as(_&Ks&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
intros extra T;exists extra;split;[|auto].
refine(YfUD a u bs tx msg fence first extra owns(w2n bs)T Ra Prefix(N.le_refl _)_ _ _ Dom Be _).
+apply Ks;cbn;tauto.
+apply Ks;cbn;tauto.
+apply Ks;cbn;tauto.
+intros h H addr Low Bound;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;apply Keep;lia.
Qed.

Import HostMemory.
Definition Yi0b {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->
(YbS(dec_clock x)y j \/exists pc(b:word 8),
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\
YpZ(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53/\~Yi0V b/\
~Ymr(Ybm(Ya5(dec_clock x))pc)(w2n b)) ->
YbR start y/\Ynr bs tx msg fence first y.

Theorem Yi0c input ctxt s0 k lower head bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop) (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
(forall x,Live x ->Y7 x bs tx msg fence first owns) ->
Yi0b start head lower bs tx msg fence first Live ->
Yi0X start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Sponge Prefix Tables Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbS(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&Bad&J&Ji&Data&Ar)];[contradiction|].
destruct(classic(Ymr(Ybm(Ya5(dec_clock x))pc)(w2n b)))as[Test|Not].
- exact(Yi0a input ctxt s0 k lower head x y j pc b bs tx msg fence first owns
D U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge(Tables x Lx)Prefix).
- apply Other;right;exists pc,b;tauto.
Qed.
End QcKC.

Module Q1q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnY Qeo BBPc QbRV Qi4 QMM QiF Qdg Qj8 Qfb Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak QaF QbM Qaj QcO QbB Qa4 QQ QaL QbP Qjo Qcm QeF Qab QjZ Qai QaE Qzm Qcu QAt QJ Qkt QcK7 QcKC Qaa QN QbQ2 Q89 Qi5 QG Qat Qtn.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Lemma payment_rejected {F}(a u:state 64 F)ev rec(b:word 8):
Yuc a b \/YtV a b ->
eval a Yaq=Some(ValWord(w2w b)) ->
mapped a ->YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->
Yad a ev ->evaluate(YA,a)=(None,u) ->
Ydw a u ev rec/\Yad u ev.
Proof.
intros[Early|Short]Fetch M Fr Gap L Buf Call.
- exact(conj(Yfg5 a u ev rec b Early Fetch M Fr Gap L Call)
(Yfg6 a u ev rec b Early Fetch M Fr Gap L Buf Call)).
- pose proof Short as(other&Active&Test).
pose proof(proj1(proj1 L))as Ev;unfold YF in Active,Ev;rewrite Ev in Active;injection Active as<-.
pose proof(Yg43 a u ev rec b M Fr Gap L Test Fetch Call)as B.
split;[exact B|].
destruct(Yg70 a u b M Short Fetch Call
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
Qed.

Lemma Yi0d(b:word 8):
YpZ(w2n b)=false ->w2n b<>86 ->w2n b<>87 ->w2n b<>53 ->~Yesp b.
Proof.
intros Bad J Ji Data.
unfold YpZ,YdDO,YdCe in Bad.
repeat rewrite orb_false_iff in Bad.
repeat rewrite N.eqb_neq in Bad.
destruct Bad as((Ex&Sw) &NotSwap&Push&Effect).
intros[C|[P|[S|[D|[([] &Jump)|([] &X)]]]]].
- change(Yws YcH 3(w2w b)=false)in Effect;congruence.
- apply andb_false_iff in Push;destruct Push as[H|H];apply N.leb_gt in H;lia.
- apply andb_false_iff in NotSwap;destruct NotSwap as[H|H];apply N.leb_gt in H;lia.
- contradiction.
- exact(Ji Jump).
- exact(J Jump).
- exact(Sw X).
- exact(Ex X).
Qed.

Import HostMemory.
Definition Yi0e {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->
(YbS(dec_clock x)y j \/exists pc(b:word 8),
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\
let a:=Ybm(Ya5(dec_clock x))pc in
~YeJ a b/\YgFh a(w2n b) /\~Ymr a(w2n b) /\
reached driver head YA a/\
exists u,evaluate(YA,a)=(None,u) /\y=YjJ(dec_clock x)u pc) ->
YbR start y/\Ynr bs tx msg fence first y.
Theorem Yi0f input ctxt s0 k lower head bs tx msg fence first Inv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->
Yi0e start head lower bs tx msg fence first Inv ->
Yi0b start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.

intros Cases;specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbS(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&Bad&J&Ji&Data&Ar&Read)];[contradiction|].
set(a:=Ybm(Ya5(dec_clock x))pc)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yck head x Past)as Visit.
destruct(Qcm.YeQ x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Inside))as Mi.
destruct(Yg6b _ head(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q&u&Q&Site&Call&End)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaN YI Ybv mid)as(j' &J').
apply(YD3(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
destruct(classic(Yuc a b \/YtV a b))as[Reject|OK].
2:{ assert(No:~YeJ a b)by(intros[Price|R];[exact(Yi0d b Bad J Ji Data Price)|contradiction]).
pose proof(YgCu a b(fun H=>Ar(or_introl H)) (fun H=>Ar(or_intror(or_introl H)))
(fun H=>Ar(or_intror(or_intror H)))No)as K.
apply Other;right;exists pc,b.
exact(conj Pc(conj Fetch(conj No(conj(YgFi a _ Read K)(conj Read(conj Site(ex_intro _ u(conj Call End)))))))). }
split.
- refine(YgC7 input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros v Here E Ma Arena ev rec Live Buf Fr Gap.
exact(payment_rejected a v ev rec b Reject Fetch Ma Fr Gap Live Buf E).
- subst y.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yer x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Site))as Ma.
destruct(payment_rejected a u ev rec b Reject Fetch Ma Fr Gap Entry Buf Call)
as((End&Obs) &_).
pose proof(proj1 End)as(Et&Ct&_);pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0L u(YjJ(dec_clock x)u pc)bs tx msg fence first eq_refl _).
refine(Yi0E bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(Yip x a ev rec _ eq_refl Spill)))Nest Et Ct Obs _
(Yi0L x a bs tx msg fence first eq_refl Keys)).
assert(Pr:YeJ a b)by(now right).
intros owns R;exists owns;split;[|auto].
exact(proj1(YfMf a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr
(YcD a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End Q1q.

Module Qso.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qi4 QfY QiF Qdg QY QaJ Qc4 QaX Qbe Qb4 Qak QaF QoH QbB Qa4 QaL Qjo QaE Qcu QJ Qac Qag Qmq Qkt Qiv Q1q QN Qat Qba Qlx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Definition payment_history {F}(Live:state 64 F->Prop)head x:=Live x/\live_history Live head x.

Lemma Yi0g {F}(Live:state 64 F->Prop)head x:
live_history Live head x ->live_history(payment_history Live head)head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run(conj La H)_).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.

Definition Yi0h {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->
(YbS(dec_clock x)y j \/exists pc(b:word 8),
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\
let a:=Ybm(Ya5(dec_clock x))pc in
~YeJ a b/\List.In(w2n b)Yfw/\~Ymr a(w2n b) /\
reached driver head YA a/\
exists u,evaluate(YA,a)=(None,u) /\y=YjJ(dec_clock x)u pc) ->
YbR start y/\Ynr bs tx msg fence first y.
End Qso.

Module QcKD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QxK Qiq Qbg QbHh QbEg QbMM QbHa QbHw QT Qah QNW Qax Qb98 Qzu Qan QaJ QcY Qdx Qva Qh3 Qt1 QQ Qab Qai Qcz QfM QiA Qaf QfW QJ QaV Qag QJ8 Qaa QN Qa2 QG Qav Qae QbJg QbML QC3.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Local Definition leaf_site:=Y1a(strlit "ws_account_leaf").
Local Example leaf_excluded:
forallb(YaG leaf_site YlV)(functions guestAst)=true/\
forallb(YaG leaf_site Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example nibble_same:
forallb(Qah.entry_ok YOy Yf5O)(functions guestAst)=true/\
Qah.keeps_key YOy Yf5O YvI=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yi0i input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YvI s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yz ->
YlB sp(globals s) ->lower<=clock t ->
evaluate(YvI,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(Arena:Y8 s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(YkR leaf_site start s YvI lower(proj1 leaf_excluded)(proj2 leaf_excluded)
eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp&fp&top& (H&_) &_&L&_).
destruct(Yhxx input ctxt s0 k sys YvI s D Sys Path)as(bs&nib&G&N&Below).
assert(Nib:forall p u,reached YvI s p u ->FLOOKUP(globals u)YOy=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(Yak _ _(proj1 nibble_same)_ _ _ _ C(proj2 nibble_same)A));exact N. }
assert(Fl:YjA(Yks 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n YG<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n Yz<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n Yz).
{ rewrite(YCv sys s _(YP _ _(proj1 M)_ _ Sys)Path),Base in G;injection G as<-;exact BsBound. }
refine(Yfot s t a nib _ 0 C ltac:(lia)ltac:(lia)Top Nib Fl
(YfwP start s M B Root)_ Run Logic.I).
refine(witness_decoder_high start s a sp M B(YZg input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(Ywc _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(YkR YG5 start u YvO lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(Yn _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem Yi0j input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yz ->
YlB sp(globals s) ->lower<=clock t ->
evaluate(Yh guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys Path))as C.
cbn[Yh guestFn_ws_storage_root_of body]in Run.
destruct(Ywr _ s s t _ _ _ _ _ v(lr0 _ _)Run)
as(b&ls&rt&val&z&last&En&Body&L&Post& ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YvI,One)))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys YvI(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_=>
pose proof(Yf5 _(YbQ 8)q ltac:(vm_compute;reflexivity)
y last _(Yc2 _ _ _ _ C L)Post)as Data;
change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)
end.
exact(Yi0i input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.

Theorem Yi0k input ctxt s0 k sys x t sp lower v base floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YIY x ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yz ->
YlB sp(globals x) ->lower<=clock t ->
evaluate(YIY,x)=(Some(panSem.Return v),t) ->
scratchStart<=floor ->w2n sp<=floor ->
YfwS x sp lower floor ->Yfil x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Path))as Mx.
pose proof(YfhY x y YIY sp site Mx Ptr(proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ At)(QiA.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(YaO _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K(N.le_trans _ _ _ Time T)Body)].
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(Yc2 _ _ _ _(proj1 Mx)At)En Fn)as ->.
intros a A;exact(Yi0j input ctxt s0 k sys _ z sp lower val base D M B Sys
(Yn _ _ _ _ _ _ Path Call)U P Base Limit K(N.le_trans _ _ _ Time T)Body a
(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End QcKD.

Module QcKE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbHo QbEi QbHa QbHu QT QNW Qfb QbHt QaJ Qh3 QQ QiA Qaf QJ Qaa QN Qa2 QG QKJ Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Lemma Yi0l input ctxt s0 k sys s t bs args b ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->reached QG.entry_call start main sys ->reached main sys YIY s ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->
forall site x,lreach YIY s site x ->
QJ.entry_call x(strlit "trie_lookup")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->
Yu2 x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(Yn _ _ _ _ _ _ Path(Yac _ _ _ _ L))as Site.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys Site))as C.
destruct(Yhxx input ctxt s0 k sys site x D Sys Site)as(bs' &nib&B&N&Bound).
rewrite(YCv sys x _(YP _ _(proj1 M)_ _ Sys)Site),G in B;injection B as<-.
assert(Fn:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(Yh guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Yfid(set_locals ls(dec_clock x))t v nib C N ltac:(lia)Run)as(_&Keep).
intros a A;change scratchStart with(w2n Yz)in A;exact(Keep a ltac:(lia)).
Qed.

Theorem Yi0m input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->
Yfig h rec ->YOI h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run(Ms&_)Bank.
destruct(proj1(proj2(proj1 Bank)))as(base&cap&top&_&_&Ptr&Bound&_).
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfv,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Ms)En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ L)(QiA.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(Yfhe(set_locals ls(dec_clock s))top(w2n rec)Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(Yn _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena&Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call(or_introl Root)Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_introl Trie))Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_intror Hash))Entry Body).
- intros a A;exact(Yi0l input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
(Yn _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a
(N.le_trans _ _ _(YcD s ev rec(proj1 Bank))A)).
Qed.
End QcKE.

Module QcKF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QbHo QT Qah Qkv Qb3 QaJ Qap QbM Qaj Qa9 QwN QEe Qkb QcJt QdH QQ Qab Qc8 QJ Qac Qag Qaa QN Q1p QG Qaz Qby Qsu QUG QWR QGL Qfb QY QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.

Definition storage_read_frames(s:S)(ev rec:word 64):=forall h,
reached YA s(Yh guestFn_op_sload)h ->Yl h=Yl s ->
forall bs pl rows n bo arr tx log builder msg fence first a b,
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
YOI h rec bs pl rows n bo arr tx log builder msg fence first ev.

Theorem Yi0n input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->
evaluate(YA,s)=(None,t) ->Yay s ev rec ->Yad s ev ->
YH ev ->w2n rec+104<=w2n ev ->Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
storage_read_frames s ev rec ->qbb s ev rec t/\Yj t ev 112=Yj s ev 112.
Proof.
intros D start Site Fetch Run St Buf Fr Gap L Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Handler:forall h z r,reached YA s(Yh guestFn_op_sload)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sload,h)=(r,z) ->Yaf r ->
qbb s ev rec z/\Yj z ev 112=Yj s ev 112).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(YgV s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(YoB s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u A;pose proof(Yn _ _ _ _ _ _ At A)as R.
destruct(Ylp input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key. }
pose proof(YhzO h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh
(proj1(proj1(proj1(proj1 Live))))Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia)Space All Order
(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)
(conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live))Body Flow)as(((Stack&Obs) &Bz) &Slot).
split;[|unfold Yj;rewrite<-(f_equal memory E:memory h=memory s);exact Slot].
refine(conj(conj Stack _)Bz).
intros addr W;rewrite(Obs addr W);exact(proj2(proj1 Live)addr W).
}
split.
- refine(Yhyl s t ev rec 84 ltac:(cbn;tauto)Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(Y6k s ev rec Fr Gap St)as(_&Hand&_).
refine(YVg YA s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(YcD s ev rec St)Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack&Obs) &Bz) &Slot).
destruct(Y6k z ev rec Fr Gap Stack)as(_&_&Cells).
unfold Yj in Slot;now rewrite<-Slot.
Qed.
End QcKF.

Module QcKG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QbMN QbHv QbHw QT QNW QcKD QcKE Qau Qfb Qb3 QaJ Qaj QcKF QQ Qai Qaf QJ QaV Qaa QN QG Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yi0o lower(s:S)(ev rec:word 64):=forall h,
reached YA s(Yh guestFn_op_sload)h ->Yl h=Yl s ->YfwV h lower.

Theorem Yi0p input ctxt s0 k(s t:S)ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->evaluate(YA,s)=(None,t) ->
lower<=clock t ->Yay s ev rec ->Yi0o lower s ev rec ->storage_read_frames s ev rec.
Proof.
intros D start U P Sys Run Time Live Cache h Body E bs pl rows n bo arr tx log builder msg fence first a b L.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs0&Ts&_).
rewrite(YCv s h _(YP _ _(proj1 M)_ _ Sys)Body)in Bs0.
assert(EndTime:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
pose proof(YfwW start _ rec lower M Base
(Yn _ _ _ _ _ _ Sys Body)U P(Cache h Body E))as Writers.
pose proof(Yfij start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ EndTime(YaO _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>Yfim input ctxt s0 k x(w2n rec)D
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(YcD s ev rec Live)(Yi0k input ctxt s0 k s x z sp lower v bs(w2n rec)
D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End
(YcD s ev rec Live)Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yi0m input ctxt s0 k s _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
exact Frames.
Qed.
End QcKG.

Module Qvr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QbHo QT Qah Qkv Qb3 QaJ Qap QbM Qaj Qa9 QwN QEe Qkb QcJt QdH QQ Qab Qc8 QJ Qac Qag Qaa QN Q1p QG Qaz Qby QcJj QcKG QNW QbMQ Qrf Qai Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Y1g(start s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first a b,
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b/\
YNU start(Yl s)bs pl rows n bo arr tx log builder msg fence first.

Theorem Yi0q input ctxt s0 k(s t:S)ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->evaluate(YA,s)=(None,t) ->
lower<=clock t ->Yay s ev rec ->YH ev ->
Y1g start s ev rec ->Yi0o lower s ev rec.
Proof.
intros D start U P Site Run Time St Fr(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&L&Head)h At E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YoB s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ylp input ctxt s0 k s _ _ D Site At)as(block&B&Sk).
rewrite(YCv s h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(TimeS:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
refine(YhyR input ctxt s0 k s h lower D M Site At TimeS U P _).
refine(Yfwq start h bs pl rows n bo arr tx log builder msg fence first Mh Order _).
refine(YgFq start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Mh Rh _ Fr _
ltac:(change sourceBase with 2701131776 in Lo;lia)Space Sk Order _).
- rewrite G;exact(proj1(proj1 St)).
- rewrite G;exact Key.
- rewrite E;exact Head.
Qed.
End Qvr.

Module QcKH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbHo QbHj QbHY QbEh QbHZ QbEi QbHk QT Qa3 Q8J Qfb FirstDirectRows Qvz Qap QFs QbNG Qh3 QaU Qoo Qkb QdH QQ Qa8 Qe8 Qg7 QdW QJ QN Qa2 Qaz Qby Qae.
Import Qab Qsu QZ QY Qbg Qeo QbMw QdP QhT QbY4 QkM QWR Qag QbM Qbq Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(YFd k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.
Import Qao Qj8 QcJt QcJa QcJi QS8.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(Yfv,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition Yi0r {F}(h:state 64 F)(rec:word 64)bs pl rows n bo arr tx log builder msg fence first ev:=
forall site x args b ls rt z v,
lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
sinv bs pl rows n bo arr tx log builder msg fence first ev x ->
Ydw h x ev rec ->
YhyL(set_locals ls(dec_clock x))msg.

Theorem Yi0s {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yaj bs tx ->
YOI h rec bs pl rows n bo arr tx log builder msg fence first ev ->
Yi0r h rec bs pl rows n bo arr tx log builder msg fence first ev ->
qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
qbb h ev rec t/\Yj t msg 32=Yj h msg 32.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames World Live Run Good.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Low:w2n(msg+n2w 32)%w+8<=scratchStart)by lia.
set(Q:=fun y:state 64 F=>qbb h ev rec y/\Yj y msg 32=Yj h msg 32).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y _ Eq _ _(B&Ptr);split;[exact(Ypa h x y ev rec Eq B)|unfold Yj;rewrite(f_equal(@fst _ _)Eq:memory y=memory x);exact Ptr]).
refine(Y0G(Yh guestFn_op_sload)h Q Move YhzI _ M YhzJ r t(conj Live eq_refl)Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold YhzI in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply Ytg;intros x b ls rt o z At(W&Ptr)En Body Flow.
split;[exact(YVm _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(YT9 x ev rec _ Fr Gap(proj1(proj1 W))Low)as(Clear&_&Sx).
exact(eq_trans(proj2(proj2(YB6 _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbQ 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W). }
unfold YhzH in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Keep)En Body Flow.
pose proof(YcD x ev rec(proj1(proj1 W)))as Floor.
destruct(YwS guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
split;[|rewrite<-Keep;apply Words;right;lia].
refine(YBZ h x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Keep)En Body Flow.
pose proof(YcD x ev rec(proj1(proj1 W)))as Floor.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YLw(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G&_&_&_&Words&_).
split;[|rewrite<-Keep;apply Words;right;destruct Order;lia].
refine(YBZ h x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+destruct(YfiK h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(YhH x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YwC)as ->.
split.
2:{ exact(eq_trans(Yhy1(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev v
Mx Fr E K Links Order R' Body)Keep). }
refine(YBZ h x z ev rec Fr Gap _ _(proj1 W)(proj2 W)).
-- intros k In;exact(YbG k _(@YmP F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
-- intros addr A;exact(YfaN(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body addr(N.le_trans _ _ _ Floor A)).
*pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(World site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as Wsite.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YfhN(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
split.
2:{ exact(eq_trans(YhyM(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first v
Mx R' K Order Wsite Body)Keep). }
refine(YBZ h x z ev rec Fr Gap _ _(proj1 W)(proj2 W)).
-- exact(YfiT(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfaR(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v
Mx R' K Order(YcD x ev rec(proj1(proj1 W)))
(YfhX(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)
Mx R' K Order(YcD x ev rec(proj1(proj1 W)))H)Body).
Qed.
End QcKH.

Module QcKI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qid QY QT Qah Qkv Qfb Qb3 Qan QaJ Qap QaF QbM Qaj Qa9 QwN QEe Qkb Qsu QcKF QdH QQ Qab Qc8 QJ Qac Qag QS8 QcKH QUG Qaa QN QG Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yi0t input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->
evaluate(YA,s)=(None,t) ->Yay s ev rec ->Yad s ev ->
YH ev ->w2n rec+104<=w2n ev ->YlU bs pl rows n bo arr tx log builder msg fence first s ->
w2n YG<=w2n bs ->
storage_read_frames s ev rec ->(forall h,reached YA s(Yh guestFn_op_sload)h ->Yl h=Yl s ->
Yi0r h rec bs pl rows n bo arr tx log builder msg fence first ev) ->
Yj t msg 32=Yj s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap(e&rr&a&b&_&_&_& (E0&_) &L)Sponge Frames World.
pose proof St as((A0&_) &_).
unfold YF in E0,A0;rewrite A0 in E0;injection E0 as<-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhyw s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YT9 s ev rec _ Fr Gap St Below)as(_&Hand&_).
refine(YVg YA s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(YcD s ev rec St)Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(YgV s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(YoB s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u A;pose proof(Yn _ _ _ _ _ _ At A)as R.
destruct(Ylp input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key. }
pose proof(Yi0s h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh
(proj1(proj1(proj1(proj1 Live))))Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia)Space All Order
(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh) (World h At E)
(conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live))Body Flow)as(((Stack&Obs) &Bz) &Slot).
refine(YWZ z ev rec _ _ Below Stack _).
unfold Yj in Slot;rewrite(f_equal memory E:memory h=memory s)in Slot.
exact Slot.
Qed.
End QcKI.

Module QcKJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ5 Qjg QbHi QbHj QbT4 QbEi QT Qkv QNW Qvr Qb3 QaJ Qap Qaj QwN QEe Qh3 QdH QQ Qab Qai Q2b Qao QJ Qac Qag QcKH QcJl Qaa QaI QN Qas Qa2 QG Qad QcL.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Definition Yi0u {F}(s:state 64 F)msg:=
forall hp ws item,YbU s hp ws item ->
w2n ws<=w2n msg/\Yav(YhyU msg)item.

Theorem Yi0v input ctxt s0 k lower sys ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->
Yay sys ev rec ->YH ev ->Y1g start sys ev rec ->
Yi0u(Yl sys)msg ->
forall h,reached YA sys(Yh guestFn_op_sload)h ->Yl h=Yl sys ->
forall bs pl rows n bo arr tx log builder fence first,
Yam h bs pl rows n bo arr tx log builder msg fence first ->
Yi0r h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start Site U P Cut St Fr(bs&pl&rows&n&bo&arr&tx&log&builder&other&fence&first&a&b&L&Head)
Gap h At E b1 p1 r1 n1 o1 a1 t1 l1 g1 f1 i1 R1 site x args bd ls rt z v Lex Call En Run _ _.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k sys D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YoB sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ylp input ctxt s0 k sys _ _ D Site At)as(block&B&Sk).
rewrite(YCv sys h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).

pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Yc2 _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(Yfv,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yh guestFn_op_sload)h Yfv(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
refine(YhyX input ctxt s0 k lower sys _ msg D Site(Yn _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(Yn _ _ _ _ _ _ Enter(Yac _ _ _ _ Inside))as ToY.
destruct R1 as(h0&_&_&_&Ptr&_&Bound&_&_&_&Size0&First0&_).
destruct(YgIj h y h0(proj1 Mh)Ptr Bound ToY)as(top&Htop&Grow&Max).
destruct(Head kb Key)as(ws&item&Work&_&Prefix).
destruct(proj1 Prefix)as(oldhp&_&_&_&_&Ready0).
destruct(Gap oldhp ws item Ready0)as(Low&Sep).
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite<-E in Prefix.
pose proof(Yfag(Yl h)h ws item kb bs pl rows n bo arr tx log builder other fence first Prefix ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YZp h bs pl rows n bo arr tx log builder other fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QbHi.YfiJ h bs pl rows n bo arr tx log builder other fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))
Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((_&_& (_&Skx) &_) &Out).
pose proof(proj1(proj2 Input))as Apart.
pose proof(Yfac x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder other fence first
(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(Yfad(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder other fence first
Yco[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))
as(last&Heap&_&Limit&_&Cache).
unfold Yo in Htop,Heap;rewrite Htop in Heap;injection Heap as<-.
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj Low(conj _ Sep))))));lia.
Qed.

Import QY QaF Qan QcKG QcKI QbM Qid.
Theorem Yi0w input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->
evaluate(YA,s)=(None,t) ->Yay s ev rec ->Yad s ev ->
YH ev ->w2n rec+104<=w2n ev ->YlU bs pl rows n bo arr tx log builder msg fence first s ->
w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->Y1g start s ev rec ->Yi0u(Yl s)msg ->
Yj t msg 32=Yj s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap Warm Sponge U P Time Head Apart.
pose proof(Yi0q input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
refine(Yi0t input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first
D Site Fetch Run St Buf Fr Gap Warm Sponge
(Yi0p input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)_).
intros h At E.
refine(Yi0v input ctxt s0 k lower s ev rec msg D Site U P _ St Fr Head Apart
h At E bs pl rows n bo arr tx log builder fence first _).
- rewrite Run;exact Time.
- destruct Warm as(e&r&aa&ak&_&_&_&_&L).
exact(proj1(YoB s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)).
Qed.
End QcKJ.

Module QcKK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbgP QKx QbHi QbHj QbHk QT Qun FirstDirectRows Qvz Qap Qh3 QaU Qoo Qkb QcJt QdH QQ Qa8 Qbc Qe8 Qab QdW Qao QJ QcJy QaI QN Qa2 Qaz Qby.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Theorem Yi0x {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:
let Pass:=fun s t=>YkX s t bs tx msg fence first sel in
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yaj bs tx ->
YhzH f=true ->lreach(Yh guestFn_op_sload)h site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
qbb h ev rec x ->Pass h x ->
(f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(RM:Yam x bs pl rows n bo arr tx log builder msg fence first)
by exact(proj1(P _(proj1 Links))).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Yac _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52) ->Pass x z).
{ intros G W;refine(YhPp x z _ _ _ _ _ _(YKs x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _)_).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct W as[Key|Block];[apply Key|apply Block];right;lia. }
unfold YhzH in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(YwS guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G&W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:YeH f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
destruct(YLw(set_locals ls(dec_clock x))z v(YE bs)C Sx
ltac:(pose proof(w2n_lt tx);lia)Body)as(G&_&_&_&W&_).
exact(Buf G(or_intror W)).
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YwC)as ->.
pose proof(YZp h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfiI h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
refine(Yib x c z bs tx msg fence first _(Yof x c _ _ _ _ _ _ eq_refl)_).
pose proof(Yhzb c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v
ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yit x c fl ev a' b' eq_refl Car)L
Order(YhH x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post&Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+exact(Get eq_refl v eq_refl).
Qed.
End QcKK.

Module QcKL.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QOJ QanM QmY QT QtS Qzu QeA QjV Qao Qac QN Qa2 QbMx Qe6 QEo QJ QQ Qag Qap Qcg QaU Qbq Qae Qoy.
Import Parameters.
Import Qaa Qeo Qab.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.


Lemma Yi0y {F}(h t x z:state 64 F)ev rec site args body ls rt r v:
mapped h ->YH ev ->Ya3 z ev rec ->
evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall p,w2n p+8<=scratchStart ->memory t p=memory z p.
Proof.
intros M Fr St Run Good At Here En Body.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(YQ _ _ _ _ Body Mx)as Mz.
destruct(Yyh Yfy9(strlit "get_storage") (Yh guestFn_op_sload)
YfyA h x site args eq_refl At Here)as(mid&Prefix&Rest).
unfold YfyA in Rest.
apply YgU in Rest;destruct Rest as[[-> ->]|(p&l&ty&w&u&_&_&_&_&Later)].
2:{ exfalso;refine(YmZ _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(YfyA,mid))as[out last]eqn:Exit.
destruct(Yrs _ _ _ _ _ Prefix out last Exit)as(end_&Whole&Same).
rewrite Run in Whole;injection Whole as<- <-.
cbn[YN]in Here;destruct Here as(_&Ha);subst args.
destruct En as(vs&Args&Look&Left).
unfold YfyA in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_&&_)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in*;set(entry:=s)in*end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as<- <-.
destruct(Ys5 tail entry y ev rec 5 result
ltac:(vm_compute;reflexivity)Mz Fr St Post ltac:(destruct result;[exact Good|contradiction]))as(_&_&Words).
intros p Hi;rewrite(f_equal fst Same:memory t=memory y);exact(Words p Hi).
- injection Exit as<- <-;destruct Good.
Qed.
End QcKL.

Module QcKM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QKx QbHo QT Qap QaU Qkb Qsu QcJt QdH QQ Qa8 QwZ Qao QJ QcKK QmS QN Qa2 QEo Qaz Qby Qad QcKL QbNG Qe8 QdW Qkm Qaq Qag QaR Qab.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Definition Yi0z {F}(x z:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):=
forall X,Y7 x bs tx msg fence first X ->
forall b len addr,X b len ->sel b len ->w2n msg+176<=w2n b ->YB b len addr ->
memory z addr=memory x addr.

Theorem Yi10 {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:
let Pass:=fun s t=>YkX s t bs tx msg fence first sel in
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yaj bs tx ->YOI h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
qbb h ev rec x ->Pass h x ->Yi0z x z bs tx msg fence first sel) ->
qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yaf o ->
Yi0z h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
 
set(Done:=Yi0z h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:I t).
2:{ destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(proj2(YhzM I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(Yof h h _ _ _ _ _ _ eq_refl))Q Run Good)).
- intros x z E D B[Prior|Result];[left|now right].
refine(Yib h x z _ _ _ _ _ _ Prior(YhPp x z _ _ _ _ _ _ _ _)).
+intros owns R;refine(YiS x z _ _ _ _ _ owns R D B _ _).
*intros k _;now rewrite(f_equal snd E:globals z=globals x).
*intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank&Prior)En Body Flow.
split;[exact(YVm _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(YDi _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Yib h x z _ _ _ _ _ _ Prior(YhPp x z _ _ _ _ _ _ _(fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(Yti x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank[Prior|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YBZ h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
pose proof(Yi0y h t x z ev rec site args body ls rt o v M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx&Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold YB in Cell;lia. }
left;refine(Yib h x z _ _ _ _ _ _ Prior
(Yi0x sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End QcKM.

Module QcKN.
Import QXd.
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
Import QY QT QU QeZ Qb3 QaJ QZ Qap QaU QgF QQ Qbm QaE QJ Qac Qag Qiu QN QGL Qat Qgy.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Theorem Yi11 {F}(s t:state 64 F)ev rec l op name body:
(exists n,Ygc(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP Yi name=Some([], (body,One)) ->eval s Yaq=Some(ValWord(n2w op)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->
(forall h y o,reached YA s(body)h ->
Yl h=Yl s ->evaluate(body,h)=(o,y) ->
Yaf o ->placeP y ev rec l) ->
evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Route Fn Fetch M Fr Gap WW Call.
pose proof(YiO _ s s t(n2w op)(proj1 M)(reached_root YA s)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }

assert(Action:forall z r,evaluate(dispatcher,Ya0 s(n2w op))=(r,z) ->Yaf r ->
placeP z ev rec l).
{ intros z r Run Fl.
assert(Done:forall h t' o,reached YA s(body)h ->
Yl h=Yl s ->evaluate(body,h)=(o,t') ->
Yl z=Yl t' ->QaU.Yaf o ->placeP z ev rec l).
{ intros h t' o At En Exec End Flow.
exact(placeP_data t' z ev rec l(f_equal(@Yy _)End) (WW h t' o At En Exec Flow)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yzw _ s(Ya0 s(n2w op))z op _ _ rv Route Fn(proj1 M)Hop DL Run)
as(h&t' &value&At&En&Exec&End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(Yzv _ s(Ya0 s(n2w op))z op _ _ exn Route Fn(proj1 M)Hop DL Run)
as(h&t' &At&En&Exec&End).
exact(Done h t' _ At En Exec End eq_refl).
}
set(en:=Ya0 s(n2w op)).
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t(n2w op)kk(proj1 M)Fetch Call W)as(z&j&Cost& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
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

Theorem Yi12 {F}(s t:state 64 F)ev rec l op:
List.In op YAT ->eval s Yaq=Some(ValWord(n2w op)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->
(forall h y o,reached YA s(Yh(YtW op))h ->
Yl h=Yl s ->evaluate(Yh(YtW op),h)=(o,y) ->
Yaf o ->placeP y ev rec l) ->
evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Byte.
exact(Yi11 s t ev rec l op(Yfaw op) (Yh(YtW op))
(YFI op Byte)(YFH op Byte)).
Qed.
End QcKN.

Module QcKO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QkP QKx QbXq Qc7H QbY5 Qc7k QT Qah Qkv Qvr QcKG QgA Qfb Qet QaJ Qap QbM Qaj Qa9 QwN QEe QaU QgF Qkb Qsu QcKF QcJt QdH QQ QbT QbP QsJ Qab Qai Qc8 Qao QJ Qac Qag QcKM QS8 QcKN QUG QeN Qkm Qaa QN Qaq Qa2 QG QkM Qaz Qby.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.

Definition Yi13(s:S)lower bs tx msg fence first ev rec tail:=
let sel:=fun b len=>exists p r,List.In(p,r)((ev,rec)::tail) /\Yev s p b len in
let Pass:=fun x y=>YkX x y bs tx msg fence first sel in
forall g,reached YA s(Yh guestFn_op_sload)g ->Yl g=Yl s ->
forall x z site args body ls rt v,
lreach(Yh guestFn_op_sload)g site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lower<=clock z ->qbb g ev rec x ->Pass g x ->Yi0z x z bs tx msg fence first sel.

Theorem Yi14 input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->
evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->
YH ev ->w2n rec+104<=w2n ev ->Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->Y1g start s ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yad s ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->YeP s t bs tx msg fence first ->
Yi13 s lower bs tx msg fence first ev rec tail ->
xinv ev rec tail l t/\Yeb s t ev rec/\
(forall p,Yec s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Head Nest Buf C Move Get.
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yi0q input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(Yi0p input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached YA s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u R.
destruct(Ylp input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }

assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
destruct(Yi0n input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Fetch Run St Buf Fr Gap L Frames)as(((_&Obs) &_) &_).
set(sel:=fun base len=>exists p r,List.In(p,r)((ev,rec)::tail) /\Yev s p base len).
set(I:=fun x:S=>placeP x ev rec l/\
forall p,YlN ev rec p ->w2n rec<=w2n p ->cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p)).
assert(Handler:forall g y r,reached YA s(Yh guestFn_op_sload)g ->
Yl g=Yl s ->evaluate(Yh guestFn_op_sload,g)=(r,y) ->Yaf r ->Yi0z g y bs tx msg fence first sel/\I y).
{ intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(YoB s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(YgV s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))
by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(intros p u At;exact(Sk p u(Yn _ _ _ _ _ _ Hit At))).
split.
{ refine(Yi10 sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order
(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ Q Act Flow).
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(Yh guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Enter)Run Body)). }
refine(proj2(YhzN I g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order
(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ _ _ _ Q Act Flow)).
- intros x z Eq(B&W);split;[exact(placeP_data x z ev rec l Eq B)|].
intros p Cl Hi Cell;exact(cellP_data x z ev rec p _ Eq(W p Cl Hi Cell)).
- intros site f args Stack Here x body ls rt o z At(Banks&B&W)En Body Good.
split;[exact(YVm _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Banks En Body Good)|].
split;[exact(Y3w _ g ev rec l Mg Fr Gap site f args Stack Here x body ls rt o z At B En Body Good)|].
intros p Cl Hi Cell;exact(YB6 _ g ev rec p _ Mg Fr Gap Cl site f args Stack Here
x body ls rt o z At(W p Cl Hi Cell)En Body Good).
- intros x z Banks(B&W)Keys Words.
split;[exact(proj1(Yha8 x z ev rec l Fr Gap(conj B(proj2 Banks))Keys Words))|].
intros p Cl Hi Cell;exact(YgT1 x z ev rec p _ Fr Gap Hi(W p Cl Hi Cell)Keys Words).
- split;[exact(placeP_data s g ev rec l(f_equal(@Yy _)E)(conj St Place))|].
intros p _ _ Cell;exact(cellP_data s g ev rec p _(f_equal(@Yy _)E)Cell). }
pose proof(Yi12 s t ev rec l 84 ltac:(cbn;tauto)Fetch Ms Fr Gap
(fun g y r Hit E Act Flow=>proj1(proj2(Handler g y r Hit E Act Flow)))Run)as Post.
pose proof(YcD s ev rec St)as Low.
assert(Keep:forall p,Yec s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YEg s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
refine(YVg YA s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap Low Hand _ Run).

intros g y r Hit E Act Flow;exact(proj2(proj2(Handler g y r Hit E Act Flow))addr Clear Above Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,Yev s p base len ->
forall addr,YB base len addr ->memory t addr=memory s addr).
{ intros p rr Member base len Seg addr Cell.
destruct C as(owns&Rt&All).
destruct(All p rr Member base len Seg)as(Own&Floor).
assert(Below:w2n addr+8<=scratchStart).
{ destruct Rt as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold YB in Cell;lia. }
destruct(YT9 s ev rec addr Fr Gap St Below)as(_&Hand&_).
refine(YVg YA s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap Low Hand _ Run).
intros g y r Hit E Act Flow.
destruct(Handler g y r Hit E Act Flow)as(Pass& (Sy&_) &_).
refine(YWZ y ev rec addr _ Below Sy _).
destruct(Yof s g bs tx msg fence first sel E owns Rt)as(Rg&Frame).
rewrite(Pass owns Rg base len addr Own(ex_intro _ p(ex_intro _ rr(conj Member Seg)))Floor Cell).
exact(Frame base len addr Own(ex_intro _ p(ex_intro _ rr(conj Member Seg)))Floor Cell). }
pose proof(YhZU s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcKO.

Module QcKP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ5 Qjg Qb6 QbHi Qrf QbHj QbT4 QbEi QT Qkv QNW Qb3 FirstDirectRows QaJ Qap Qaj QwN QEe Qh3 QdH QQ Qab Qai Q2b Qao QJ Qac Qag QcKJ QcKM QcKO QcJi QcJl QeN Qkm Qaa QN Qas Qa2 QG Qad QcL.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Definition Yi15 {F}(s:state 64 F)(frames:list(word 64*word 64)) :=
forall hp ws item,YbU(Yl s)hp ws item ->
Yav(fun base len=>exists p r,List.In(p,r)frames/\Yev s p base len)item.

Theorem Yi16 input ctxt s0 k lower sys ev rec tail bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->
Yay sys ev rec ->YH ev ->
Ydb sys bs pl rows n bo arr tx log builder msg fence first ev a b ->
YNU start(Yl sys)bs pl rows n bo arr tx log builder msg fence first ->
Yi0u(Yl sys)msg ->
Ycp sys bs tx msg fence first((ev,rec)::tail) ->Yi15 sys((ev,rec)::tail) ->
Yi13 sys lower bs tx msg fence first ev rec tail.
Proof.
intros D start Site U P Cut St Fr L Head Gap(owns&R0&All)Disjoint. unfold Yi13. intros h At E
x z site args bd ls rt v Lex Call En Run _ _ _. unfold Yi0z. intros X RX base len watch Own Pick High Cell.
pose proof Pick as(p&r&Member&Seg).
destruct(All p r Member base len Seg)as(Old&_).
pose proof R0 as(h0&_&_&_&Ptr&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Old)as(_&SizeB&TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k sys D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YoB sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ylp input ctxt s0 k sys _ _ D Site At)as(block&B&Sk).
rewrite(YCv sys h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).

pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Yc2 _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(Yfv,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yh guestFn_op_sload)h Yfv(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }

destruct(Head kb Key)as(ws&item&Work&_&Prefix).
destruct(proj1 Prefix)as(oldhp&_&_&_&_&Ready0).
destruct(Gap oldhp ws item Ready0)as(Low&_).
pose proof(Disjoint oldhp ws item Ready0)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite<-E in Prefix.
pose proof(Yfag(Yl h)h ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YZp h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QbHi.YfiJ h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))
Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((Mx&Rx& (_&Skx) &_) &Out).

pose proof(YhH x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
refine(YhyN(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first watch v
Mx Rx' Skx Order ltac:(lia)_ _ Run).
- exists X,base,len;exact(conj(Ya1 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X RX)
(conj Own(conj High Cell))).
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site(Yn _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(Yn _ _ _ _ _ _ Enter(Yac _ _ _ _ Inside))as ToY.
assert(Ph:Yo h h0)by(unfold Yo;rewrite G;exact Ptr).
destruct(YgIj h y h0(proj1 Mh)Ph Bound ToY)as(top&Htop&Grow&Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(Yfac x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder msg fence first
(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(Yfad(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first
Yco[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))
as(last&Heap&_&Limit&_&Cache).
unfold Yo in Htop,Heap;rewrite Htop in Heap;injection Heap as<-.

split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _(conj _ _))))));try lia.
intros u m c l(-> & ->)Hit;exact(Sep base len c l Pick Hit).
Qed.

Import Qbe QaF QbB Qa4 QbY Qfy.
Definition Yi17 {F}(start head:state 64 F)lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 F->Prop):=
forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<=clock x ->Live x ->
forall a u,Yl a=Yl x ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 84)) ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
forall ev rec tail,YaK x ev rec tail ->Ycp a bs tx msg fence first((ev,rec)::tail) ->
YkB a bs pl rows n bo arr tx log builder msg fence first/\Yi15 a((ev,rec)::tail).
End QcKP.

Module QcKQ.
Import QsN QnT QcJf QaR Qas Qaq.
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
Import Qjl QbYV Qhh QbZ2 QbZH QY Qan QrP Qap Qm5 QaC QQ QbT QJ QeI Qac QcJz QaI QN Qa2 Qae QT QU Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Definition Yi18 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb watch:=
exists X base len prior address lo items,
Y7 s bs tx msg fence first X/\X base len/\w2n msg+176<=w2n base/\YB base len watch/\
(forall q,List.In q items ->Yav X q) /\
Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Definition Yi19 {F} lower(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first target kb:=
Yam s bs pl rows n bo arr tx log builder msg fence first/\
YbW s bs tx/\
(exists prior address lo items,Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) /\
forall account after v,reached(Yh guestFn_set_storage)s(Yh guestFn_get_account_optional)account ->
Yl account=Yl s ->Ya account(strlit "addr")target ->
evaluate(Yh guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->lower<=clock after ->
forall prior address lo items,Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
Ybw after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.


Theorem Yi1A {F}(h x:state 64 F)ev cm target kb site args p ls rt v z lower
bs pl rows n bo arr tx log builder msg fence first:
let s:=set_locals ls(dec_clock x)in
mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(YcL bs target \/Ycb s bs tx msg fence first target) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yi19 lower s bs pl rows n bo arr tx log builder msg fence first target kb ->
Yhzi s msg/\
(forall watch,Yi18 s bs pl rows n bo arr tx log builder msg fence first kb watch ->
Yhy8 s msg watch).
Proof.
intros s Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Query Run Time(Tables&Ix&Initial&Post).
destruct(YRV h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body&Addr&Key);subst p.
assert(ModeKey:(Ycb s bs tx msg fence first target/\YbW s bs tx) \/
(account_key_phase true s tx target/\YeS s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:QgL.Yd5 s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(YfZ s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb.
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
destruct Initial as(prior&address&lo&items&Rows).
exists prior,address,lo,items.
exact(Post account after rv Reach Same Arg Read(N.le_trans _ _ _ Time
(Ya6 _ _ _ _ _ _ _ _ Reach Run Read))prior address lo items Rows).
- intros watch(X&base&len&prior&address&lo&items&RT&Own&High&CellW&Away&Rows).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb,X,base,len.
refine(conj RT(conj Own(conj High(conj CellW _)))).
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
exists prior,address,lo,items;refine(conj Away _).
exact(Post account after rv Reach Same Arg Read(N.le_trans _ _ _ Time
(Ya6 _ _ _ _ _ _ _ _ Reach Run Read))prior address lo items Rows).
Qed.
End QcKQ.

Module QcKR.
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
Import Qjl QbYV Qhh QbTe Qb6 Qbbf QDI Qiz QT Qan QrP Qm5 QaC QgL Qai Qao QJ QeI QcKQ Qaa Qa2 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Theorem Yi1B input ctxt s0 k lower s bs pl rows n bo arr tx log builder msg fence first target kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_set_storage)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(YcL bs target \/Ycb s bs tx msg fence first target) ->
YbW s bs tx ->
(exists prior address lo items,Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) ->
Yi19 lower s bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Query Ix Initial.
pose proof Initial as(p0&a0&l0&i0&Rows).
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
refine(conj Tables(conj Ix(conj Initial _))).
clear Rows.
intros account after v At Entry Arg Run Time prior address lo items Rows.
pose proof(YcN s account bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Entry Rows)as Ra.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Hit.
pose proof(YdM s account bs tx Entry Ix)as Ia.
destruct Query as[Sep|Created].
- assert(Mode:QgL.Yd5 account bs tx target).
{ destruct Sep as[Early|High];[|now left].
pose proof Ra as(_& (_&_&_&_&_&Ta&_) &_).
exact(transfer_low_key account bs pl rows n bo arr tx log builder msg fence first target Ta Ia Early). }
destruct(YfZ account bs tx target Ia Mode)as(T&Bl).
exact(YgJe input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
D Hit U P Run Time Low B L target T Bl Arg Ra).
- pose proof(Yb9 s account bs tx msg fence first target
(Ya1 s account bs tx msg fence first Entry)Created)as Ca.
destruct(Yk3 account bs tx msg fence first target Ca Ia)as(T&Bl).
exact(YgaR input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
D Hit U P Run Time Low B L target T Bl Arg Ra).
Qed.

Definition Yi1C {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:=
YbW x bs tx/\
exists prior address lo items,Ybw x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Theorem Yi1D input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
body=Yh guestFn_set_storage ->
(YcL bs target \/Ycb x bs tx msg fence first target) ->
Yi1C x bs pl rows n bo arr tx log builder msg fence first kb ->
let en:=set_locals ls(dec_clock x)in
(YcL bs target \/Ycb en bs tx msg fence first target) /\
Yi19 lower en bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Lex Here En ->Q(Ix&prior&address&lo&items&Rows)en.
assert(Query:YcL bs target \/Ycb en bs tx msg fence first target).
{ destruct Q as[A|A];[now left|right].
exact(Yb9 x en bs tx msg fence first target(Ya1 x en bs tx msg fence first eq_refl)A). }
split;[exact Query|].
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
refine(Yi1B input ctxt s0 k lower en bs pl rows n bo arr tx log builder msg fence first target kb
D(Qaa.Yn _ _ _ _ _ _ Site Visit)U P Low B L Query(YdM x en bs tx eq_refl Ix)_).
exists prior,address,lo,items.
exact(YcN x en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L eq_refl Rows).
Qed.
End QcKR.

Module QcKS.
Import Qas.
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
Import Qjl QbYV Qhh QbTe Qb6 Qbbf QDI Qiz QT Qan QrP Qm5 QaC QgL Qai Qao QJ QeI QcKQ Qaa Qa2 QG Qar QbU5 QbgP QbMy QOu QbMu Qa8 Qbc QcKR Qaz Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Definition row_guard:=word 64 ->list table_instance ->Prop.
Definition Yi1E {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb(Gd:row_guard) :=
YbW x bs tx/\
exists prior address lo items,Gd address items/\
Ybw x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Definition Yi1F(F:Type):= ((state 64 F*word 64) *row_guard)%type.
Definition Yi1G {F}(x:state 64 F)bs tx msg fence first(origin:Yi1F F):=
Yb6(fst(fst origin))x bs tx msg fence first/\
(YcL bs(snd(fst origin)) \/Ycb x bs tx msg fence first(snd(fst origin))).

Lemma Yi1H {F}(x y:state 64 F)bs tx msg fence first origin:
Yb6 x y bs tx msg fence first ->
Yi1G x bs tx msg fence first origin ->Yi1G y bs tx msg fence first origin.
Proof.
intros Pass(Before&Key).
split;[exact(YeL _ _ _ _ _ _ _ _ Before Pass)|].
destruct Key as[Old|New];[now left|right].
exact(Yb9 x y bs tx msg fence first _ Pass New).
Qed.

Section Step.
Context {F:Type}(bs pl rows:word 64)(n:word 64)(bo arr tx log:word 64)
(builder:Qar.builder_region)(msg fence first kb:word 64)(origin:Yi1F F).
Local Abbreviation Input:=(fun x:state 64 F=>Yi1E x bs pl rows n bo arr tx log builder msg fence first kb(snd origin)).
Local Abbreviation Mode:=(fun x:state 64 F=>Yi1G x bs tx msg fence first origin).

Lemma Yi1I(x y:state 64 F):
88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n Yz ->memory y a=memory x a) \/
YdH x y(w2n kb)32 \/YdH x y(w2n(YE bs))52) ->
Input x ->Mode x ->Input y/\Mode y.
Proof.
intros Low Fit Order Gap After G D B W(Ix&prior&address&lo&items&OK&Rows)Query.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split;[exact(YgKH x y bs pl rows n bo arr tx log builder msg fence first kb
Tables Ix ltac:(lia)Order G D B W)|].
exists prior,address,lo,items;split;[exact OK|].
destruct Order as(Before&_).
destruct W as[Heap|[Early|Key]].
+exact(YyO x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
ltac:(lia)After(conj G(conj D(conj B Heap)))Rows).
+exact(YfyD x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb
Low ltac:(lia)ltac:(lia)After G D B Early Rows).
+exact(YEa x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before Gap After G D B Key Rows).
- refine(Yi1H x y bs tx msg fence first origin
(YKs x y kb bs pl rows n bo arr tx log builder msg fence first Tables Low Fit Order G D B _)Query).
intros a End Away Clear;destruct W as[Heap|[Early|Key]];[exact(Heap a End)|exact(Early a Away)|exact(Key a Clear)].
Qed.
End Step.
End QcKS.

Module QcKT.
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
Import QcM QhF Qfy QaI Qb8n QcL Qb35 Qas Qaq Qa8 QbA Qa5.
Open Scope N_scope.

 
Lemma Yi1J {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:
YbU s bs ws item ->sourceBase<=w2n ws ->Ycd s ws bs ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YkB s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Low Placed(hp&old&fresh&warm&H&A&Cap&BT&TF&FM&MF&FH&Bs&Ts&
Bl&Tx&W&Group&ND&Bounds).
pose proof(YkU s bs ws item Low C)as Fit.
exists ws,item;split.
{ intros c len Seg;destruct(Fit c len(or_intror Seg))as(_&_&End);unfold YU;lia. }
split;[exact Placed|];split.
{ exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(Yis s s bs hp ws item C ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _(proj2 Group))(conj ND _))))))))))))))).
- intros r I;destruct(proj1 Group r I)as(R&Sep);split;[exact R|].
intros b len c k[Old|Cache]Seg;[exact(Sep b len c k Old Seg)|].
pose proof(Yf4N s bs pl rows n bo arr tx log builder fence first hp _ r c k Group I Seg).
specialize(Fit b len Cache);left;lia.
- intros b len[Old|Cache];[exact(Bounds b len Old)|].
specialize(Fit b len Cache);lia.
Qed.




 
Lemma Yi1K {F}(s:state 64 F)hp bs tx msg tx' msg' item:
Ytb bs tx msg item ->YaB s hp item ->
w2n hp<=w2n tx' ->w2n tx'+72<=w2n msg' ->Ytb bs tx' msg' item.
Proof.
intros Old Ready Floor Gap b len Seg.
split;[exact(proj1(Old b len Seg))|].
pose proof(Yda s hp item b len Ready Seg);unfold YU;lia.
Qed.
End QcKT.

Module QcKU.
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
Import QbjO Q6d QHg Q8T QY QnZ QbY QaF Qy0 Qcu QWI.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import ListNotations.

 
Definition Yi1L {F}(x:state 64 F)ev(msg:word 64):=
forall b len,YcI x ev b len ->w2n msg+176<=w2n b.




Lemma Yi1M {F}(x s:state 64 F)ev msg Q:
memory s=memory x ->Yi1L x ev msg ->YiX s ev Q ->
forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data.
Proof.
intros E Floor(l&data&count&cap&Slot& (Ptr&_&Size) &_&_&_&_&Bound&_)l' d S D Low.
rewrite Slot in S;injection S as<-;rewrite Ptr in D;injection D as<-.
apply(Floor data(8*cap));right;exists l,cap.
unfold Yj in Slot,Ptr,Size;rewrite E in Slot,Ptr,Size.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
exact(conj Slot(conj Ptr(conj Size(conj Small(conj Low eq_refl))))).
Qed.
End QcKU.

Module QHC.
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
Import SourceSemantics.
Import Parameters.

Import Q8T QbVs QbVp QY QT Qah Qce Qjt QZ QbF Qap QfN QaF Qaj Qh3 QbI QQ QaL QsJ Qab Qai QbBO Qj4 QdG Qaf QdK Ql9 QJ Qac Qag Qiu Qb7 QmD QN QG Qjy Qam Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.







Import QcKU QbY Qcm Qcy QeN Qba Qkm QnZ QY.

Definition Yr5 {F}(x:state 64 F)msg:=
forall ev rec tail,YaK x ev rec tail ->
forall p r,List.In(p,r)((ev,rec)::tail) ->Yi1L x p msg.

Lemma Yi1N {F}(head:state 64 F)msg:
Yne(Yc4 head) ->YIg head ->
Yr5(Yc4 head)msg.
Proof.
intros(e&top&E&R&Tag)Fields ev rec tail(A&C&Ch)p r I.
rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
pose proof(Yls _ e top _ Ch _(spill_root(Yc4 head)e top Tag))as Eq.
injection Eq as ->;destruct I as[Pair|[]];injection Pair as<- <-.
destruct(Fields e top E R)as(l&_&_&Slot&Scr&_&Above).
intros b len Hit;change(YcI head e b len)in Hit.
destruct Hit as[D|(v&cap&Name&Data&_&_&Low&_)].
- exfalso;exact(YfIa head e b len Scr D).
- rewrite Slot in Name;injection Name as<-;pose proof(Above b Data);lia.
Qed.
End QHC.

Module Qpu.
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
Import Qmw QbNl Qto QbR7 Q8T QY QgA Qh7 Qet QnZ QZ Qap QfN QbY QaF QbP Qcm QsJ QjZ Qcg Qac Qcy QN Qba Qi8 QoN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Definition Yi1O {F}(s:state 64 F)ev:=
forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->
Yj s l 16<>panSem.Word(n2w 1).

 
Fixpoint packet_order {F}(s:state 64 F)(frames:list(word 64*word 64)):Prop:=
match frames with
| []=>True
| (ev,_)::tail=>Yi1O s ev/\packet_order s tail/\
forall b len,YcI s ev b len ->
forall p r,List.In(p,r)tail ->forall a n,YcI s p a n ->w2n a+n<=w2n b
end.

Definition Yt6 {F}(s:state 64 F):=
forall ev rec tail,YaK s ev rec tail ->packet_order s((ev,rec)::tail).

Lemma Yi1P {F}(head:state 64 F):
Yne(Yc4 head) ->YIg head ->Yt6(Yc4 head).
Proof.
intros(e&top&E&R&Tag)Fields ev rec tail(A&C&Ch).
rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
pose proof(Yls _ e top _ Ch _(spill_root(Yc4 head)e top Tag))as Eq.
injection Eq as ->.
destruct(Fields e top E R)as(l&_&_&Slot&_&Cap&_).
split;[|split;[exact Logic.I|intros b len Item p r[]]].
intros q d Name _;change(Yj head e 88=panSem.Word q)in Name;rewrite Slot in Name;injection Name as<-.
change(Yj head l 16<>panSem.Word(n2w 1));rewrite Cap;discriminate.
Qed.

Lemma Yi1Q {F}(s:state 64 F)ev rec tail l:
Yt6 s ->YaK s ev rec tail ->xinv ev rec tail l s ->
YTf s ev tail/\Yj s l 16<>panSem.Word(n2w 1).
Proof.
intros Order Chain(_& ((tab&keys&nodes&ord&max&size&stride&_&_&_&
(q&data&n&cap&Slot& (Data&_) &_) &_) &_) &_&L).
destruct(Order ev rec tail Chain)as(Big&_&Older).
split.
- intros h d c A B C Small Low p r b len I R;right.
exact(Older d(8*c) (or_intror(ex_intro _ h(ex_intro _ c(conj A(conj B(conj C(conj Small(conj Low eq_refl))))))))
p r I b len(or_introl R)).
- rewrite L in Slot;injection Slot as<-;exact(Big l data L Data).
Qed.

Lemma Yi1R {F}(s t:state 64 F)frames:
packet_order s frames ->
(forall p r,List.In(p,r)frames ->Yi1O s p ->Yi1O t p) ->
(forall p r,List.In(p,r)frames ->forall b len,YcI t p b len ->YcI s p b len) ->
packet_order t frames.
Proof.
induction frames as[|[e c]tl IH];[intros;exact Logic.I|].
intros(Big&Old&Before)Next Back;split;[exact(Next e c(or_introl eq_refl)Big)|].
split.
- exact(IH Old(fun p r I=>Next p r(or_intror I))(fun p r I=>Back p r(or_intror I))).
- intros b len A p r I a n B;exact(Before b len(Back e c(or_introl eq_refl)b len A)
p r I a n(Back p r(or_intror I)a n B)).
Qed.

Lemma Yi1S {F}(s t:state 64 F)ev parent previous:
Ypg s t ev ->YH parent ->w2n ev+280<=w2n previous ->
Yct s parent previous ->Yi1O s parent ->Yi1O t parent.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_&
(A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)Big h d Name Data Cap.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yj t p i=Yj s p i).
{ intros p i H Bound;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in Name by lia;rewrite L in Name;injection Name as<-.
rewrite High in Data,Cap by lia;exact(Big l d L Data Cap).
Qed.

Lemma Yi1T {F}(s t:state 64 F)ev rec tail root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yyw s tail ->Yt6 s ->Ya3 t ev rec ->Yeb s t ev rec ->
(Yi1O s ev ->Yi1O t ev) ->
(forall b len,YcI t ev b len ->YcI s ev b len \/
forall p r,List.In(p,r)tail ->forall a n,YcI s p a n ->w2n a+n<=w2n b) ->
Yt6 t.
Proof.
intros Current N Full Old(Et&Ct&_)Obs Big Advance e top rest(E&R&Chain).
pose proof(proj2(proj2 Current))as C.
destruct(YaM _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Ypy s t ev rec _ _ C
(proj1(YpO _ _ _ _ _ N))Obs)as Sp.
assert(High:Ypg s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Yls t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
destruct(Old ev rec tail Current)as(Ample&Prior&Before).
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcI t p b len ->YcI s p b len).
{ intros p r I;destruct(Ylv _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y1u s t ev p r High Fr Above(Full p r I)). }
split;[exact(Big Ample)|];split.
- refine(Yi1R s t tail Prior _ Back).
intros p r I;destruct(Ylv _ _ _ _ _ N p r I)as(Above&Fr).
exact(Yi1S s t ev p r High Fr Above(Full p r I)).
- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|exact(Fresh p r I a n Back)].
Qed.

Lemma YEm {F}(s t:state 64 F):
Yl t=Yl s ->Yt6 s ->Yt6 t.
Proof.
intros Eq Old ev rec tail(E&R&Ch).
rewrite(f_equal(@globals 64 _)Eq:globals t=globals s)in E,R.
pose proof(Yip t s ev rec _(eq_sym(f_equal(@memory 64 _)Eq))Ch)as Chain.
refine(Yi1R s t _(Old ev rec tail(conj E(conj R Chain)))_ _).
- intros p r I Big;change(Yi1O(Yl t)p);rewrite Eq;exact Big.
- intros p r I b n A;change(YcI(Yl s)p b n);rewrite<-Eq;exact A.
Qed.

Lemma Yi1U {F}(s t:state 64 F)ev rec:
YF s ev ->YF t ev ->YH ev ->Yct s ev rec ->
(forall x,Yec s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
Yi1O s ev ->Yi1O t ev.
Proof.
intros A B Fr Full Keep Big.
assert(Unique:forall e,YF t e ->e=ev)by(intros e E;unfold YF in B,E;rewrite B in E;now injection E).
refine(Yg0q s t ev rec A Unique _ Fr Full Keep ev B).
intros e E;unfold YF in A,E;rewrite A in E;injection E as<-;exact Big.
Qed.
End Qpu.

Module Q7N.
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
Import Qmw Qba9 QMM QbRg QbR7 QbaA QbaB Q5m QPb QY QgA Qh7 Qj8 Qfb Qet QaJ QZ QfN QbY QaF QQ QbP Qbm QsJ Qcu QbCX Qcg QcKU QHC Qoy Qkm QN Q89 Qi5 Qba Qi8 Qad QoN Qae QwG QN2 QiP Qaq QgF QnZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.

 
Definition YMz {T}(x:state 64 T)(Q:word 64->N->Prop):=
forall ev rec tail,YaK x ev rec tail ->
forall p r,List.In(p,r)((ev,rec)::tail) ->
forall b len,YcI x p b len ->Q b len.

Definition Yi1V(msg b:word 64) (_:N):=w2n msg+176<=w2n b.

Lemma Yi1W(s t:S)ev rec tail root stack PropertyOfSegment:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yyw s tail ->YMz s PropertyOfSegment ->
Ya3 t ev rec ->Yeb s t ev rec ->
(forall b len,YcI t ev b len ->PropertyOfSegment b len) ->YMz t PropertyOfSegment.
Proof.
intros Current N Full Old(Et&Ct&_)Obs Advance e top rest(E&R&Chain).
pose proof(proj2(proj2 Current))as C.
destruct(YaM _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Ypy s t ev rec _ _ C
(proj1(YpO _ _ _ _ _ N))Obs)as Sp.
assert(High:Ypg s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Yls t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
intros p r[Pair|I].
- injection Pair as<- <-;exact Advance.
- destruct(Ylv _ _ _ _ _ N p r I)as(Above&Fr).
intros b len Alloc;exact(Old ev rec tail Current p r(or_intror I)b len
(Y1u s t ev p r High Fr Above(Full p r I)b len Alloc)).
Qed.

Import Qpu.
Definition Y90(s:S)Q:=YMz s Q/\Yt6 s.

Lemma Yi1X(s t:S)ev rec tail root stack Q:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yyw s tail ->Y90 s Q ->Ya3 t ev rec ->Yeb s t ev rec ->
(Yi1O s ev ->Yi1O t ev) ->
(forall b len,YcI t ev b len ->YcI s ev b len) ->
Y90 t Q.
Proof.
intros C N Tl(Old&Order)St Obs Cap Back.
split.
- refine(Yi1W s t ev rec tail root stack Q C N Tl Old St Obs _).
intros b len A;exact(Old ev rec tail C ev rec(or_introl eq_refl)b len(Back b len A)).
- exact(Yi1T s t ev rec tail root stack C N Tl Order St Obs Cap
(fun b len A=>or_introl(Back b len A))).
Qed.

Lemma Yi1Y(s t:S)ev rec tail root stack l(op:word 8)hp PropertyOfSegment:
Yo s hp ->w2n hp<=w2n Yz ->
YpZ(w2n op)=true ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
evaluate(YA,s)=(None,t) ->YaK s ev rec tail ->
Y90 s PropertyOfSegment ->xinv ev rec tail l t/\Yeb s t ev rec/\Y90 t PropertyOfSegment.
Proof.
intros H Max Check Fetch M N X Run Chain Old.
pose proof(proj1 X)as Exec.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcD s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(logFields_refl s ev))Run)as(_&_&_&Logs).
destruct(xinv_extended_bank_byteQ(Yev s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(fun b len R=>R))Run)as(Xt&Del).
destruct(Ye3u s t ev rec hp(w2n op)Check Fetch M Fr Low Gap H Max Exec Run)as(End&Obs).
split;[exact Xt|split;[exact Obs|]].
refine(Yi1X s t ev rec tail root stack PropertyOfSegment Chain N(proj1(proj2(proj1(proj2 X))))Old(proj1 End)Obs _ _).
- intros Big h d P D Cap;destruct(Logs h d 1 P D Cap)as(A&B&K);exact(Big h d A B K).
- intros b len Item.
destruct Item as[S|(header&cap&Slot&Data&Size&Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P&R&C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.

Lemma Yi1Z(en out:S)root stack ev rec tail l(op:word 8)hp PropertyOfSegment:
Yo en hp ->w2n hp<=w2n Yz ->
(Yuc en op \/YtV en op) ->
eval en Yaq=Some(ValWord(w2w op)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
evaluate(YA,en)=(None,out) ->YaK en ev rec tail ->
Y90 en PropertyOfSegment ->xinv ev rec tail l out/\Yeb en out ev rec/\Y90 out PropertyOfSegment.
Proof.
intros Hp Hi Short Fetch M N Live Call Chain Old.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof Ps as(Act&Tl&_).
pose proof(YcD en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
change(w2n hp<=scratchStart)in Hi.
destruct(Yfg7 en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J&Cells).
assert(Foot:(forall k,List.In k Yiy ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\
forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(Yesr en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(Yesk en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys&W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yj out ev i=Yj en ev i).
{ intros i I;destruct(YgCc ev rec i Fe Gap I);now apply Cells. }
assert(Bank:Ydw en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfg5 en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg43 en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
assert(Own:forall a,Yec en ev a ->memory out a=memory en a).
{ intros a A;destruct(YyB en ev rec hp a(YeK en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(YfNZ ev rec a Fe Low Gap X)as(_&Hd&_).
destruct X as[(_&Lt&_)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yq in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
{ split;[exact Wo|split].
2:{ split;[intros b c B C;apply Pl;[rewrite<- (Fields 8)by auto;exact B|rewrite<- (Fields 232)by auto;exact C]|rewrite Fields by auto;exact L88]. }
apply(YR5 en out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- exact Own.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite Yq in A by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia].
- intros p r b len I Rs x Cw.
destruct(YGR en p r b len x(YeK en p r(Tl p r I))Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-;apply W;lia. }
split;[exact Obs|].
exact(Yi1X en out ev rec tail root stack PropertyOfSegment Chain N Tl Old(proj1 Wo)Obs
(Yi1U en out ev rec Ev(proj1(proj1 Wo))Fe Act(fun a A _=>Own a A))
(YgWf en out ev rec Act Own)).
Qed.

Import QKI Qbhd QSN QtZ QJ QG QeF Qeo.
Local Opaque Yws YcH.

Lemma Yi1a(s t:S)ev rec tail root stack l PropertyOfSegment:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Y90 s PropertyOfSegment ->Ydw s t ev rec ->
(forall a,Yec s ev a ->memory t a=memory s a) ->
Y90 t PropertyOfSegment.
Proof.
intros C N(_& (Act&Tl&_) &_)Old(Exec&Obs)Keep.
destruct(YaM _ _ _ N)as((Fr&_) &_).
exact(Yi1X s t ev rec tail root stack PropertyOfSegment C N Tl Old(proj1 Exec)Obs
(Yi1U s t ev rec(proj1 C) (proj1(proj1 Exec))Fr Act(fun a A _=>Keep a A))
(YgWf s t ev rec Act Keep)).
Qed.

Theorem Yi1b input ctxt s0 k(s t:S)root stack ev rec tail(op:word 8)hp l PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
YeJ s op ->eval s Yaq=Some(ValWord(w2w op)) ->
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yo s hp ->w2n hp<=w2n Yz ->YaK s ev rec tail ->
evaluate(YA,s)=(None,t) ->Y90 s PropertyOfSegment ->xinv ev rec tail l t/\Yeb s t ev rec/\Y90 t PropertyOfSegment.
Proof.
intros D start Site Price Fetch M N X Hp Hi C Call Old.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(B:YpZ(w2n op)=true ->xinv ev rec tail l t/\Yeb s t ev rec/\Y90 t PropertyOfSegment)
by(intro Test;exact(Yi1Y s t ev rec tail root stack l op hp PropertyOfSegment Hp Hi Test Fetch M N X Call C Old)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[[cond Jump]|[ex E]]]]]]|Short].
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check.
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push.
- apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap.
- change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite LoadOp in Fetch.
split;[exact(YfNC input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)|].
split;[exact(proj2(YfMd input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call))|].
exact(Yi1a s t ev rec tail root stack l PropertyOfSegment C N X Old
(YfMd input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call)
(Ygpw input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)).
- change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Jump in Fetch.
split;[exact(YfMp cond s t root stack ev rec tail l Fetch M N X Call)|].
split;[exact(proj2(YfLe cond s t ev rec Fetch M Fr Gap(proj1 X)Call))|].
exact(Yi1a s t ev rec tail root stack l PropertyOfSegment C N X Old
(YfLe cond s t ev rec Fetch M Fr Gap(proj1 X)Call)
(Ygpv cond s t root stack ev rec tail l Fetch M N X Call)).
- apply B;rewrite E;destruct ex;reflexivity.
- exact(Yi1Z s t root stack ev rec tail l op hp PropertyOfSegment Hp Hi Short Fetch M N X Call C Old).
Qed.
End Q7N.

Module QlZ.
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
Import QkP QHg Q8T QnZ QbY Qcm Qzg Q7N QHC QWI QeN Qcy QaR.
Open Scope N_scope.
Import ListNotations.

 
Definition YrT {F}(x:state 64 F)bs tx msg fence first:=
exists owns,Y7 x bs tx msg fence first owns/\
YMz x owns.

Lemma Yi1c {F}(head:state 64 F)bs tx msg fence first owns:
Yne(Yc4 head) ->YIg head ->
Y7(Yc4 head)bs tx msg fence first owns ->
YrT(Yc4 head)bs tx msg fence first.
Proof.
intros Root Fields Rt;exists owns;split;[exact Rt|].
intros ev rec tail Chain p r I b len Item.
 
pose proof(Yi1N head b Root Fields ev rec tail Chain p r I b len Item);lia.
Qed.

Lemma Yi1d {F}(x y:state 64 F)bs tx msg fence first:
YrT x bs tx msg fence first ->
YeP x y bs tx msg fence first ->
(forall Q:word 64->N->Prop,YMz x Q ->YMz y Q) ->
YrT y bs tx msg fence first.
Proof.
intros(owns&Rt&Old)Move Keep.
destruct(Move owns Rt)as(more&R&Sub).
exists more;split;[exact R|].
intros ev rec tail Chain p r I b len Item.
exact(Sub b len(Keep owns Old ev rec tail Chain p r I b len Item)).
Qed.

Theorem Yia {F}(start x:state 64 F)bs tx msg fence first:
Yuw start x ->Yr5 x msg ->YrT x bs tx msg fence first ->
Yvh start x bs tx msg fence first/\
forall ev rec tail,YaK x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
YjH x bs tx msg fence first p.
Proof.
intros Full Floor(owns&R&All).
split.
- split;[exact Full|];intros ev rec tail C;exists owns;split;[exact R|].
intros p r I b len D.
exact(conj(All ev rec tail C p r I b len(or_introl D))
(Floor ev rec tail C p r I b len(or_introl D))).
- intros ev rec tail C p r I l data cap Slot Data Size Small Low.
assert(Item:YcI x p data(8*cap)).
{ right;exists l,cap;exact(conj Slot(conj Data(conj Size(conj Small(conj Low eq_refl))))). }
split;[exact(Floor ev rec tail C p r I data _ Item)|].
exists owns;exact(conj R(All ev rec tail C p r I data _ Item)).
Qed.
End QlZ.

Module QcKV.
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
Import extra.
Import alist.
Import QaA Qb4H Qb8f Qar QdC Qxw Qb4D QaC QkU QQ Qb9 Qjh QaR QN QaQ Qad Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.

Lemma Yi1e {F}(x:state 64 F)tx log b len:
YetV x log b len ->YFk x tx log b len.
Proof.
intros(h&items&count&_&_&_&N&Gr&_&Cover&_)cnt i hp r E Lt Slot H Ready _.
rewrite N in E;injection E as<-.
pose proof(Cover i _ Lt Slot)as Inside;apply in_map_iff in Inside as(q&A&I).
destruct(proj1 Gr q I)as(Rq&Aq).
assert(q=r)by(exact(Ya7 x h hp q r Rq Ready A));subst q.
intros c k S;exact(Aq b len c k(or_introl(conj eq_refl eq_refl))S).
Qed.

Lemma Yi1f {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->Yaw en ->YbM bs tx log bo arr floor ->
YrL en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
witer journal_guard journal_body en last ->
YrL last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
Proof.
intros builder M Links(Before&After&Bo&Arr&_) (rn&prior&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv)W.
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
pose proof(YetO en last tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv W)as(cnt&items&Next).
exists cnt,prior,items;exact Next.
Qed.

Lemma Yi1g {F}(x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first owns b len:
YrL x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first ->
Y7 x bs tx msg fence first owns ->owns b len ->
YFk x tx log b len ->YIr x y log ->YFk y tx log b len.
Proof.
intros(rn&prior&items&Live)Rt O Sep Group.
pose proof(Yf3w x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len
(fun _=>False) (ex_intro _ rn(ex_intro _ items Live))Rt O Sep
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct Rt as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Low&Size&End).
apply Yi1e;refine(proj1(Group b len(fun _=>False)Low Size _ G)).
intros hp H;unfold Yo in Ptr,H;rewrite Ptr in H;now injection H as<-.
Qed.
End QcKV.

Module Q5n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import Qgd Qb4H Qb8f Qqp Qar Qd1 QdC QSD Qxw QZ Qap QfN QbY QkU QQ Qac Qb8g QlZ QcKV QeN Qkm Qjh QN Qad Qct Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Definition YQN {F}(x:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf msg fence first:Prop:=
(exists address,YrL x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
(forall p r,List.In(p,r)frames ->forall b len,Yev x p b len ->YFk x tx log b len).

Lemma Yi1h {F}(x mid ep en:state 64 F)child rec frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->YaK x child rec frames ->YrT x bs tx msg fence first ->
(forall p q,List.In(p,q)frames ->YH p) ->Yyw x frames ->
Yaw x ->YbM bs tx log bo arr floor ->
Yl mid=Yl x ->
evaluate(Qd1.epilogue_call,mid)=(None,ep) ->
Yl en=Yl ep ->
YQN x frames bs pl rows n bo arr tx log buf msg fence first ->
YQN en frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M C(owns&Rt&Seg)Frames Pack Links Bounds Mid Call End((address&Live) &Sep).
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
assert(Path:exists e last,Yl e=Yl x/\witer journal_guard journal_body e last/\Yl en=Yl last).
{ destruct(Y9k mid ep(proj1 Mm)Call)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
- exists mid,mid;exact(conj Mid(conj(wi0 _ _ mid)(eq_trans End Eq))).
- exists e,last;split;[now rewrite Fe,Mid|split;[exact W|now rewrite End,Fl]]. }
destruct Path as(e&last&Xe&W&Ye).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
pose proof(Yce x e Xe Links)as Le.
pose proof(Y79 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Re.
destruct(YKS e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)
as(_&_&H&_&Groups).
split.
- exists address;exact(Y79 last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ye
(Yi1f e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)).
- pose proof(proj1(Yoy x e en(Ymx x e Xe)(Yoy e last en H(Ymx last en Ye))))as High.
intros p q I b len L.
destruct(Frames p q I)as(P&Roof&_).
destruct(Pack p q I)as(tab&k&nodes&o&cap&z&w&Pub&_& (Lo&ON&NK&KT&TE) &_).
change scratchEnd with 2965299200 in Roof;change(w2n Yz)with scratchStart in High.
assert(Back:Yev x p b len).
{ refine(YBJ x en p tab b len Pub _ _ L).
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|[<-|[<-|[]]]]];apply High;
rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
refine(Yi1g x en bs pl rows n bo arr tx log buf address msg fence first owns b len Live Rt
(Seg child rec _ C p q(or_intror I)b len(or_introl Back)) (Sep p q I b len Back)_).
apply(Yeta x last en log Ye).
intros base size extra Low Size Fit Gr.
assert(Bound:forall h,Yo e h ->w2n base+size<=w2n h).
{ intros h Ptr;apply Fit;unfold Yo in Ptr;now rewrite(f_equal globals Xe:globals e=globals x)in Ptr. }
destruct(Groups base size extra Low Size Bound(Qb4H.YetX x e _ _ _ _ Xe Gr))as(G&Keep).
split;[exact G|intros a Cell;rewrite(Keep a Cell);now rewrite(f_equal memory Xe:memory e=memory x)].
Qed.
End Q5n.

Module Qkz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA QY Qr2 Qfv Qbs QeI Qbz QaI QN Qaz QaQ Qbt.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

 
Lemma Yi1i {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
forall spec,List.In spec message_access_rows ->
w2n bs<=w2n(Yaa(memory s)msg(record_offset spec)).
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)spec In.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybq;right;right;right;right;right;auto).
destruct(Ybl s msg message_access_rows warm spec Warm In)as(pr&actual&po&Eq&Slot&_).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
destruct Slot as(_&Cell);unfold Yj in Cell;unfold Yaa;rewrite Cell;cbn[theWord].
destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];
change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia.
Qed.

Definition YoK {F}(s:state 64 F):=
exists bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
YfO s tx(YE bs) /\YbW s bs tx.

Lemma Yh7 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YoK s ->Yet s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R(bs' &tx' &B&T&Rest).
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
split;[exact(conj R Rest)|split].
- exact(Yi1i s bs pl rows n bo arr tx log builder msg fence first R(Build_record_table 152 20 24 4)(or_introl eq_refl)).
- exact(Yi1i s bs pl rows n bo arr tx log builder msg fence first R(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End Qkz.

Module QcKW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy Qw2 Qnw QeE Qah Qa9 QIE QEZ QAa Qay Qax0 Qyw.
Theorem Yi1j {F}(s t:state 64 F)(block:bool)bs tx hp target addr b len x:
Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
Yan s(if block then bs else tx)(if block then 72 else 8)(Yx target) ->
Ybe s hp target ->Yav(fun c k=>c=b/\k=len)target ->
mapped s ->Ya s(strlit "addr")addr ->evaluate(Y6J block,s)=(None,t) ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->YB b len x ->memory t x=memory s x.
Proof.
intros Hp Fit Ts Bs Slot Ready Sep M Addr Run Low Len End Cell.
set(kind:=if block then BlockRead else TransactionRead).
assert(Dest:eval s(YDW kind)=Some(ValWord(Yx target))).
{ destruct block;[exact(YBR s "bs" bs 72 _ Bs Slot)|exact(YBR s "ts" tx 8 _ Ts Slot)]. }
change(evaluate(YDV kind(Var Local(strlit "addr"))(panLang.Const(n2w 1)),s)=(None,t))in Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YDW kind;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Entry:Yl en=Yl s)by reflexivity.
assert(Tab:Ya en(strlit "t")(Yx target))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
assert(Able:Ybe en hp target).
{ destruct Ready as(L&W&Wide&Rep);refine(conj L(conj W(conj Wide _))).
apply(Yly s en hp hp _ _ _(table_lanes target)_ Rep(N.le_refl _)W eq_refl);[reflexivity|reflexivity|intros;reflexivity]. }
change(memory last x=memory en x);apply(YGT en last hp target addr(n2w 1)v x Able Hp Fit M Tab K V Eval).
exists b,len;exact(conj Low(conj Len(conj End(conj(proj1(Yfg _ _)Sep b len(conj eq_refl eq_refl))Cell)))).
Qed.
End QcKW.

Module QcKX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QcKW QaA QGb Qjg QbNW QhF Qw3 Qbd QaWv QT QU Qvz QQ QaWt Qac QaI QN Qaq Qbt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import SourceSemantics.
Lemma Yi1k {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return v),t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds)Addr Run a Low High.
destruct(Ybl _ _ _ _ YaF Bl ltac:(apply in_or_app;right;now left))
as(xs&q&ys&Eq&Slot&_&Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready&Clear).
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Own)as(A&B&C).
cbn[Yh guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Mark&End).
rewrite(proj1(YeYx _ _ _ _ End)).
refine(Yi1j s mid true bs tx hp q addr(n2w 88)(w2n bs+80-88)a H Lim Ts Bs Slot Ready _ M Addr Mark A B C _).
- intros b len d size(-> & ->)Seg;exact(Clear _ _ _ _ Own Seg).
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem Yi1l {F}(s mark marked before:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first addr v:
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd s ws bs ->mapped mark ->Yl mark=Yl s ->Ya mark(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return v),marked) ->
Yl before=Yl marked ->
YbF before ws item kb bs pl rows n bo arr tx log builder msg fence first ->
exists lo hi,88<=lo/\hi<=w2n ws/\Y3B before ws lo hi.
Proof.
intros C Placed M Entry A Run Next Cb.
assert(R:Yam mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcK s mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry C)
as(_&_&_&hp&o&f&w&Lay&_);exists hp,o,f,w;exact Lay. }
pose proof(Yi1k mark marked bs pl rows n bo arr tx log builder msg fence first addr v M R A Run)as Keep.
pose proof(proj1 C)as(_&_&_&_&Base&_);unfold sourceBase in Base.
assert(P:Ycd before ws bs).
{ apply(Yhb s before ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a L U;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory s). }
destruct P as(lo&hi&Min&tab&bound&kinds&live&child&_&_&_&Graph).
destruct Cb as((top&_&_&_&_&Ready) &_&_&hp&o&f&w& (H&_&Limit&BT&TF&FM&MF&FH&Bs&_) &_).
assert(Block:YsR before ws bs lo hi).
{ refine(Yfzy before before ws bs lo hi bound kinds live child Graph Bs _(proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
exists lo,hi;exact(conj Min(conj(proj2(proj2(proj2 Block)))(Ycpe before ws bs lo hi Block))).
Qed.
End QcKX.

Module QcKY.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QbSu QbSp Qgx QbV QRe Qau QaJ QaT Qaj Qmz Qbk QQ QahC QbSt Qai Qcz QaWt Q2b QJ Qcd Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yi1m:=outside_names(map strlit["process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).

Example dispatch_after_output_checked:
forallb(cut_entry YhT YeYT Yi1m)(functions guestAst)=true/\
Ye7 YhT YeYT Yi1m QG.entry_call=true/\
Ye7 YhT YeYT Yi1m YA=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yi1n input ctxt s0 k sys s lower ws lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
reached QG.entry_call start main sys ->reached main sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->lower<=clock s ->
88<=lo ->hi<=w2n ws ->Y3B s ws lo hi ->YgIH s ws.
Proof.
intros D start main Sys At U P Work Time Lo High Forest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct dispatch_after_output_checked as(Closed&Allowed&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Sys)as(q&out&Mark&Init&Before).
pose proof(Yc5 YhT _ _ _ _(proj1 M)Init Mark)as Member.
destruct block_output_dominates_messages as(_&_&_&Unique&_).
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Before At)as Path.
split.
- refine(YkR YgIP start s Yco lower(proj1 ProofBatch0093.QbSu.YgCo)(proj2 ProofBatch0093.QbSu.YgCo)
eq_refl eq_refl _ _ _ M Base U P _(Yn _ _ _ _ _ _ Sys At)Time).
+vm_compute;reflexivity.
+destruct tag;reflexivity.
+intros tag tail;destruct tag;reflexivity.
+vm_compute;reflexivity.
- split;[exact(YdZF start out s Yas Yco M Base eq_refl Init Path)|].
destruct(YgIN start out Yas Yco s M Base eq_refl Init Path)
as(root&hash&nib&T&H&K&Low&End).
destruct Work as(_&_&_&n&Kn&Fit).
pose proof(eq_trans(eq_sym K)(eq_trans(YhyO input ctxt s0 k sys Yco s D Sys At)Kn))as E;injection E as<-.
exists lo,hi,root,hash;split;[exact Forest|].
split;[exact T|split;[exact H|]].
unfold sourceBase in Low;lia.
Qed.
End QcKY.

Module QcKZ.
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
Import QaA QcM Qjg QbgZ Qbgf Qb6 QT QU QbEa QQ Qac Qag Qb9 QcK2 QcJl QiD Qfi QaR Qas Qad.
Open Scope N_scope.

Lemma Yi1o {F}(s t:state 64 F)msg:
Yl t=Yl s ->forall watch,Yhzp s msg watch ->Yhzp t msg watch.
Proof.
intros E watch(bs&tx&f&i&X&b&n&Low&Rt&O&High&Cell&Clear).
exists bs,tx,f,i,X,b,n;refine(conj Low(conj(Ya1 s t bs tx msg f i E X Rt)
(conj O(conj High(conj Cell _))))).
intros hp ws item W;apply(Clear hp ws item).
exact(cache_transfer t s hp ws item(eq_sym(f_equal(@Yy _)E))
(eq_sym(f_equal(@memaddrs 64 _)E))(eq_sym(f_equal(@be 64 _)E))W).
Qed.

 
Lemma Yi1p {F}(s t:state 64 F)bs tx msg fence first ws item next:
(exists Y,Y7 s bs tx msg fence first Y) ->
YaC s ws item ->YaC t ws next ->
Yb6 s t bs tx msg fence first ->
(forall hp,Yo s hp ->forall b len,
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
Yav(Y8F b len)item ->Yav(Y8F b len)next) ->
forall watch,Yhzp s msg watch ->Yhzp t msg watch.
Proof.
intros(Y&hp&_&_&_&H&_&_&_&TF&FM&MF&FH&B&T&_)
(old&Ptr&_&_&_&C) (top&_&_&_&_&K& (_&Sl) &_&_&V&Size&Str&Ready)
Move Next watch(bs0&tx0&f&i&X&b&n&Low&Rt&O&High&Cell&Clear).
destruct Rt as(h&os&fs&ws0&P&A&Max&BL&_&_&_&_&Bs&Ts&Rest).
rewrite B in Bs;injection Bs as<-;rewrite T in Ts;injection Ts as<-.
unfold Yo in H,P;rewrite H in P;injection P as<-.
assert(R:Y7 s bs tx msg fence first X).
{ exists hp,os,fs,ws0;do 10(split;[assumption|]);exact Rest. }
exists bs,tx,fence,first,X,b,n;refine(conj Low(conj(Move X R)(conj O(conj High(conj Cell _))))).
intros stop w q(K' & (_&Sl') &_&_&V' &Size' &Str' &Ready').
rewrite K in K';injection K' as<-.
assert(E:q=next).
{ refine(Ya7 t stop top q next
(conj V'(conj Size'(conj Str'(YJg _ _ _ _ _ _ Ready'))))
(conj V(conj Size(conj Str(YJg _ _ _ _ _ _ Ready))))_).
congruence. }
subst q.
destruct Rest as(_&_&_&_&_&Fit).
destruct(Fit b n O)as(L&Len&End).
exact(Next hp H b n L Len End(Clear old ws item C)).
Qed.

Lemma Yi1q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item kb addr rv:
mapped s ->Ygw s bs addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first ->
forall watch,Yhzp s msg watch ->Yhzp t msg watch.
Proof.
intros M Ready K Run(Live&_&_&h&o&f&w&Lay&_)Post.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(RM:Y7 s bs tx msg fence first base)by(exists h,o,f,w;exact Lay).
refine(Yi1p s t bs tx msg fence first ws item item(ex_intro _ base RM)Live
(proj1 Post)_(fun _ _ _ _ _ _ _ A=>A)).
intros X Rx.
set(O:=fun b len=>base b len \/X b len).
pose proof(Yid s bs tx msg fence first base X RM Rx)as Tables.
apply(Yd0 t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Ygnk s t bs tx msg fence first addr rv O M Ready K Run Tables BsR TxR MsgR)).
Qed.
End QcKZ.

Module QcKa.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QbA QbMN QbSl QbSp QbSU QbSo QbSk QbSn Qah QRe Qau Qan QaJ Qaj Qcb QQ Qab Qai Qcz QaWt Q2b QJ Qcd Qac Qan8 Qcq Qaa QN Qaq Qas QG Qaqe Qaxr QbHX Qad Qav Qae QcL QcJk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem Yi1r input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
reached QG.entry_call start main sys ->reached main sys YTX s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->Yo s hp ->w2n hp<=w2n Yz ->YbU s hp ws item ->
evaluate(YTX,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists h,Yo t h/\YbU t h ws item.
Proof.
intros D start main Sys At U P Work H Limit C Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
destruct(Yho YTX s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;split;[exact Ptr|].
refine(YeOU s t hp top ws item C Grow Dom Byte
(Yap _ _(proj1 ProofBatch0093.QbSo.ws_frame)(YTX,s)Code(proj2 ProofBatch0093.QbSo.ws_frame)_ _ Run)_).
intros b n a Region Cell.
destruct Work as(Floor&_&_&nib&K&Low).
pose proof(YhyO input ctxt s0 k sys YTX s D Sys At)as Eq.
destruct C as(_&_&_&End&Ready).
assert(Range:w2n ws<=w2n a/\w2n a+8<=w2n hp).
{ unfold YB in Cell;destruct Region as[(-> & ->)|Seg].
- pose proof(proj2(Yda s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia.
- destruct(Yda s hp item b n Ready Seg);lia. }
exact(YgIE start s t ret nib hp a lower M(Yae _ _ _ D)Root U P H Limit
(eq_trans Eq K)ltac:(lia)ltac:(lia) (proj2 Range)Run Time).
Qed.

Theorem Yi1s input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
reached QG.entry_call start main sys ->reached main sys YxR s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->YbU s hp ws item ->
YaL s hp fp sp ->YbI hp fp sp ->
Yb4 s Yc8 Yc7 YG ->
Y3B s ws lo hi ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->
Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
evaluate(YxR,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top/\YbU t top ws next/\Yav owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgGc s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yo x hp)by(change(Yo(Yl x)hp);rewrite Frame;exact(proj1 A)).
destruct(YhyP input ctxt s0 k sys x z lower hp hp ws item v D Sys
(Yn _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(YwB s x hp ws item Frame WC)Get
(N.le_trans _ _ _ Time(Y8y _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yo(Yl t)h);rewrite Done;exact Hz|exact(conj(YwB z t h ws item Done Cz)Sep)].
- assert(Ae:Y8 e).
{ refine(YkR Yfh6 start e YvM lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M(Yae _ _ _ D)U P _(Yn _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Y8y _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_&_&_&Weak&Ready).
pose proof(proj2(Yda s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yo e h)by(change(Yo(Yl e)h);rewrite Entry;exact Hz).
destruct(YgI9 s e y hp fp sp lo hi ws nib empty code_hash item owns out Ms A O Layout Forest(proj1 Work)
Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(YwB z e h ws item Entry Cz))))
Sep Bounds Call)as(top&next&Hy&Grow&Cy&Away&_).
assert(Hu:Yo u top)by(change(Yo(Yl u)top);rewrite Next;exact Hy).
destruct(Yi1r input ctxt s0 k sys u last lower top ws next ret D Sys(Yn _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(YwB y u top ws next Next Cy)Body
(N.le_trans _ _ _ Time(Y8y _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yo(Yl t)fin);rewrite Exit;exact Hf|exact(conj(YwB last t fin ws next Exit Cf)Away)].
Qed.

Theorem Yi1t input ctxt s0 k sys s t lower hp ws item(owns:word 64->N->Prop)ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
reached QG.entry_call start main sys ->reached main sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->Yo s hp ->YbU s hp ws item ->
YgIH s ws ->Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top/\YbU t top ws next/\Yav owns next/\
(forall base len a,owns base len ->YB base len a ->
w2n YG<=w2n a ->
(forall nib,FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n a) ->
memory t a=memory s a).
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Sep Bounds Run Time.
unfold Yo in H.
assert(Same:h=hp)by(unfold YaL in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(YhyO input ctxt s0 k sys Yco s D Sys At)as Eq.
destruct(Ydt2 _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(YxR,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Yco s YxR e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(Y8y _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y3B e ws lo hi).
{ apply(Ycpb s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(Yi1s input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item owns v D Sys
(Yn _ _ _ _ _ _ At Path)U P Work(YwB s e hp ws item eq_refl WC)A O Layout Fe
(eq_trans Eq K)Room Default Hash Lo Hi EL EH Sep Bounds Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yl t=Yl z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yo(Yl t)top);rewrite Frame;exact Ptr|split;[exact(YwB z t top ws next Frame Ready)|split;[exact Away|]]].
intros base len a Own Cell Floor Low.
rewrite(f_equal(@memory 64 _)Frame:memory t=memory z).
assert(End:lower<=clock(snd(evaluate(Yco,s))))by(rewrite Run;exact Time).
refine(YhyS input ctxt s0 k sys s e z v nib hp a lower owns D Sys At U P H
(proj1(proj2 O)) (eq_trans Eq K)Floor(Low nib(eq_trans Eq K))_
(YhyT input ctxt s0 k sys s hp ws item lower owns D Sys At U P H(proj1(proj2 O))Work WC Sep End)
Path Get End).
exists base,len;exact(conj Own(conj Cell(Bounds base len Own))).
Qed.
End QcKa.

Module QcKb.
Import QcKZ QcK2 QcJl Qb6 QaA.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QZ5 QcM QbNV Qb9C Qb8y QbSp Qcv Qah QRe Qau Qb8n QaJ Qaj QfQ Qd5 QQ Qa8 Qab Qai Q2b Qao QJ Qcd QcK0 QcKa Qcq Qaa Qbj QN Qaq Qas QG Qaz Qad Qfy Qjg Qol QhF QbA QY Qmt QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition read_segments bs tx msg(tables:list table_instance) (b:word 64)(len:N):=
(b=bs/\len=80) \/ (b=tx/\len=72) \/ (b=msg/\len=176) \/
exists r,List.In r tables/\YZ r b len.

Definition Yi1u bs tx msg kb tables b len:=
read_segments bs tx msg tables b len \/ (b=YE bs/\len=64) \/ (b=kb/\len=32).

Theorem Yi1v input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=Yi1u bs tx msg kb tables in
reached QG.entry_call start YA sys ->reached YA sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n ws<=w2n msg ->Yaj bs tx ->
YaC s ws item ->Yfab ws item bs ->
(forall b len,YnP ws item b len ->YU b len kb 32) ->
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->Yav(YnP ws item)r) ->
YgIH s ws ->Ytb bs tx msg item ->
w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall watch,Yhzp s msg watch ->Yhzp t msg watch) /\
exists next,Ytb bs tx msg next/\
(Ycd s ws bs ->Ycd t ws bs) /\
YbF t ws next kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start tables X Sys At U P Work Low Order(h&Ptr&_&_&Min&WC)Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&_&_&_&_&_&Group&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(YhyO input ctxt s0 fuel sys Yco s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(ReadFit:forall b len,read_segments bs tx msg tables b len ->
w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]];try solve[lia].
pose proof(Yf4N s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(YcA s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Fit:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Order;intros b len[I|[(-> & ->)|(-> & ->)]];[specialize(ReadFit b len I)| |];lia. }
assert(Clear:Yav X item).
{ intros b len c k[I|[(-> & ->)|(-> & ->)]]Seg.
- destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&In&Part)]]].
+destruct(proj1(Loc c k Seg));destruct Order;unfold YU;lia.
+exact(proj1(proj2(Loc c k Seg))).
+exact(proj2(proj2(Loc c k Seg))).
+destruct(Sep r In c k b len(or_intror Seg)Part);[right|left];assumption.
- destruct(Key c k(or_intror Seg));[right|left];assumption.
- destruct(Kb c k(or_intror Seg));[right|left];assumption. }
pose proof WC as(_& (_&Slot) &_&Span0&Ready0).
pose proof(proj2(Yda s hp item(Yx item)88 Ready0(or_introl(conj eq_refl eq_refl))))as Space0.
assert(Lo:88<=w2n ws)by(change(2701132496<=w2n ws)in Sponge;lia).
set(hold:=fun b len=>X b len \/ (b=ws/\len=w2n(Yx item)-w2n ws) \/
(b=bs/\len=w2n(YE bs)+64-w2n bs)).
assert(Hold:Yav hold item).
{ intros b len c width[Own|[(-> & ->)|(-> & ->)]]Seg.
- exact(Clear b len c width Own Seg).
- left;pose proof(YtL s hp item Ready0 c width Seg);lia.
- destruct(proj1(Loc c width Seg));destruct Order;unfold YU;lia. }
assert(Range0:forall b len,hold b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Own|[(-> & ->)|(-> & ->)]];[exact(Fit b len Own)|lia|destruct Order;lia]. }
set(protected:=fun b len=>88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\Yav(Y8F b len)item).
assert(Extend:forall b len,hold b len ->protected b len).
{ intros b len I;destruct(Range0 b len I)as(L&W&E);refine(conj L(conj W(conj E _))).
intros u m c k(-> & ->)Seg;exact(Hold b len c k I Seg). }
destruct(Yi1t input ctxt s0 fuel sys s t lower hp ws item protected ret D Sys At U P Work H WC Reader
(fun b len c k I=>proj2(proj2(proj2 I))b len c k(conj eq_refl eq_refl))
(fun b len I=>conj(proj1 I)(conj(proj1(proj2 I))(proj1(proj2(proj2 I)))))Run Time)
as(stop&next&Top&Ready&AllSep&AllKeep).
pose proof(fun b len c k I=>AllSep b len c k(Extend b len I))as Protected.
pose proof(fun b len a I=>AllKeep b len a(Extend b len I))as Keep.
assert(Away:Yav X next)by(intros b len c k I;exact(Protected b len c k(or_introl I))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:Ygd s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(Yco,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yo in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf5I ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9C.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Yco,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yho Yco s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yo in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(LayoutKeep:forall a,Yh9 bs tx msg tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,read_segments bs tx msg tables b len ->YB b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(ReadFit b len I).
refine(Keep b len a(or_introl(or_introl I))Cell _ _);unfold YB in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
intros a[C|[C|[C|(r&b&len&I&Sg&C)]]].
- apply(Frame bs 80 a);[left;auto|exact C].
- apply(Frame tx 72 a);[right;left;auto|exact C].
- apply(Frame msg 176 a);[right;right;left;auto|exact C].
- apply(Frame b len a);[do 3 right;exists r;auto|exact C].
}
split.
{ refine(Yi1p s t bs tx msg fence first ws item next _
(ex_intro _ hp(conj H(conj Align(conj Limit(conj Min WC)))))
(ex_intro _ stop(conj Top(conj Al(conj(proj2 Span)(conj Min Ready)))))
(YZl s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay Top Al Span Bs Ts Dom Byte LayoutKeep)_).
- exists(YS bs pl rows n bo arr tx log builder fence first),hp,old,fresh,warm;exact Lay.
- intros h0 P0 b len L Width End Disj c k d size(-> & ->)Seg.
unfold Yo in P0;rewrite H in P0;injection P0 as<-.
exact(AllSep b len d size(conj L(conj Width(conj End Disj)))Seg). }
exists next;split.
- intros c k Sg;split.
+pose proof(Protected bs(w2n(YE bs)+64-w2n bs)c k(or_intror(or_intror(conj eq_refl eq_refl)))Sg)as Zone.
unfold YU in Zone;destruct Order;lia.
+split.
*apply(Away tx 72 c k);[left;right;left;auto|exact Sg].
*apply(Away msg 176 c k);[left;right;right;left;auto|exact Sg].
- split.
1:{ intros(lo&hi&Minimum&Placed).
exists lo,hi;split;[exact Minimum|].
apply(Yrg s t ws bs lo hi _ Placed Slot Span0).
intros a L U0.
refine(Keep ws(w2n(Yx item)-w2n ws)a(or_intror(or_introl(conj eq_refl eq_refl)))_ _ _).
- unfold YB;lia.
- lia.
- intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
split;[exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))|].
split.
+intros b len[Ws|Sg];[apply Key;now left|].
destruct(Away _ _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))Sg);[right|left];assumption.
+split.
*intros b len[Ws|Sg];[apply Kb;now left|].
destruct(Away _ _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))Sg);[right|left];assumption.
*exists stop,old,fresh,warm;split.
-- apply(YqN s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Top Al Span Bs Ts Dom Byte).
exact LayoutKeep.
-- intros r I c k b len[Ws|Sg]Rw;[apply(Sep r I c k b len);[now left|exact Rw]|].
assert(Z:X b len)by(left;do 3 right;exists r;auto).
destruct(Away b len c k Z Sg);[right|left];assumption.
Qed.

Theorem Yi1w input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=Yi1u bs tx msg kb tables in
reached QG.entry_call start YA sys ->reached YA sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n ws<=w2n msg ->Yaj bs tx ->
YaC s ws item ->Yfab ws item bs ->
(forall b len,YnP ws item b len ->YU b len kb 32) ->
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->Yav(YnP ws item)r) ->
YgIH s ws ->Ytb bs tx msg item ->
w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yhzk start t msg false.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
destruct(Yi1v input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_&next&Gaps&_&Cache).
exists ws,next,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj _(conj Cache Order)))).
intros b len c k(-> & ->)Seg;exact(proj2(proj2(Gaps c k Seg))).
Qed.
End QcKb.

Module QcKc.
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
Import QGb Qjg QbZ2 QbSR QbZE QbTl QbTs QbND Qiz QY QT QU QaJ Qap Qkb QdH QQ Qa8 QmF QsN Q47 Qab Q2b Qaf Qao QJ Qcd Qac QcJz QcK0 QcJl QN Qas Qa2 Qaz Qby Qee Qae QcKX QcJb QhF Qw3 Qaa Qaq QbNV QaWt QcKY QcKb QaV Qaj Qai QG QbgZ Qbga Qfy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yi1x {F}(h x:state 64 F)bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt:
mapped h ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yaj bs tx ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygw h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd h ws bs ->w2n kb+128<=w2n ws ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
p=Yh guestFn_get_storage_original/\
let c:=set_locals ls(dec_clock x)in
Ycd c ws bs/\YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Ygw c bs target/\Ya c(strlit "addr")target.
Proof.
intros M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW At Here En.
destruct(Yhy3 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 KB Order All Cache x site args At Here)
as(Slab&Cx&Keys&Shape&_).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVj h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YLO x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
split;[reflexivity|].
split.
{ refine(Yhb h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros ptr L H;exact(Slab ptr ltac:(lia)H). }
split;[exact(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)|].
exact(conj(YhQ x c bs target eq_refl(Keys target Key))Addr).
Qed.

Definition Yi1y {F}(start h:state 64 F)msg:=
exists bs pl rows n bo arr tx log builder fence first ev kb a b ws cache cm target,
w2n ws<=w2n bs/\Ya9 start ws/\
Ytb bs tx msg cache/\
Ycd h ws bs/\w2n kb+128<=w2n ws/\
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b/\
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\YH ev/\
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\88<=w2n kb/\
Yaj bs tx/\
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) /\
Yq4 ev cm kb/\
Yj h ev 112=Word cm/\Yj h cm 32=Word target/\Ygw h bs target/\
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first.

Lemma Yi1z {F}(start s t:state 64 F)msg:
Yl t=Yl s ->Yhzk start s msg false ->Yhzk start t msg false.
Proof.
intros E(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&W&L&A&C&O).
exists ws,item,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj W(conj L(conj A(conj(YcK s t ws item kb bs pl rows n bo arr tx log builder msg fence first E C)O)))).
Qed.

Theorem Yi20 input ctxt s0 k lower sys h msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->
mapped h ->Yi1y start h msg ->
forall site x args p ls rt f,lreach(Yh guestFn_op_sstore)h site x ->
YN site f args ->QJ.entry_call x f args p ls rt ->
(f=strlit "get_storage_original" ->Yhzk start(set_locals ls(dec_clock x))msg true) /\
(f=strlit "get_storage" ->Yhzk start(set_locals ls(dec_clock x))msg false).
Proof.
intros D start Sys VisitH U P Cut M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ev&kb&a&b&ws&cache&cm&target&
WS&Work&Loc&Placed&PW&Links&Ev&Fr&Kb&K88&Order&All&Safe&Ptr&Cell&Key&Cache)
site x args p ls rt f At Here En.
assert(Lo:w2n bs+80<=w2n msg).
{ pose proof(proj1 Links)as(_&_&_&_&_&_&_&BT&TF&FM&_);lia. }
assert(Low:w2n ws<=w2n msg)by lia.
assert(Sep:Yav(YhyU msg)cache).
{ intros c len d size(-> & ->)Seg;exact(proj2(proj2(Loc d size Seg))). }
assert(Old:forall u site0 args0 body ol ort,
lreach(Yh guestFn_op_sstore)h site0 u ->YN site0(strlit "get_storage_original")args0 ->
QJ.entry_call u(strlit "get_storage_original")args0 body ol ort ->
body=Yh guestFn_get_storage_original/\
let c:=set_locals ol(dec_clock u)in
Ycd c ws bs/\YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Ygw c bs target/\Ya c(strlit "addr")target).
{ intros u site0 args0 body ol ort;exact(Yi1x h u bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site0 args0 body ol ort M Links Ev Fr Kb K88 ltac:(lia)Order All Safe Ptr Cell Key Cache Placed PW). }
split;intro Eq;subst f.
- destruct(Old _ _ _ _ _ _ At Here En)as(_&_&C&K&Addr).
exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj Sep(conj C _)))).
exists target;exact(conj K Addr).
- destruct(YMM h x site args At Here)as(_&u&op&ol&ort&value&z&Visit&Called&Enter&Read&E).
refine(Yi1z start z(set_locals ls(dec_clock x))msg ltac:(rewrite E;reflexivity)_).
destruct(Old _ _ _ _ _ _ Visit Called Enter)as(-> &Pc&C&K&Addr).
set(c:=set_locals ol(dec_clock u))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Hit.
destruct(YZB _ h c z target value Hit(YP _ _(proj1 M)_ _ Hit)Addr Read)
as[Frame|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&B&AtWitness&Run&Exit)].
+exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj Work(conj Low(conj Sep(conj(YcK c z ws cache kb bs pl rows n bo arr tx log builder msg fence first Frame C)Order)))).
+refine(Yi1z start done_ z msg Exit _).
pose proof(Y1J mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb target val
(YcK c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry C)
(YhQ c mark bs target Entry K) (path_mapped _ _ _ _ M AtMark)A Write)as Ck.
destruct(YcK marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)
as(Live&Gap&KB&hp&o&f&w&Lay&Apart).
pose proof(Yn _ _ _ _ _ _ VisitH AtWitness)as Path.
pose proof(YaO _ _ _ _ Path)as Time;rewrite Run in Time.
destruct(Yi1l c mark marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first target val
C Pc(path_mapped _ _ _ _ M AtMark)Entry A Write Next
(YcK marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck))
as(lo&hi&Minimum&Bound&Forest).
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _(N.le_trans _ _ _ Cut Time)(evaluate_clock _ _ _ _ Run)).
pose proof(Yi1n input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
exact(Yi1w input ctxt s0 k sys before done_ lower ws cache kb bs pl rows n bo arr tx log builder msg fence first
hp o f w value D Sys Path U P Work Low Order Live Gap KB Lay Apart Ready Loc WS K88
ltac:(lia)Run(N.le_trans _ _ _ Cut Time)).
Qed.

Definition Yi21 {F}(start:state 64 F)lower(s:state 64 F)ev rec msg:=
forall h,reached YA s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
Yi1y start h msg/\
forall site args x body ls rt v z,
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->qbb s ev rec x ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yhzi(set_locals ls(dec_clock x))msg.

Theorem Yi22 input ctxt s0 k lower s ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,s))) ->
mapped s ->Yi21 start lower s ev rec msg ->Yhzl start lower s ev rec msg.
Proof.
intros D start Sys U P Cut M Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame)as(Seed&Write).
destruct(Yi20 input ctxt s0 k lower s h msg D Sys At U P Cut(path_mapped _ _ _ _ M At)Seed site x args body ls rt f Lex Here En)
as(Old&Current).
refine(conj Old(conj Current _)).
intro E;subst f;exact(Write site args x body ls rt v z Lex Here Q En Run Time).
Qed.
End QcKc.

Module Qt4.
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
Import alignment.
Import SourceSemantics.
Import alignment.
Import QgZ QeE Qah Qau QaJ QaT Qaj QcY Qdx Qmz QaC Qca Qbk QbBm QcJp QQ Qc8 Qaf QJ QaI QN QG Qaz Qby QbBl Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yi23 input ctxt s0 k s bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n Yz ->
exists log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
w2n(YE bs)+64<=w2n log/\w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block&B&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as<-.
destruct(YAH start st M(Yae _ _ _ D)Visit)as(buf&log&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
assert(Floor:YjA(Yks(w2n log+YJ))st).
{ exists stop;split;[exact Pt|unfold Yks;lia]. }
destruct(YfJs st _ Cs Floor(YfJw input ctxt s0 k st D Visit)_ _ From)as(w&W&Bound).
rewrite Ts in W;injection W as<-.
assert(Keep:forall key,Y46 key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key[Stable All];exact(proj2(Yak _ _ All _ _ _ _ Cs Stable From)). }
destruct journal_globals_fixed as[J0 Cap0].
exists log;rewrite(Keep _ J0),(Keep _ Cap0).
refine(conj J(conj Cap(conj Pre(conj _ _)))).
- pose proof(YlF _ Limit);lia.
- destruct Bound as[->|Ok];[change(w2n block+80<=0)in Fit;lia|exact Ok].
Qed.

Definition Yi24(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=
exists bs pl rows n bo arr tx log builder msg fence first,
Yam s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).

Theorem Yi25 input ctxt s0 k s ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
Yi24 s ev rec ->Yhyq s ev rec.
Proof.
intros D start Site(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&J).
pose proof R as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yi23 input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))
as(l&H&Cap&_&Before&After).
rewrite J in H;injection H as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.
End Qt4.

Module QcKd.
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
Import Qjl QbYV Qhh QbTe Qb6 Qbbf QDI Qiz QT Qan QrP Qm5 QaC QgL Qai Qao QJ QeI QcKQ Qaa Qa2 QG Qar QbU5 QbgP QbMy QOu QbMu Qa8 Qbc QcKR Qaz Qae QbUY QbTk QbU8 QbTn QbTo Qce Qap QAA QQ QcKS QN Qby Qac Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Definition YAV {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin:=
Yi1E x bs pl rows n bo arr tx log builder msg fence first kb(snd origin) /\
Yi1G x bs tx msg fence first origin.

Theorem Yi26 {F}(h t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first kb origin lower
r site0 x0 args0:
let I:=fun x=>YAV x bs pl rows n bo arr tx log builder msg fence first kb origin in
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=scratchStart ->Yaj bs tx ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->YN site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->YN site0(strlit "set_storage")args0 ->I x0.
Proof.
intros I M Ev Fr Kb Low Fit Room Order Gap After All Writers Init Run Time At Here.
refine(YgKy h t ev I r lower site0 x0 args0 M Ev Fr _ _ _ Init Run Time At Here).
- intros x y E((Ix&prior&address&lo&items&OK&Rows) &Q).
split.
+split;[exact(YdM x y bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(YcN x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
ltac:(destruct Order;lia)After E Rows).
+exact(Yi1H x y bs tx msg fence first origin(Ya1 x y bs tx msg fence first E)Q).
- intros x y _(G&D&B&W) (Rows&Q).
exact(Yi1I bs pl rows n bo arr tx log builder msg fence first kb origin x y
Low Fit Order Gap After G D B(or_introl W)Rows Q).
- intros site f args x body ls rt v z[Prefix|Other]Lex Call Pre En Body End.
2:{ exact(Writers site f args x body ls rt v z Other Lex Call Pre En Body End). }
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDh Lex))Ev)as Ex.
destruct(YIC h x z ev kb bs site f args body ls rt v M Kb Room ltac:(pose proof(w2n_lt log);lia)
Lex Call Prefix En Body Ex(All site x Lex))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Yi1I bs pl rows n bo arr tx log builder msg fence first kb origin x z
Low Fit Order Gap After Gl D B _(proj1 Pre)(proj2 Pre)).
destruct Eff as[S|W];[left|now right].
intros a EndA;apply S;intro Bad;pose proof(YuB ev a Fr Bad);lia.
Qed.
End QcKd.

Module QcKe.
Import QcKS QrP QDI Qb6 Qkb QcJz QcJf.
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
Import Qid QGb Qjg QhF Qw3 QbgZ Qef QbNV QY QT Qkv QNW QaJ QaF QEe QgL Qkb QdX QmF Qkz Qaf Qao QJ Qcd Qac QcKc QcJz Qaa QN Qa2 QG Qee Qfy QcKQ Qhh QbZ2 Qan QaC QQ Qap Qae Qab Qm5 Qai QcKR QbZH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yi27 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
YkB s bs pl rows n bo arr tx log builder msg fence first.

Theorem Yi28 input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
reached YA s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
YF s ev ->YlU bs pl rows n bo arr tx log builder msg fence first s ->
YoK s ->YcB bs tx msg fence first s ev ->
Yi27 s bs pl rows n bo arr tx log builder msg fence first ->
Yi1y start h msg/\
exists kb cm target,YH ev/\FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\w2n kb+32<=scratchStart/\
Yq4 ev cm kb/\Yj h ev 112=Word cm/\Yj h cm 32=Word target/\
Ycv bs tx msg fence first h target.
Proof.
intros D start Site At E Ev(child&rec&a&b&Fr&Lo&Gap&Stack&L)
(bs0&tx0&B&T&Code&Reads)Target Head.
pose proof(proj1 Stack)as Ch;unfold YF in Ev,Ch;rewrite Ev in Ch;injection Ch as<-.
pose proof(proj1 L)as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
assert(Ix:YdR s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Reads)).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Low&_&BL&Kb&Fit).
rewrite Bs in BL;injection BL as<-.
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Kb)
as(Order&ws&cache&WS&Work&PW&Loc&Placed&Cache&_).
destruct(YGV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm&target&Ptr&Cell&Safe&Key).
pose proof(Yil s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St&Lh).
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Mem:memory h=memory s)by exact(f_equal(@memory _ _)E).
split.
2:{ exists kb,cm,target.
refine(conj Fr(conj(proj1 St)_)).
split;[rewrite G;exact Kb|].
split;[change(w2n Yz)with scratchStart in Max;lia|].
split;[exact Safe|].
destruct(YfT bs tx msg fence first s h ev E Target)
as(p&value&P&C&KeyAt&_).
unfold Yj in P,C;rewrite Mem in P,C;unfold Yj in Ptr,Cell.
rewrite Ptr in P;injection P as<-;rewrite Cell in C;injection C as<-.
unfold Yj;rewrite Mem;exact(conj Ptr(conj Cell KeyAt)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ev,kb,a,b,ws,cache,cm,target.
refine(conj WS(conj Work(conj Loc(conj(Yom s h ws bs E Placed)(conj PW(conj Lh(conj(proj1 St)(conj Fr _)))))))).
split;[rewrite G;exact Kb|].
change(2701131776<=w2n kb)in Low.
assert(K88:88<=w2n kb)by lia.
refine(conj K88(conj Order _)).
split.
- intros q u Lex.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Lex))as Visit.
destruct(Ylp input ctxt s0 k s q u D Site Visit)as(other&Bo&Sk).
assert(C:code s=Yi)by exact(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Site).
rewrite(YCv s u _ C Visit),Bs in Bo;injection Bo as<-;exact Sk.
- split;[exact Safe|].
split;[unfold Yj;rewrite Mem;exact Ptr|].
split;[unfold Yj;rewrite Mem;exact Cell|].
exact(conj(YhQ s h bs target E Key)(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)).
Qed.

Definition Yi29 {F}(start:state 64 F)lower(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=
Yi27 s bs pl rows n bo arr tx log builder msg fence first/\

forall h,reached YA s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
forall site args x body ls rt v z,
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->qbb s ev rec x ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
(Ycb h bs tx msg fence first target ->Ycb x bs tx msg fence first target) /\
Yi1E x bs pl rows n bo arr tx log builder msg fence first kb Gd/\
Yb6 h x bs tx msg fence first.

Definition Yi2A {F}(start:state 64 F)lower(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=
forall h,reached YA s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
Yi1y start h msg/\
forall site args x body ls rt v z,
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->qbb s ev rec x ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yhzi(set_locals ls(dec_clock x))msg/\
(forall watch,(forall kb,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yb6 s(set_locals ls(dec_clock x))bs tx msg fence first ->
forall prior address lo items,Gd address items ->
Ybw x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
Yi18(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb watch) ->
Yhy8(set_locals ls(dec_clock x))msg watch).

Lemma Yi2B {F}(start:state 64 F)lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):
Yi2A start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->
Yi21 start lower s ev rec msg.
Proof.
intros Both h At E;destruct(Both h At E)as(Read&Write).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
exact(proj1(Write site args x body ls rt v z Lex Here Q En Run Time)).
Qed.

Theorem Yi2C input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
YF s ev ->YlU bs pl rows n bo arr tx log builder msg fence first s ->
YoK s ->YcB bs tx msg fence first s ev ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
mapped s ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yi29 start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->
Yi2A start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target U P M Low B L(Seed&Write)h At Frame.
destruct(Yi28 input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site At Frame Ev Warm Core Target Seed)as(Read&kb&cm&target&Fr&Name&Kb&Fit&Safe&Ptr&Cell&Query).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
destruct(Write h At Frame site args x body ls rt v z Lex Here Q En Run Time kb cm target Kb Ptr Cell)as(Carry& (Indexes&prior&address&lo&items&OK&Data) &Pass).
assert(Rows:Yi1C x bs pl rows n bo arr tx log builder msg fence first kb).
{ split;[exact Indexes|exists prior,address,lo,items;exact Data]. }
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(proj1(YRV h x ev cm target kb site args body ls rt Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En))as Body.
assert(Qx:YcL bs target \/Ycb x bs tx msg fence first target).
{ destruct Query as[Old|New];[now left|right;exact(Carry New)]. }
destruct(Yi1D input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb
D(Qaa.Yn _ _ _ _ _ _ Site At)U P Low B L Lex Here En Body Qx Rows)as(Mode&Ready).
destruct(Yi1A h x ev cm target kb site args body ls rt v z lower bs pl rows n bo arr tx log builder msg fence first
Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En Low B L Mode Run Time Ready)as(Ordinary&Packet).
split;[exact Ordinary|intros watch R;apply Packet;refine(R kb Kb _ prior address lo items OK Data)].
refine(YeL s h _ bs tx msg fence first(Ya1 s h _ _ _ _ _ Frame)_).
exact(YeL h x _ bs tx msg fence first Pass(Ya1 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl)).
Qed.
End QcKe.

Module QcKf.
Import QcKS.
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
Import Qhh QbkQ QbS7 Qb6 Qbd QrP QaC QkU QakJ Qd5 QcKd QN QaQ Qad Qae QIF QZ Qb9 QY Qbt QaW Qaq Qas.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Yi2D {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb(origin:Yi1F F)stop prior address lo items hp old fresh warm:
w2n log+YJ<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
Yo t stop ->aligned 3 stop ->w2n stop<=w2n Yz ->
(forall hp,Yo s hp ->w2n hp<=w2n stop) ->
snd origin address items ->
Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall a,Y7z bs tx msg log(items++(old++fresh)++warm)a ->memory t a=memory s a) ->
(YAV s bs pl rows n bo arr tx log builder msg fence first kb origin ->
YAV t bs pl rows n bo arr tx log builder msg fence first kb origin) /\
Yfu s t tx msg/\
Ybw t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Proof.
intros After D B Names Bs Ts P Al Limit Grow
OK Rows Lay Frame.
pose proof(proj1 Lay)as H.
specialize(Grow hp H).
pose proof(Ygui s t stop bs pl rows n bo arr tx prior log kb address builder msg fence first lo hp old fresh warm items
Rows Lay After D B Names Bs Ts Frame P Al(conj Grow Limit))as Post.
assert(Keep:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a A;apply Frame;left.
destruct A as[X|[X|[X|(r&b&len&I&Sg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
2:{ split;[|exact Post].
pose proof Post as(_& (_&_&_&_&_&Rt&_) &_).
pose proof Lay as(_&_&Max&_&TF&FM&Top&Fit&_&_&_&Tx&_&Group&_).
refine(YgOT s t bs pl rows n bo arr tx log builder msg fence first Rt D B _ _ _).
- unfold Yj;apply Keep;right;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply Keep;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybl _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya7 s hp hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst q.
apply Keep;do 3 right;exists r,b,len;auto. }
intros((Ix&_) &Q).
split.
- split.
+destruct Ix as((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb).
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YdgG s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false
(Build_record_table 8 20 24 32)a Lay(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow D B Keep)as(As&Ar).
destruct(YdgG s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true
_ b Lay Bin ltac:(change(72+8<=80);lia)Sb Rb Grow D B Keep)as(Bs' &Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs'(conj Br Wb)))].
+exists prior,address,lo,items;split;[exact OK|].
exact Post.
- exact(Yi1H s t bs tx msg fence first origin
(YZl s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay P Al(conj Grow Limit)Bs Ts D B Keep)Q).
Qed.
End QcKf.

Module QcKg.
Import QcKS.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QZ5 QcM QbNV Qb9C Qb8y QbSp Qcv Qah QRe Qau Qb8n QaJ Qaj QfQ Qd5 QQ Qa8 Qab Qai Q2b Qao QJ Qcd QcK0 QcKa Qcq Qaa Qbj QN Qaq Qas QG Qaz Qad Qfy QfJ Qan QbS7 QrP QaC QkU QcKb QcKf QcKd Qae QIF.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Definition Y58 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb item(Gd:row_guard) :=
(forall b len,YZ item b len ->YU log YJ b len) /\
exists prior address lo inner,Gd address inner/\
Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner/\
forall r,List.In r inner ->Yav(YZ item)r.

Definition Yi2E bs tx msg log tables b len:=
read_segments bs tx msg tables b len \/ (b=log/\len=YJ).

Theorem Yi2F input ctxt s0 fuel sys s t lower ws item kb(target:Yi1F HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached QG.entry_call start YA sys ->reached YA sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YaC s ws item ->YgIH s ws ->
(exists prior address lo inner hp old fresh warm,snd target address inner/\
Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner/\
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\
Yav(Yi2E bs tx msg log(inner++(old++fresh)++warm))item) ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(YAV s bs pl rows n bo arr tx log builder msg fence first kb target ->
YAV t bs pl rows n bo arr tx log builder msg fence first kb target) /\
Yfu s t tx msg/\
(forall next,YaC t ws next ->
Y58 t bs pl rows n bo arr tx log builder msg fence first kb next(snd target)).
Proof.
intros D start Sys At U P Work WS Before After(h&Ptr&_&_&Min&WC)Reader
(prior&address&lo&inner&hp&old&fresh&warm&OK&Rows&Lay&Clear)Run Time.
set(tables:=inner++(old++fresh)++warm)in*.
set(X:=Yi2E bs tx msg log tables)in*.
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(YhyO input ctxt s0 fuel sys Yco s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|(-> & ->)];try solve[lia].
2:{ change(YJ)with 16777216;change(YJ)with 16777216 in After;lia. }
pose proof(Yf4N s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(YcA s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YG)with 2701132496 in Sponge;lia. }
destruct(Yi1t input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)
as(stop&next&Top&Ready&Away&Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:Ygd s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(Yco,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yo in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf5I ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9C.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Yco,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yho Yco s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yo in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Counters:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name I;apply Names;destruct I as[<-|[<-|[<-|[]]]];unfold Yf5I;cbn[List.In];tauto. }
assert(Cells:forall a,Y7z bs tx msg log tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,X b len ->YB b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YB in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
intros a[[C|[C|[C|(r&b&len&I&Sg&C)]]]|C].
+apply(Frame bs 80 a);[left;left;auto|exact C].
+apply(Frame tx 72 a);[left;right;left;auto|exact C].
+apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+apply(Frame b len a);[left;do 3 right;exists r;auto|exact C].
+apply(Frame log YJ a);[right;auto|exact C].
}
destruct(Yi2D s t bs pl rows n bo arr tx log builder msg fence first kb target stop
prior address lo inner hp old fresh warm After Dom Byte Counters Bs Ts Top Al(proj2 Span)
ltac:(intros h0 P0;unfold Yo in P0;rewrite H in P0;injection P0 as<-;exact(proj1 Span))
OK Rows Lay Cells)as(Post&Records&RowsT).
split;[exact Post|split;[exact Records|]].
intros q Live.
assert(LiveNext:YaC t ws next)by(exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))).
pose proof(proj2(live_cache_unique t ws next ws q LiveNext Live))as ->.
split.
- intros b len Seg;exact(Away log YJ b len(or_intror(conj eq_refl eq_refl))Seg).
- exists prior,address,lo,inner;split;[exact OK|split;[exact RowsT|]].
intros r I c k b len Seg Part.
assert(Own:X b len).
{ left;do 3 right;exists r;split;[apply in_or_app;now left|exact Part]. }
destruct(Away b len c k Own Seg);[right|left];assumption.
Qed.
End QcKg.

Module QcKh.
Import QcKS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QGb Qjg QbMy QOu Qbgc QbTk QbZE QbTn QbTo QDI QbMu QbN3 QT Qa3 Qun Qvz QrP Qap Qh3 QaC QeA QdH QQ Qa8 Qab Qao Qac QcKg QcJb QN Qa2 Qaz Qby Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.

Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem Yi2G {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(Gd:row_guard):
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yaj bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Y58 h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->
forall x site args ls,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->
Y58(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb cache Gd.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After(Log&prior&address&lo&items&OK&Rows&Sep)x site args ls Lex Here.
split;[exact Log|exists prior,address,lo,items;split;[exact OK|split;[|exact Sep]]].
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
Ybw u bs pl rows n bo arr tx prior log kb address builder msg fence first lo items).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z E(Name&R);split.
- rewrite(f_equal(@globals 64 _)E:globals z=globals u);exact Name.
- exact(YcN u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E R). }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
assert(Whole:YlC opcode h P Y3o).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E&Ru).
apply(Move z(Yl z)eq_refl).
unfold Y3o in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(YIC h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Prefix En Run E(All q u Visit))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[now rewrite G|].
destruct Eff as[S|[Early|Key]].
+refine(YyO u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before After(conj G(conj D(conj B _)))Ru).
intros ptr H;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);change scratchStart with(w2n Yz)in H;lia.
+exact(YfyD u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb
Low ltac:(lia)Before After G D B Early Ru).
+exact(YEa u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
(proj1 Order)Gap After G D B Key Ru).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(Yhy2 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)u q argv Visit Call)as(_&Cu&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En YwC)as ->.
set(en:=set_locals ls0(dec_clock u))in*.
split;[exact(eq_trans(YbG(strlit "ev")_(Ybx _ 8)_ ProofBatch0096.QbZE.warm_ev en z _(proj1 Mu)Run)E)|].
destruct(proj1(YgnV en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E(All q u Visit) (Yit u en fl ev c d eq_refl Car)L Order
(YcK u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Run))
as(e&t&top&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&Exit).
pose proof(YEa u e bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
(proj1 Order)Gap After G D B W Ru)as Re.
exact(YcN t z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After Exit
(YfyN e t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items d top(YE bs) (n2w 1)rv
Me After Re(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
destruct(YgJr h x P site args(proj1 M)(Move h(Yl h)eq_refl(conj Ev Rows))Whole Lex Here)as(End&_).
exact(proj2(Move(Yl x) (set_locals ls(dec_clock x))eq_refl End)).
Qed.
End QcKh.

Module QcKi.
Import QcKS.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QcM Qjg QbSp QrP QaJ QaC Qa8 Qai Q2b QJ Qcd QcKg Qfy QcKd QN Qaq Qas QG QIF.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Yi2H input ctxt s0 fuel sys s t lower ws item kb(target:Yi1F HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached QG.entry_call start YA sys ->reached YA sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ytb bs tx msg item ->YgIH s ws ->Yaj bs tx ->
Y58 s bs pl rows n bo arr tx log builder msg fence first kb item(snd target) ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(YAV s bs pl rows n bo arr tx log builder msg fence first kb target ->
YAV t bs pl rows n bo arr tx log builder msg fence first kb target) /\
Yfu s t tx msg/\
(forall next,YaC t ws next ->
Y58 t bs pl rows n bo arr tx log builder msg fence first kb next(snd target)).
Proof.
intros D start Sys At U P Work WS Before After(Live&_&_&hp&old&fresh&warm&Lay&Sep)
Loc Reader Order(Log&prior&address&lo&inner&OK&Rows&Inner)Run Time.
refine(Yi2F input ctxt s0 fuel sys s t lower ws item kb target bs pl rows n bo arr tx log builder msg fence first ret
D Sys At U P Work WS Before After Live Reader _ Run Time).
exists prior,address,lo,inner,hp,old,fresh,warm;split;[exact OK|]. refine(conj Rows(conj Lay _)).
intros b len c k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|(-> & ->)]Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold YU;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- apply in_app_or in I;destruct I as[In|In].
+exact(YDt item r(Inner r In)b len c k Sg Seg).
+destruct(Sep r In c k b len(or_intror Seg)Sg);[right|left];assumption.
- exact(Log c k Seg).
Qed.
End QcKi.

Module QcKj.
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
Import Qjl QbYV Qhh QbTe Qb6 Qbbf QDI Qiz QT Qan QrP Qm5 QaC QgL Qai Qao QJ QeI QcKQ Qaa Qa2 QG Qar QbU5 QbgP QbMy QOu QbMu Qa8 Qbc QcKR Qaz Qae QbUY QbTk QbU8 QbTn QbTo Qce Qap QAA QQ QcKS QN Qby Qac Qab QU QaA QbN1 QbN3 QbTp QY QaI QaR Qas Qb9 Qad QaQ QgD QiD Qcp QcKd Qbgf Qbgq QbgZ Qaiu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem setter_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin addr rv:
mapped s ->w2n log+YJ<=w2n tx ->Ygw s bs addr ->
YAV s bs pl rows n bo arr tx log builder msg fence first kb origin ->
Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
YAV t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Ready((Ix&prior&address&lo&inner&OK&Rows) &Q)Arg Run.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split.
+exact(conj(YddP s t bs pl rows n bo arr tx log builder msg fence first rv Tables(proj1 Ix)M Run)
(YgoL s t bs pl rows n bo arr tx log builder msg fence first addr rv Tables Ready M Arg Run)).
+exists prior,address,lo,inner;split;[exact OK|].
exact(proj2(Ygnl s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner addr rv
M After Ready Rows Arg Run)).
- refine(Yi1H s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid s bs tx msg fence first base X Tables RX)as Joined.
apply(Yd0 t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Ygnk s t bs tx msg fence first addr rv O M Ready Arg Run Joined BsR TxR MsgR)).
Qed.
End QcKj.

Module QcKk.
Import QcKS QcKZ QcK2.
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
Import QGb Qjg QbZ2 QbSR QbZE QbTl QbTs QbND Qiz QY QT QU QaJ Qap Qkb QdH QQ Qa8 QmF QsN Q47 Qab Q2b Qaf Qao QJ Qcd Qac QcJz QcK0 QcJl QN Qas Qa2 Qaz Qby Qee Qae QcKX QcJb QhF Qw3 Qaa Qaq QbNV QaWt QcKY QcKb QaV Qaj Qai QG QbgZ Qbga Qfy QcKj QcKi Qbgf QcKR QcKd QDI Qb6 Qhh QeI QaC QIF QbXb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QbNI QbEi.

Import QcKg QaI.
Definition Yi2I {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws(Gd:row_guard):=
Ycd x ws bs/\exists next,
YbF x ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ytb bs tx msg next/\
Y58 x bs pl rows n bo arr tx log builder msg fence first kb next Gd.

Lemma Yi2J {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws(Gd:row_guard):
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yl y=Yl x ->
Yi2I x bs pl rows n bo arr tx log builder msg fence first kb ws Gd ->
Yi2I y bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros B L E(Placed&next&C&Loc&Log&prior&address&low&inner&OK&Rows&Sep).
split;[exact(Yom x y ws bs E Placed)|].
exists next;refine(conj(YcK x y ws next kb bs pl rows n bo arr tx log builder msg fence first E C)(conj Loc(conj Log _))).
exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]].
exact(YcN x y bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L E Rows).
Qed.

Theorem Yi2K input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>YAV x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached QG.entry_call start YA sys ->
reached YA sys body c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd c ws bs ->Ytb bs tx msg item ->Yaj bs tx ->
Ygw c bs addr ->Ya c(strlit "addr")addr ->
Y58 c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->
(body=Yh guestFn_get_storage_original \/body=YBh) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->
(I c ->I t) /\Yfu c t tx msg/\
(88<=w2n kb ->w2n kb+32<=w2n bs ->
(forall watch,Yhzp c msg watch ->Yhzp t msg watch) /\
Yi2I t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)).
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,Yl y=Yl x ->I x ->I y).
{ intros x y E((Ix&prior&address&lo&inner&OK&Rows) &Q).
split.
- split;[exact(YdM x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(YcN x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(Yi1H x y bs tx msg fence first origin(Ya1 x y bs tx msg fence first E)Q). }
assert(PathCases:Yl t=Yl c \/exists en fin before last rv,
reached YA sys(Yh guestFn_record_pre_state_read)en/\Yl en=Yl c/\Ya en(strlit "addr")addr/\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin/\Ya before(strlit "addr")addr/\
reached YA sys Yco before/\evaluate(Yco,before)=(Some(panSem.Return v),last) /\Yl t=Yl last).
{ destruct Choice as[->| ->].
- exact(YZB _ sys c t addr v At(YP _ _(proj1 Ms)_ _ At)Addr Run).
- exact(Yfze _ sys c t addr v At(YP _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases
as[E|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&_&Path&Read&Exit)].
- split;[exact(Frame c t E)|split;[exact(Ygy c t tx msg E)|]].
intros _ _;split;[exact(Yi1o c t msg E)|]. apply(Yi2J c t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)B L E).
split;[exact Placed|exists item;exact(conj Cache(conj Loc Clear))].
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(YhQ c mark bs addr Entry Key)as Rk.
pose proof(Y1J mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(Yi1l c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val
Cache Placed Mm Entry A Write Next Cb)as(lo&hi&Minimum&Bound&Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaO _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Yi1n input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
assert(ClearB:Y58 before bs pl rows n bo arr tx log builder msg fence first kb item(snd origin)).
{
destruct Clear as(Log&prior&address&low&inner&OK&Rows&Sep).
split;[exact Log|exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]]].
apply(YcN marked before bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Next).
exact(proj2(Ygnl mark marked bs pl rows n bo arr tx log builder msg fence first prior kb address low inner addr val
Mm L Rk(YcN c mark bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Entry Rows)A Write)).
}
destruct(Yi2H input ctxt s0 k sys before done_ lower ws item kb origin bs pl rows n bo arr tx log builder msg fence first v
D Sys Path U P Work WS B L Cb Loc Ready Order ClearB Read Time)as(Advance&Records&Sep).
split.
+intro Init;apply(Frame done_ t Exit);apply Advance;apply(Frame marked before Next).
exact(setter_mark mark marked bs pl rows n bo arr tx log builder msg fence first kb origin addr val Mm L Rk
(Frame c mark Entry Init)A Write).
+split.
1:{ refine(YgB c mark t tx msg(Ygy c mark tx msg Entry)_).
refine(YgB mark marked t tx msg(YgRh mark marked bs pl rows n bo arr tx log builder msg fence first val _ _ Mm Write)_).
- destruct(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0.
- destruct Ck as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0.
- exact(YgB marked before t tx msg(Ygy marked before tx msg Next)
(YgB before done_ t tx msg Records(Ygy done_ t tx msg Exit))). }
intros K88 KB.
destruct Cb as(Live&Gap&KB0&hp&o&f&w&Lay&Apart).
pose proof Lay as(_&_&_&BT&TF&FM&MF&_).
destruct(Yi1v input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
hp o f w v D Sys Path U P Work ltac:(lia)Order Live Gap KB0 Lay Apart Ready Loc WS K88 KB Read Time)
as(Through&next&Gaps&Place&Prefix).
split.
{ intros watch W.
refine(Yi1o done_ t msg Exit watch(Through watch(Yi1o marked before msg Next watch _))).
exact(Yi1q mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
Mm Rk A Write(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
Ck watch(Yi1o c mark msg Entry watch W)). }
apply(Yi2J done_ t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)B L Exit).
split;[apply Place|exists next;exact(conj Prefix(conj Gaps(Sep next(proj1 Prefix))))].
apply(Yhb c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:Yam mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0. }
pose proof(Yi1k mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge&_);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c).
Qed.

Theorem Yi2L input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>YAV x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached QG.entry_call start YA sys ->
reached YA sys body c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd c ws bs ->Ytb bs tx msg item ->Yaj bs tx ->
Ygw c bs addr ->Ya c(strlit "addr")addr ->
I c ->Y58 c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->
(body=Yh guestFn_get_storage_original \/body=YBh) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Choice Run Cut.
exact(proj1(Yi2K input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut)Init).
Qed.

Theorem Yi2M input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>YAV x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_get_storage_original)c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd c ws bs ->Ytb bs tx msg item ->Yaj bs tx ->
Ygw c bs addr ->Ya c(strlit "addr")addr ->
I c ->Y58 c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->
evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear.
exact(Yi2L input ctxt s0 k lower sys(Yh guestFn_get_storage_original)c t
bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear(or_introl eq_refl)).
Qed.
End QcKk.

Module QcKl.
Import Base Classical.
Import words.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QbMU QbMV Qb8Z QbMW QY QU QQ Qa8 Qac Qb9 QaR QN Qaq Qas Qaz QKw QaQ Qad Qee Qbt QlF QaW Qcp Q1O QbND Qjg QGb QaI QaA QgG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yi2N {F}(s t:state 64 F)bs tx msg fence first(O:word 64->N->Prop):
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->
mapped s ->Y7 s bs tx msg fence first O ->
O(YE bs)64 ->YfW s tx(Build_record_table 24 52 56 32) ->
Yaj bs tx ->Ya s(strlit "k")(YE bs) ->
evaluate(YdX 24 "k",s)=(None,t) ->
Y7 t bs tx msg fence first O/\
(forall b len a,O b len ->YB b len a ->memory t a=memory s a) /\
(forall ws cache kb pl rows n bo arr log builder,
YbF s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YbF t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros BsR TxR MsgR M Tables Buffer(h&q&P&Q&R)Order K Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_&Group&_&Bounds).
destruct(Ybl s tx _ _ spec Tx Member)as(pre&item&post&Parts&Slot&Width&_).
set(tab:=Yx item).
set(key:=YE bs).
destruct(Yk9 s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(Mark:YfxH en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
assert(Query:mark_key en tab key).
{
assert(In:List.In item((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
pose proof(proj2 Slot)as Read;change(Yj s tx 24=Word(Yx item))in Read.
change(Yj s tx 24=Word(Yx q))in Q;rewrite Q in Read;injection Read as Eq.
pose proof(Ya7 s h hp q item(proj1 R)(proj1(proj1 Group item In))Eq)as Id.
subst q;unfold Yo in H,P;rewrite H in P;injection P as<-.
exists hp,item;split;[change(Yo(Yl en)hp);rewrite Entry;exact H|].
split;[reflexivity|split;[exact(Yh3 s en hp item Entry R)|]].
right;unfold key.
refine(YeeG hp item(YE bs)8 _ _ _ _).
- apply aligned_align.
- rewrite Width;change(record_key_size spec)with 52;lia.
- exact(proj2(proj2(Bounds _ _ Buffer))).
- intros base len ptr width(-> & ->)Seg;exact(proj2(proj1 Group item In)_ _ _ _ Buffer Seg). }
destruct(YfxJ en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me
(YuN s en bs tx msg fence first O Entry Tables)Mark(YfxD _ _ _ _ Query)T Key V Body)as(Final&Protected&_).
pose proof(YuN fin t bs tx msg fence first O Exit Final)as Own.
split;[exact Own|].
split.
2:{ intros ws0 cache kb pl rows n bo arr log builder Prefix.
apply(YcK fin t ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(Yfyg en fin ws0 cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret
(YcK s en ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)
Mark(YfxD _ _ _ _ Query)Me T Key V Body). }
intros b len a U C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Protected b len a U C).
Qed.
End QcKl.

Module QcKm.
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
Import Qeb QaA Qb8i Qb8x Qb8m QbNC QU QsF QrX QrP QaC QQ Qa8 QcKl Qb8A QN Qaq Qas Qaz QaQ Qb9g Qee QlF QaW QgG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yi2O {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kbuf address lo L:
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YJ<=w2n tx ->Yaj bs tx ->
YfW s tx(Build_record_table 24 52 56 32) ->
R s ->Ya s(strlit "k")(YE bs) ->evaluate(YdX 24 "k",s)=(None,t) ->
R t.
Proof.
intros R M After Order Links Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf43 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YF5(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
set(key:=YE bs).
destruct(Yi2N s t bs tx msg fence first O BsR TxR MsgR M Tables(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder)))Links Order K Run)as(Own&Keep&_).
destruct(Yf8L(YdX 24 "k")s t hp None ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop&Ptr&_&Grow&_).
pose proof(Yf59 s t bs tx msg fence first O hp spec "k" key Tables Member M K Run
(or_intror(or_introl eq_refl))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf44 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc0 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yc0 t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf4M s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
*exact(Yf2P t stop _ O _(fun b len Own=>or_introl Own)Gr).
*intros b len Own;exact(Bounds b len(or_introl Own)).
+intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(Yfye s t _(proj1 M)Run);cbn;auto.
+intros a Cell;exact(Keep tx 72 a TxR Cell).
+intros a Cell;apply(Keep log YJ a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+intros q I b len a;exact(Inner q b len a I).
Qed.
End QcKm.

Module QcKn.
Import QcKS.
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
Import Qeb QaA Qhh Qb6 QbTq QU QaC QQ Qa8 QcKd QcKl QcKm QiD QN Qaz QaQ Qee QlF QgG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yi2P {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin:
mapped s ->w2n log+YJ<=w2n tx ->Yaj bs tx ->
YfW s tx(Build_record_table 24 52 56 32) ->
YAV s bs pl rows n bo arr tx log builder msg fence first kb origin ->
Ya s(strlit "k")(YE bs) ->evaluate(YdX 24 "k",s)=(None,t) ->
YAV t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Order Links((Ix&prior&address&lo&inner&OK&Rows) &Q)Arg Run.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split.
+exact(YgK0 s t bs pl rows n bo arr tx log builder msg fence first(YE bs)
Tables Ix M Arg Run).
+exists prior,address,lo,inner;split;[exact OK|].
exact(Yi2O s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner
M After Order Links Rows Arg Run).
- refine(Yi1H s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid s bs tx msg fence first base X Tables RX)as Joined.
apply(Yd0 t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Yi2N s t bs tx msg fence first O BsR TxR MsgR M Joined(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder)))Links Order Arg Run)).
Qed.
End QcKn.

Module QcKo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QbN6 QGb Qjg QhF QbZ3 QbZ4 Qw3 QbgZ QbMu QbEi Qtz QbEg QY QT QBn QU Qbf QdI FirstDirectRows Qvz QZ Qh3 QaC QQ Qa8 Qbc Qac QcKi QcKd QcKS QcKl QcKm QcKn QN Qaq Qa2 Qaz Qby QFg QaQ Qee QaW Qay.
Import QcKg QgG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Theorem Yi2Q {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb target:
let I:=fun x=>YAV x bs pl rows n bo arr tx log builder msg fence first kb target in
let Clear:=fun x=>Y58 x bs pl rows n bo arr tx log builder msg fence first kb cache(snd target)in
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
I c ->Clear c ->88<=w2n ws ->Ycd c ws bs ->
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
Yga c tx ->
YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygw c bs addr ->evaluate(Yfv,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfv c YBh mid/\
evaluate(YBh,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
Ya mid(strlit "addr")addr/\Ygw mid bs addr/\
YbF mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Ycd mid ws bs/\I mid/\Clear mid.
Proof.
intros I Clear Low Room Gap After Init SepRows WS Place M Addr Sk Order Links Cache Key Run.
pose proof(proj1 Init)as(_&old&base&lo&inner&_& (_& (_&_&_&_&_&Rc0&_) &_)).
pose proof(proj1 M)as C.
cbn[Yfv Yh guestFn_get_storage body]in Run.
destruct(Ywr Yfv c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YDP)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YEU c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjp c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbC _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- pose proof(YhH c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHm c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YhH z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(YgnP c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(YhQ c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
split;[exact(YgnR x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
Rx(YhQ z1 x1 bs addr eq_refl Kz)Mx(YaS _ _ _)Mark)|].
pose proof(YgV7 c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)
G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
pose proof(Y2t c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
destruct(Yi2N x1 mid bs tx msg fence first
(YS bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Mx Rx
(or_introl(active_key_region bs pl rows n bo arr tx log builder)) (proj1 Lx)Order(YaS _ _ _)Mark)
as(_&Hold&Preserve).
split;[exact(Preserve ws cache kb pl rows n bo arr log builder
(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz))|].
assert(Buf:YdH c x1(w2n(YE bs))52)by exact U1.
split.
+refine(Yhb c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros a LowA HighA.
transitivity(memory x1 a).
*apply(Hold(n2w 88)(w2n bs+80-88));[left;left;do 5 right;auto|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
*apply Buf;left;destruct Order;lia.
+split.
*refine(Yi2P x1 mid bs pl rows n bo arr tx log builder msg fence first kb target
Mx After Order(proj1 Lx)_(YaS _ _ _)Mark).
exact(Yi1I bs pl rows n bo arr tx log builder msg fence first kb target c x1
Low Room Order Gap After G1 D1 B1(or_intror(or_intror Buf)) (proj1 Init)(proj2 Init)).
*destruct SepRows as(Log&prior&address&floor&items&OK&Rows&Sep).
split;[exact Log|exists prior,address,floor,items;split;[exact OK|split;[|exact Sep]]].
exact(Yi2O x1 mid bs pl rows n bo arr tx log builder msg fence first prior kb address floor items
Mx After Order(proj1 Lx)
(YEa c x1 bs pl rows n bo arr tx prior log kb address builder msg fence first floor items
(proj1 Order)Gap After G1 D1 B1 Buf Rows) (YaS _ _ _)Mark).
Qed.
End QcKo.

Module QcKp.
Import QcKS.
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
Import Qjg Qhh QhF QbgZ Qb6 QDI QbEi Qtz QU QaJ Qaj QaC QQ Qa8 Qab Qai QJ Qcd QeI Qac Qfy QcKi QcKk QcKd QcKo Qaa QN Qa2 QG Qaz Qby Qee QcKg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yi2R input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>YAV x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached QG.entry_call start YA sys ->
reached YA sys Yfv c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd c ws bs ->Ytb bs tx msg item ->Yaj bs tx ->
Ygw c bs addr ->Ya c(strlit "addr")addr ->
I c ->Y58 c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->88<=w2n ws ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
Yga c tx ->
evaluate(Yfv,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Low Room Gap Min Sk Links Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,Yl y=Yl x ->I x ->I y).
{ intros x y E((Ix&prior&address&lo&inner&OK&Rows) &Q).
split.
- split;[exact(YdM x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(YcN x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(Yi1H x y bs tx msg fence first origin(Ya1 x y bs tx msg fence first E)Q). }
destruct(Yi2Q c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb origin
Low Room Gap L Init Clear Min Placed(path_mapped _ _ _ _ Ms At)Addr Sk Order Links Cache Key Run)
as(mid&last&Visit&End&Close&A&Readable&Cm&Pm&Im&Sep).
apply(Frame last t Close).
exact(Yi2L input ctxt s0 k lower sys YBh mid last bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys(Qaa.Yn _ _ _ _ _ _ At(Yac _ _ _ _ Visit))
U P Work WS B L Cm Pm Loc Order Readable A Im Sep(or_intror eq_refl)End Cut).
Qed.
End QcKp.

Module QcKq.
Import QcKS QcKZ QcK2.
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
Import Qid QGb Qjg QhF Qw3 QbgZ Qef QbNV QY QT Qkv QNW QaJ QaF QEe QgL Qkb QdX QmF Qkz Qaf Qao QJ Qcd Qac QcKc QcJz Qaa QN Qa2 QG Qee Qfy QcKQ Qhh QbZ2 Qan QaC QQ Qap Qae Qab Qm5 Qai QcKR QbZH Qt4 Qby Qaz QbUU QDI QcKd QcKe QeI QrP QaV QwN QcJb QIF Qtz.
Open Scope N_scope.
Import QU QcKp QbEi Qtz Qh3 QcKk QcKi QcKg QcKS Qiz Qjl QbYV QbMY Qb9 Qas QbTl QbTs QdH Qa8 QbZ2 QbTk.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma Yi2S {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb dispatchOrigin target(Gd:row_guard):
YAV s bs pl rows n bo arr tx log builder msg fence first kb(dispatchOrigin,target,Gd) ->
Ygw s bs target.
Proof.
intros((Reads&prior&address&lo&inner&_& (_& (_&_&_&_&_&Tables&_) &_)) &_&Key).
destruct Key as[Sep|Created].
+assert(Q:Yd5 s bs tx target).
{ destruct Sep as[Before|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Reads Before)|now left]. }
pose proof Tables as(hp&_&_&_&H&Al&_).
destruct(YfxP s bs target hp H Al(proj2(YfZ s bs tx target Reads Q)))
as(tab&Slot&h&r&Ph&Addr&Row&K).
destruct(proj2 Reads)as(h0&r0&P0&Slot0&Row0&Size).
assert(r=r0)by(apply(Ya7 s h h0 r r0(proj1 Row)(proj1 Row0));
pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
+destruct(proj2(Yk3 s bs tx msg fence first target Created Reads))
as(h&r&H&Slot&Row&Size&Q).
exists h,r;exact(conj H(conj Slot(conj Row(conj Size(or_intror Q))))).
Qed.

Theorem Yi2T input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt(Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys opcode h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->
Ya9 start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ytb bs tx msg cache ->
mapped h ->Yga h tx ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yaj bs tx ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygw h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd h ws bs ->w2n kb+128<=w2n ws ->
(forall u p ol ort v z,lreach opcode h YoM u ->
QJ.entry_call u(strlit "get_storage_original")read_args p ol ort ->
evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v),z) ->
Y58(set_locals ol(dec_clock u))bs pl rows n bo arr tx log builder msg fence first kb cache Gd) ->
lreach opcode h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
body=Yfv/\
Ya(set_locals ls(dec_clock x))(strlit "addr")target/\
Yga(set_locals ls(dec_clock x))tx/\
(forall watch,(forall u ol,lreach opcode h YoM u ->
Yhzp(set_locals ol(dec_clock u))msg watch) ->
Yhzp(set_locals ls(dec_clock x))msg watch) /\
Yi2I(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Clear Lex Call En.
destruct(YMM h x site args Lex Call)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVj h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgJs x target args body ls rt(Yc2 _ _ _ _(proj1 M)Lex)Tx Call En)as(-> &Ax).
split;[reflexivity|split;[exact Ax|]].
assert(E:Yl(set_locals ls(dec_clock x))=Yl z)by(rewrite Resume;reflexivity).
destruct(Yhy3 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 KB Order All Cache u YoM read_args Visit Called)as(_&_&_&_&Earlier).
destruct(Yi1x h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target YoM read_args op ol ort
M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> &Pc&C&K&Addr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Hit.
destruct(proj2(Yi2K input ctxt s0 k lower sys(Yh guestFn_get_storage_original)
(set_locals ol(dec_clock u))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache value
D Sys(Qaa.Yn _ _ _ _ _ _ At Hit)U P Work WS B L C Pc Loc Order K Addr
(Clear u _ ol ort value z Visit Enter Read) (or_introl eq_refl)Read Cut))as(OriginalRecords&Cached).
split.
- exact(proj2(Ygy z(set_locals ls(dec_clock x))tx msg E)
(proj2 OriginalRecords(proj2(Ygy u(set_locals ol(dec_clock u))tx msg eq_refl)(proj2 Earlier HeadLinks)))).
- destruct(Cached K88 ltac:(lia))as(Move&After).
split;[|exact(Yi2J z(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb ws Gd B L E After)].
intros watch Before;exact(Yi1o z _ msg E watch(Move watch(Before u ol Visit))).
Qed.
End QcKq.

Module QcKr.
Import QcKS.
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
Import Qid QGb Qjg QhF Qw3 QbgZ Qef QbNV QY QT Qkv QNW QaJ QaF QEe QgL Qkb QdX QmF Qkz Qaf Qao QJ Qcd Qac QcKc QcJz Qaa QN Qa2 QG Qee Qfy QcKQ Qhh QbZ2 Qan QaC QQ Qap Qae Qab Qm5 Qai QcKR QbZH Qt4 Qby Qaz QbUU QDI QcKd QcKe QeI QrP QaV QwN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Definition Yi2U {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=
exists prior old address lo items,Gd address items/\Ybw s bs pl rows n bo arr tx prior log old address builder msg fence first lo items.

Definition Yi2V {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=
forall h,reached YA s opcode h ->Yl h=Yl s ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
let I:=fun x:state 64 F=>YAV x bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)in
forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->YN site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z.

Theorem Yi2W input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
YF s ev ->YlU bs pl rows n bo arr tx log builder msg fence first s ->
YoK s ->YcB bs tx msg fence first s ev ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
lower<=clock(snd(evaluate(YA,s))) ->
Yi27 s bs pl rows n bo arr tx log builder msg fence first ->
Yi2U s bs pl rows n bo arr tx log builder msg fence first Gd ->
Yi2V s lower ev bs pl rows n bo arr tx log builder msg fence first Gd ->
Yi29 start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target M Journal Time Head(prior&old&address&lo&items&OK&Rows)Calls.
split;[exact Head|].
intros h At E site args x body ls rt v z Lex Here _ _ _ _ kb cm target Kb Ptr Cell.
destruct(Yi28 input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site At E Ev Warm Core Target Head)as(_&key&ptr&addr&Fr&Name&Key&Fit&_&P&C&Query).
rewrite Kb in Key;injection Key as<-;rewrite Ptr in P;injection P as<-;rewrite Cell in C;injection C as<-.
pose proof Rows as(_& (_&_&_&_&_& (hp&o&f&w&_&_&Max&BT&TF&FM&MF&FH&Bs&Ts&_) &_) &_).
destruct Core as(bs0&tx0&B&T&_&Reads).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
destruct(Yi23 input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg&J&_&Gap&Before&After).
rewrite Journal in J;injection J as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yjt input ctxt s0 k s D Site)as(block&buf&Low&_&BL&Buf&Room).
rewrite Bs in BL;injection BL as<-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord buf))in Buf.
rewrite(f_equal(@globals _ _)E:globals h=globals s)in Kb;rewrite Kb in Buf;injection Buf as<-.
assert(Init:YAV h bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)).
{ refine(conj(conj(YdM s h bs tx E Reads)_) (conj(fun X R=>R)Query)).
exists prior,address,lo,items;split;[exact OK|].
exact(YcN s h bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E
(YCV s bs pl rows n bo arr tx prior log old kb address builder msg fence first lo items ltac:(lia)Rows)). }
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u L.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Hit.
destruct(Ylp input ctxt s0 k s q u D Site Hit)as(b&Hb&Sk).
rewrite(YCv s u _(proj1 M)Hit),Bs in Hb;injection Hb as<-;exact Sk. }
assert(Key:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
pose proof(YaO _ _ _ _ At)as Cut.
destruct(evaluate(opcode,h))as[r t]eqn:Run.
change(2701131776<=w2n kb)in Low.
destruct(Yi26 h t ev bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)lower r site x args
(path_mapped _ _ _ _ M At)Name Fr Key ltac:(lia)Room Fit Order Gap After All
(Calls h At E kb cm target Key Ptr Cell)Init Run(N.le_trans _ _ _ Time Cut)Lex Here)as(Ready&Pass&Mode).
split;[|exact(conj Ready Pass)].
intro New;destruct Mode as[Bad|Good];[|exact Good].
exfalso;exact(YgVi h bs tx msg fence first target New Bad).
Qed.
End QcKr.

Module QcKs.
Import QcKS.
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
Import QaA Qhh Qb6 QbTp QbN3 QbN1 QY QT QU QaC QQ QcKd QiD QN Qas Qad Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem Yi2X {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin r hp key value ret:
mapped s ->w2n log+YJ<=w2n tx ->
YAV s bs pl rows n bo arr tx log builder msg fence first kb origin ->
Yj s msg 160=Word(Yx r) ->YaP s hp r ->Yo s hp ->
YfyI r hp key ->
Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YAV t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After((Ix&prior&address&lo&items&OK&Rows) &Mode)Slot Tr H Q T K V Run.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split.
+exact(YgJy s t bs pl rows n bo arr tx log builder msg fence first _ _ _ ret
Tables Ix(or_intror Slot)M T K V Run).
+exists prior,address,lo,items;split;[exact OK|].
exact(YfyN s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items r hp key value ret
M After Rows(or_intror Slot)Tr H Q T K V Run).
- refine(Yi1H s t bs tx msg fence first origin _ Mode).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid s bs tx msg fence first base X Tables RX)as Joined.
apply(Yd0 t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(YfyJ s t bs tx msg fence first r hp key value ret Ow BsR TxR MsgR M Joined
(or_intror Slot)Tr H Q T K V Run)).
Qed.
End QcKs.

Module QcKt.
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
Import Qjl QbYV Qhh QbTe Qb6 Qbbf QDI Qiz QT Qan QrP Qm5 QaC QgL Qai Qao QJ QeI QcKQ Qaa Qa2 QG Qar QbU5 QbgP QbMy QOu QbMu Qa8 Qbc QcKR Qaz Qae QbUY QbTk QbU8 QbTn QbTo Qce Qap QAA QQ QcKS QN Qby Qac Qab QU QaA QbN1 QbN3 QbTp QY QaI QaR Qas Qb9 Qad QaQ QgD QiD Qcp QcKd Qjg Qbgc QhE Qb8 QcKs QGb Qun QdH QcJb Qvz Qh3 QbT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yi2Y {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb target:
mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeT c fl ev a b ->Ybg c ev msg ->Yaj bs tx ->
YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
YAV c bs pl rows n bo arr tx log builder msg fence first kb target ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
YAV t bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Fit Gap After(Rows&Mode)Run.
destruct(proj1(YgnV c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb
M Fr Ev Sk Car Links Order Prefix Run))
as(e&u&hp&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&E).
pose proof(Yi1I bs pl rows n bo arr tx log builder msg fence first kb target c e
Low Fit Order Gap After G D B(or_intror(or_intror W))Rows Mode)as Pre.
destruct(Yi2X e u bs pl rows n bo arr tx log builder msg fence first kb target b hp
(YE bs) (n2w 1)rv Me After Pre Slot Tr H(or_intror Q)T K V Body)as(Ru&Qu).
refine(Yi1I bs pl rows n bo arr tx log builder msg fence first kb target u t
Low Fit Order Gap After(f_equal(@globals _ _)E) (f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)_ Ru Qu).
left;intros ptr _;rewrite(f_equal(@memory _ _)E:memory t=memory u);reflexivity.
Qed.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem Yi2Z {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
target site args body ls rt v:
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yaj bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->
YAV x bs pl rows n bo arr tx log builder msg fence first kb target ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YAV z bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Gap After Lex Here(Rows&Mode)En Run.
destruct(proj1(Yhy2 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwC)as ->.
set(e:=set_locals ls(dec_clock x))in*.
refine(Yi2Y e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb target
Mx Fr Name(All site x Lex) (Yit x e fl ev c d eq_refl Car)L Order
(YcK x e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)
Low Fit Gap After _ Run).
exact(Yi1I bs pl rows n bo arr tx log builder msg fence first kb target x e
Low Fit Order Gap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl))Rows Mode).
Qed.
End QcKt.

Module QcKu.
Import QeN Qkm Qas QcJl.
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
Import Qid QGb Qjg QhF Qw3 QbgZ Qef QbNV QY QT Qkv QNW QaJ QaF QEe QgL Qkb QdX QmF Qkz Qaf Qao QJ Qcd Qac QcKc QcJz Qaa QN Qa2 QG Qee Qfy QcKQ Qhh QbZ2 Qan QaC QQ Qap Qae Qab Qm5 Qai QcKR QbZH Qt4 Qby Qaz QbUU QDI QcKd QcKe QeI QrP QaV QwN QcKg QIF Qct QaW QcKh QfJ QcM.
Open Scope N_scope.
Import QU QcKp QbEi Qtz Qh3 QcKq QbTk QbTl.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Import QcKr QcKt QcKk QcKi QcKS Qiz.
 
Definition write_guard {F}(s:state 64 F)bs tx msg fence first frames:row_guard:=
fun _ items=>Ycp s bs tx msg fence first frames ->
forall p r,List.In(p,r)frames ->forall base len,Yev s p base len ->
forall q,List.In q items ->Yav(Y8F base len)q.

Definition Yi2a {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=
Yi27 s bs pl rows n bo arr tx log builder msg fence first/\
exists ws item old,YaC s ws item/\
Y58 s bs pl rows n bo arr tx log builder msg fence first old item Gd.

Import QcK2.
Definition Yi2b {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=
forall h,reached YA s opcode h ->Yl h=Yl s ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
let I:=fun x:state 64 F=>YAV x bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)in
forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->(I x ->I z) /\
(f=strlit "get_storage" ->forall watch,(forall u ol,lreach opcode h YoM u ->
Yhzp(set_locals ol(dec_clock u))msg watch) ->
Yhzp(set_locals ls(dec_clock x))msg watch).

Theorem Yi2c input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
YF s ev ->YlU bs pl rows n bo arr tx log builder msg fence first s ->
YoK s ->Yaw s ->YcB bs tx msg fence first s ev ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,s))) ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yi2a s bs pl rows n bo arr tx log builder msg fence first Gd ->
Yi2b s lower ev bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev(child&rec&a&b&Fr&Lo&Gap&Stack&L)Core LinksAt Target U P Cut M Journal(Head&cw&item&old&Live&Log&floor&address&lo&items&OK&Rows&Apart)
h At E kb cm target Kb Ptr Cell I site fn args x body ls rt v z Cases Lex Call En Run Time.
pose proof(proj1 Stack)as Ch;unfold YF in Ev,Ch;rewrite Ev in Ch;injection Ch as<-.
pose proof(proj1 L)as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(Yi23 input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg&J&_&KeyGap&Before&After).
rewrite Journal in J;injection J as<-.
destruct(Yjt input ctxt s0 k s D Site)as(block&key&Low&_&BL&Key&Fit).
rewrite Bs in BL;injection BL as<-.
assert(Ks:FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite<-(f_equal(@globals _ _)E:globals h=globals s);exact Kb. }
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Key.
rewrite Ks in Key;injection Key as<-.
change(2701131776<=w2n kb)in Low.
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Ks)
as(Order&ws&cache&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(Yil s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St&Lh).
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u Visit.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yac _ _ _ _ Visit))as Hit.
destruct(Ylp input ctxt s0 k s q u D Site Hit)as(b0&Hb&Sk).
rewrite(YCv s u _(proj1 M)Hit),Bs in Hb;injection Hb as<-;exact Sk. }
destruct Cases as[Warm|Other].
- subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
refine(Yi2Z h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(h,target,Gd)site args body ls rt v
(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order _
(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)
KeyGap After Lex Call Pre En Run).
exact All.
- destruct(live_cache_unique s ws cache cw item(proj1 Cache)Live)as(-> & ->).
assert(Initial:Y58 h bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ split;[exact Log|exists floor,address,lo,items;split;[exact OK|split;[|exact Apart]]].
exact(YcN s h bs pl rows n bo arr tx floor log kb address builder msg fence first lo items Before After E
(YCV s bs pl rows n bo arr tx floor log old kb address builder msg fence first lo items ltac:(lia)Rows)). }
pose proof(Yi2G h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd
(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All
(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)Before KeyGap After Initial)as Reads.
destruct Core as(bs0&tx0&B&T&Code&Read).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
assert(Ix:YdR s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Read)).
destruct(YGV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm0&target0&Ptr0&Cell0&Safe&Readable).
assert(Mem:memory h=memory s)by exact(f_equal(@memory _ _)E).
unfold Yj in Ptr0,Cell0;rewrite<-Mem in Ptr0,Cell0.
unfold Yj in Ptr,Cell;rewrite Ptr in Ptr0;injection Ptr0 as<-;rewrite Cell in Cell0;injection Cell0 as<-.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as ChCache.
destruct Other as[Original|Current].
2:{ subst fn.
destruct(LinksAt bs tx Bs Ts)as(_&Linked&_).
assert(HeadLinks:Yga h tx).
{ apply(proj2(Ygy s h tx msg E)).
unfold Yga;split;apply Linked;cbn[tx_rows List.In];tauto. }
assert(Sep:forall u p ol ort v0 z0,lreach opcode h YoM u ->
QJ.entry_call u(strlit "get_storage_original")read_args p ol ort ->
evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v0),z0) ->
Y58(set_locals ol(dec_clock u))bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ intros u p ol ort v0 z0 Visit Ent R0.
assert(Here:YN YoM(strlit "get_storage_original")read_args)by(split;reflexivity).
exact(Reads u YoM read_args ol Visit Here). }
destruct(Yi2T input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt Gd D Site At U P Cut Work WS Before After Loc
(path_mapped _ _ _ _ M At)HeadLinks Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Safe Ptr Cell
(YhQ s h bs target E Readable)ChCache(Yom s h ws bs E Placed)PW Sep Lex Call En)
as(-> &Addr&Links&Transfer&Place&fresh&Prefix&Gaps&Clear).
split;[|intros _;exact Transfer]. intro Pre.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Call En)as Enter.
pose proof(Yi1I bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)x(set_locals ls(dec_clock x))
ltac:(lia)Fit Order KeyGap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre))as Init.
exact(Yi2R input ctxt s0 k lower s(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws fresh v
D Site(Qaa.Yn _ _ _ _ _ _ At Enter)U P Work WS Before After Prefix Place Gaps Order
(Yi2S _ bs pl rows n bo arr tx log builder msg fence first kb h target Gd Init)Addr Init
Clear ltac:(lia)Fit KeyGap ltac:(lia) (All site x Lex)Links Run Cut). }
subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
pose proof(Reads x site args ls Lex Call)as Required.
destruct(Yi1x h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt
(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Safe Ptr Cell
(YhQ s h bs target E Readable)ChCache(Yom s h ws bs E Placed)PW Lex Call En)
as(-> &Pc&C&K&Addr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Call En)as Enter.
refine(Yi2M input ctxt s0 k lower s(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache v
D Site(Qaa.Yn _ _ _ _ _ _ At Enter)U P Work WS Before After C Pc Loc Order K Addr _
Required Run Cut).
exact(Yi1I bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)x(set_locals ls(dec_clock x))
ltac:(lia)Fit Order KeyGap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre)).
Qed.

Theorem Yi2d input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
YF s ev ->YlU bs pl rows n bo arr tx log builder msg fence first s ->
YoK s ->Yaw s ->YcB bs tx msg fence first s ev ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
lower<=clock(snd(evaluate(YA,s))) ->
Yi2a s bs pl rows n bo arr tx log builder msg fence first Gd ->
Yi29 start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core LinksAt Target U P M Journal Cut Source.
pose proof Source as(Head&ws&item&old&_&_&prior&address&lo&items&OK&Rows&_).
refine(Yi2W input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd
D Site Ev Warm Core Target M Journal Cut Head ltac:(exists prior,old,address,lo,items;exact(conj OK Rows))
_).
intros h At E kb cm target K Ptr Cell I site fn args x body ls rt v z Cases Lex Call Pre En Run Time.
exact(proj1(Yi2c input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site Ev Warm Core LinksAt Target U P Cut M Journal Source h At E kb cm target K Ptr Cell site fn args x body ls rt v z Cases Lex Call En Run Time)Pre).
Qed.
End QcKu.

Module QcKv.
Import QcKS.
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
Import QcM QhF Qb8f Qar QY QbEa Qb8n QrP Qac Qb9 Qfy QcKT QcKP Q5n QcKu QeN Qkm Qfi QaI Qaq Qas QcL.
Open Scope N_scope.
Import ListNotations.

 
Lemma Yi2e {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo inner b len:
Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(forall r,List.In r inner ->forall c k,YZ r c k ->YU b len c k) ->
YFk x tx log b len.
Proof.
intros(prior& (count&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist&
(hp&old&fresh&warm&Lay) &_&Ext&Cv) &_)Safe cnt i h r E Lt T H R No c k Seg.
rewrite N in E;injection E as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q&I&A).
destruct(Ext hp old fresh warm Lay)as(Group&_).
destruct(proj1 Group q(in_or_app _ _ _(or_introl I)))as(Rq&_).
assert(q=r)by exact(Ya7 x hp h q r Rq R A).
subst q;exact(Safe r I c k Seg).
Qed.

Lemma Yi2f {F}(x:state 64 F)frames bs pl rows n bo arr tx log buf address msg fence first lo inner:
Ybw x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner ->
(forall r,List.In r inner ->Yav
(fun b len=>exists p q,List.In(p,q)frames/\Yev x p b len)r) ->
YQN x frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Rows Safe;split.
- destruct Rows as(prior& (count&H) &_).
exists address,count,prior,inner;exact H.
- intros p q I b len Seg.
refine(Yi2e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _).
intros r InR c k S;apply(Safe r InR b len c k);[exists p,q;auto|exact S].
Qed.

 
Theorem Yi2g {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item floor kb address lo inner(Gd:row_guard):
YbU s bs ws item ->sourceBase<=w2n ws ->Ycd s ws bs ->
w2n bs<=w2n log ->
Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner ->
Gd address inner ->Yi2a s bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros W Low Place Gap Rows OK.
pose proof Rows as(_& (_&_&_&_&_&Rt&_&Ext&_) &_).
pose proof(Yi1J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)as Head.
split;[exact Head|].
destruct Rt as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Cap&BT&TF&FM&MF&FH&_).
exists ws,item,kb;split.
- exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(Yis s s bs hp ws item W ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- pose proof(YkU s bs ws item Low W)as Fit.
split.
+intros b len Seg;right;exact(N.le_trans _ _ _(proj2(proj2(Fit b len(or_intror Seg))))Gap).
+exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S;left.
destruct(Ext hp old fresh warm Lay)as(Group&_).
pose proof(Yf4N s bs pl rows n bo arr tx log builder fence first hp _ r c k
Group(in_or_app _ _ _(or_introl I))S)as Floor.
specialize(Fit b len(or_intror Seg));lia.
Qed.

Lemma Yi2h {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames ws item:
YbU s bs ws item ->sourceBase<=w2n ws ->Ycd s ws bs ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Ycp s bs tx msg fence first frames ->
YkB s bs pl rows n bo arr tx log builder msg fence first/\Yi15 s frames.
Proof.
intros W Low Place Rt(owns&_&Above).
split;[exact(Yi1J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)|].
pose proof(YkU s bs ws item Low W)as Fit.
destruct Rt as(hp0&os&fs&ws0&_&_&_&BT&TF&FM&_).
destruct W as(K& (_&Sl) &_&_&B&V&Str&T).
intros hp w q C.
destruct(cache_transfer(Yl s)s hp w q eq_refl eq_refl eq_refl C)as(K' & (_&Sl') &_&_&B' &V' &Str' &T').
change(FLOOKUP(globals s)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as<-.
assert(E:q=item).
{ refine(Ya7 s hp bs q item
(conj B'(conj V'(conj Str'(YJg _ _ _ _ _ _ T'))))
(conj B(conj V(conj Str(YJg _ _ _ _ _ _ T))))_).
change(Yj s ws 32=panSem.Word(Yx q))in Sl';congruence. }
subst q;intros b len c k(p&r&I&Rel)Seg;right.
pose proof(proj2(Above p r I b len Rel));specialize(Fit c k(or_intror Seg));lia.
Qed.
End QcKv.

Module QcKw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcKJ QcJl QcL Qb0K QbNV QaH Qaq Qas.
Open Scope N_scope.

Lemma Yi2i {F}(s:state 64 F)msg hp ws item:
YbU s hp ws item ->w2n ws<=w2n msg ->
Yav(YhyU msg)item ->Yi0u s msg.
Proof.
intros(W& (_&Slot) &_&_&R)Low Apart top w i(W1& (_&Slot1) &_&_&R1).
rewrite W in W1;injection W1 as<-.
rewrite Slot in Slot1;injection Slot1 as Addr.
rewrite<-(Yedu s top i R1),<-Addr,(Yedu s hp item R).
exact(conj Low Apart).
Qed.
End QcKw.

Module QcKx.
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
Import QGb Qkv Qvr QaJ QdH Qac QJ QcKJ QcKw Qfy QG.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Theorem Yi2j input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YkB s bs pl rows n bo arr tx log builder msg fence first ->
Y1g start s ev rec/\Yi0u(Yl s)msg.
Proof.
intros D start Site Links Owner.
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&_&_&_&Kb&_).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Kb)
as(_&ws&item&WS&Work&_&Loc&_&Prefix&Apart).
pose proof(YcK s(Yl s)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)as Frame.
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b;split;[exact Links|].
intros key Eq;change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Eq.
unfold QT7.Yee in Kb;rewrite Kb in Eq;injection Eq as<-.
exists ws,item;exact(conj Work(conj Apart Frame)).
- destruct Frame as((hp&_&_&_&_&Cache) &_).
pose proof(proj1 Links)as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply(Yi2i(Yl s)msg hp ws item Cache ltac:(lia)).
intros c len d size(-> & ->)Seg;exact(proj2(proj2(Loc d size Seg))).
Qed.
End QcKx.

Module QcKy.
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

Import QwH QbNn QbNo Qxf QMa QWY QY QT QU Qj8 Qfb Qet Qff QaJ QZ Qap QaF QbM QaU Qbq Q50 QbDA QbCw QQ QbP Qbm QbRy QJ Qbw Qac Qag QaS Qiu Qaa QN QG Qgn Qd8 Qav.
Import QcA Qbz Qsu Qkb QDx QbS2 Qb3 BBCopy.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate dispatcher.

Theorem Yi2k {F}(start a out:state 64 F)ev rec l op:
mapped start ->reached QG.entry_call start YA a ->
160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->
Yay a ev rec ->YLX(Yl a)ev rec l ->Yad a ev ->Y8 a ->Yd8 a ->evaluate(YA,a)=(None,out) ->
qbb a ev rec out.
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(YuG a ev Bf Ba(Ready ev(proj1(proj1 St))))as(H32&G64&Gas&Align&_).
assert(Al:Ydy a ev)by(eexists;exact(conj H32 Align)).
set(gas:=Yaa(memory a)ev 64)in*.
set(height:=Yaa(memory a)ev 16).
assert(H16:Yj a ev 16=Word height)by apply Ybp.
set(P:=qbb a ev rec).
assert(Pcl:forall x y,Yl y=Yl x ->P x ->P y)by(intros;apply(YgV a x y ev rec);assumption).
set(en_d:=Ya0 a(n2w op)).
pose proof(YiO _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfRr en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yl en=Yl a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yy en=Yy a)by(unfold Yy;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(Yn _ _ _ _ _ _ Dispatch R)as Root.
pose proof(Yer a en ev rec MG St)as Sen.
assert(W:YLX en ev rec l)by(change(YLX(Yl en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yad en ev)by exact(Yen a en ev MG Bf).
assert(Baen:Y8 en)by(unfold Y8,YaL in*;rewrite G;exact Ba).
assert(H16e:Yj en ev 16=Word height)by(unfold Yj in*;rewrite Mem;exact H16).
assert(G64e:Yj en ev 64=Word gas)by(unfold Yj in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y3d en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(YmL a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
pose proof(YgEV start en ev rec l _ gas height Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaW o)by(destruct o;[exact Fl|contradiction Fl]).
destruct(PP en o zz(reached_root _ _)L0 Body Lf)as((Sz&_) &Bz&_&Oz&_).
refine(conj(conj Sz _)Bz);intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem). }
split;[exact(Y5a a out ev rec _ Fetch M Fe Gap(fun z r E G=>proj1(Transfer z r E G))Call)|].
refine(proj2(YdeJ a out ev rec _ Fetch M Fe Gap(conj(proj1 St)Bf)_ Call)).
intros z r E Fz;destruct(Transfer z r E Fz)as((Sz&_) &Bz);exact(conj(proj1 Sz)Bz).
Qed.
End QcKy.

Module QcKz.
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

Import QwH QbNn QbNo Qxf QMa QWY QY QT QU Qj8 Qfb Qet Qff QaJ QZ Qap QaF QbM QaU Qbq Q50 QbDA QbCw QQ QbP Qbm QbRy QJ Qbw Qac Qag QaS Qiu Qaa QN QG Qgn Qd8 Qav QbS0 QbS1 QbS2 Qad Qae QbS3 QbAY Qcg QeZ Qd3 Qgy QaE Qat Qb3.
Import QaR QbRz QcA Qbz QbS5 BBCopy QcKy.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem Yi2l {F}(start a out:state 64 F)ev rec l op(hp:word 64) (Q:word 64->Prop):
YF0 a ev l hp Q ->
mapped start ->reached QG.entry_call start YA a ->
160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->
Yay a ev rec ->YLX(Yl a)ev rec l ->
Yad a ev ->Y8 a ->Yd8 a ->evaluate(YA,a)=(None,out) ->
YgEd a out ev rec hp Q.
Proof.
intros Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(YuG a ev Bf Ba(Ready ev(proj1(proj1 St))))as(H32&G64&Gas&AlignLen&_).
assert(Al:Ydy a ev)by(eexists;exact(conj H32 AlignLen)).
set(gas:=Yaa(memory a)ev 64)in*.
set(height:=Yaa(memory a)ev 16).
assert(H16:Yj a ev 16=Word height)by apply Ybp.

pose proof Storage as(data&count&cap&H&Hi&_&_&_&_&_&_&Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c A;exact(proj1(Cells c A))).
set(P:=fun z:state 64 F=>YgEd a(Yl z)ev rec hp Q).
assert(Pcl:forall x y,Yl y=Yl x ->P x ->P y)by(unfold P;intros x y E;now rewrite E).
set(en_d:=Ya0 a(n2w op)).
pose proof(YiO _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfRr en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yl en=Yl a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yy en=Yy a)by(unfold Yy;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(Yn _ _ _ _ _ _ Dispatch R)as Root.
pose proof(Yer a en ev rec MG St)as Sen.
assert(W:YLX en ev rec l)by(change(YLX(Yl en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yad en ev)by exact(Yen a en ev MG Bf).
assert(Baen:Y8 en)by(unfold Y8,YaL in*;rewrite G;exact Ba).
assert(H16e:Yj en ev 16=Word height)by(unfold Yj in*;rewrite Mem;exact H16).
assert(G64e:Yj en ev 64=Word gas)by(unfold Yj in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y3d en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(YmL a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:Yo en hp)by(unfold Yo;rewrite G;exact H).
pose proof(YgEY start en ev rec l _ gas height hp Q Hen Hi Below Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaW o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)Q en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YgEO|]. change(YF0(Yl en)ev l hp Q);rewrite SFa;exact Storage. }
destruct(PP en o zz(reached_root _ _)Init Body Lf)as(((Sz&_) &_&Arena&_) &B&T&Keep&Slots&stop&Le&_&_&_&_&Hs&Lim&_).
destruct Arena as(h&fp&sp& (Hh&_) &_&_&_&_&_&Align&_).
unfold Yo in Hs;rewrite Hh in Hs;injection Hs as<-.
rewrite G in B,T;rewrite Mem in Keep;unfold Yj in Slots;rewrite Mem in Slots.
exact(conj(proj1 Sz)(conj B(conj T(conj Keep(conj Slots(ex_intro _ h(conj Hh(conj Align(conj Le Lim))))))))). }
destruct(YaN YI YA a)as(kk&W).
destruct(Yhj a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Transfer z _ Run Logic.I).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Mz:mapped z)by exact(YQ _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(Yhs u out exn(proj1 Mz)Er Handler)as(err&ls&v&rv& -> &Arg&Body&End).
set(entry:=set_locals ls(dec_clock u))in*.
assert(Pre:YgEd a entry ev rec hp Q)by exact(Transfer z _ Run eq_refl).
destruct Pre as((Ev&Cur&Empty&_) &B&T&Keep&Slots&stop&Hs&Align&Bounds).
destruct(YnI entry v ev rec err rv(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Body)as(Keys&Words).
pose proof(YcD a ev rec St)as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(MemO:memory out=memory v)by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals v)by exact(f_equal(@globals 64 F)End).
split;[exact(proj1(proj1(proj1(Yi2k start a out ev rec l op Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call))))|].
rewrite GO,(Keys(strlit "bs")ltac:(cbn;tauto)),(Keys(strlit "ts")ltac:(cbn;tauto)).
split;[exact B|split;[exact T|split]].
+intros c A;rewrite MemO,Words;[exact(Keep c A)|].
specialize(Below c A);split;[intros i I E;subst c;rewrite Off in Below by(cbn in I;intuition lia);lia|intros ->;lia].
+split.
*intros i I;rewrite<-(Slots i I);unfold Yj;rewrite MemO;apply Words;split.
-- intros j' J' E;apply(f_equal w2n)in E;rewrite !Off in E by(cbn in J';intuition lia);cbn in J';intuition lia.
-- intro E;apply(f_equal w2n)in E;rewrite Off,R32 in E by lia;lia.
*exists stop;split;[unfold Yo;rewrite GO,Keys by(cbn;tauto);exact Hs|exact(conj Align Bounds)].
Qed.

 
Definition Yi2m {F}(a:state 64 F)ev(msg:word 64):=
forall l data,Yj a ev 88=panSem.Word l ->Yj a l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+40<=w2n data.

Lemma Yi2n {F}(start a out:state 64 F)ev rec l op bs tx msg fence first owns:
mapped start ->reached QG.entry_call start YA a ->
160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->
Yay a ev rec ->YLX(Yl a)ev rec l ->
Yad a ev ->Y8 a ->Yd8 a ->evaluate(YA,a)=(None,out) ->
Y7 a bs tx msg fence first owns ->
Yj out ev 112=Yj a ev 112/\
(Yi2m a ev msg ->Yj out msg 32=Yj a msg 32).
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call
(hp&old&fresh&warm&H&_&Max&_&_&_&Size&Room&_).
change(w2n Yz)with scratchStart in Max.
assert(Storage:YF0 a ev l hp(fun c=>Yi2m a ev msg/\c=(msg+n2w 32)%w)).
{ change(YLX a ev rec l)in Logs.
destruct Logs as((_&l' &data&n&cap&Slot&Vec&Low&High&Pos&Fit&End&_) &_&Ptr).
rewrite Ptr in Slot;injection Slot as<-.
exists data,n,cap;refine(conj H(conj Max(conj Vec(conj Pos(conj Fit(conj Low(conj High(conj End _)))))))).
intros c(Floor& ->);rewrite Yq by(pose proof(w2n_lt hp);lia).
split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(Floor l data Ptr(proj1 Vec)Heap);lia. }
destruct(Yi2l start a out ev rec l op hp _ Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call)
as(_&_&_&Keep&Slots&_).
exact(conj(Slots 112(or_introl eq_refl))(fun Floor=>Keep _(conj Floor eq_refl))).
Qed.
End QcKz.

Module QcL0.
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
Import QbNn QY QfN QnZ QcKU QcKz Qkm Qac.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Lemma Yi2o {F}(x s:state 64 F)ev msg rec l:
memory s=memory x ->Yi1L x ev msg ->YLX(Yl s)ev rec l ->
Yi2m s ev msg.
Proof.
intros E Floor((_&Log) &_)p d Slot Ptr Low.
pose proof(Yi1M x s ev msg _ E Floor Log p d Slot Ptr Low);lia.
Qed.

Lemma Yi2p {F}(x s:state 64 F)ev msg rec:
memory s=memory x ->Yi1L x ev msg ->Yct s ev rec ->
(forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data) /\
(forall b len,Yev s ev b len ->w2n msg+176<=w2n b).
Proof.
intros E Floor(tab&keys&nodes&ord&cap&size&stride&_&_&_&Owned&_).
split;[exact(Yi1M x s ev msg _ E Floor Owned)|].
intros base len R;apply(Floor base len);left.
unfold Yev,Yj in R;now rewrite E in R.
Qed.
End QcL0.

Module QcL1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qi4 QbQ5 Qng Qau Qd3 Qj8 Qfb Qb3 QaJ Qap QaF QbM QgF QbQ7 Qpz QoC QQ QbQ6 QpA QUf QTL Qnt QE0 QdL QbQ4 Qi7 QJ QN QG QkM Qlx Qnz Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Lemma Yi2q input ctxt s0 k a u v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->
Ymr a v ->eval a Yaq=Some(ValWord(n2w v)) ->
evaluate(YA,a)=(None,u) ->mapped a ->Y8 a ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
Ydw a u ev rec/\Yad u ev.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap.
pose proof(YcD a ev rec L)as Lo.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- exact(Yg7T input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap Lo L Buf Arena
(YRP start a M(Yae guestAst _ s0 D)Site)Body).
- destruct(YuG a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+exact(Yg7N input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg7N input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg7K input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg7Q input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap Lo L Buf Arena Lc Gc Gc2 Alc Rfc Body).
- pose proof(YfNS a u ev rec Fetch Ma Fr Gap L Buf Arena Body)as B.
split;[exact B|].
destruct(YfVK a u Ma Arena Fetch Body
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
- exact(Yg7D input ctxt s0 k a u rev ev rec D Site Fetch Ma Fr Gap L Buf Arena Body).
- destruct(Ye4U a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+exact(YfOY true a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
+exact(YfOY false a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
Qed.

Lemma Yi2r input ctxt s0 k a u v ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->
Ymr a v ->eval a Yaq=Some(ValWord(n2w v)) ->
evaluate(YA,a)=(None,u) ->mapped a ->Y8 a ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
placeP a ev rec l ->
placeP u ev rec l/\
forall x,YlN ev rec x ->YeC ev rec x ->w2n rec<=w2n x ->
x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i YQi ->Ylw(w2n ev+i)8 x) ->
cellP a ev rec x(memory a x) ->memory u x=memory a x.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap Place.
pose proof(YcD a ev rec L)as Lo.
pose proof(YRP start a M(Yae guestAst _ s0 D)Site)as ReadyK.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- split;[exact(YfY9 input ctxt s0 k a u ev rec l D Site Fetch Ma Fr Gap Lo Buf Arena Place ReadyK Body)|].
intros x C H R N32 N40 _ P.
exact(YfY8 input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(YuG a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+split;[exact(YfQ2 input ctxt s0 k a u true ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(YfQ1 input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+split;[exact(YfQ2 input ctxt s0 k a u false ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(YfQ1 input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+split;[exact(YfPk input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(YfPj input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+split;[exact(YfVk input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Lo Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(YfVj input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- split;[exact(YfNr a u ev rec l Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 _ P;exact(YfNq a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- split;[exact(YfPL input ctxt s0 k a u rev ev rec l D Site Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 O P;exact(YfPK input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 O Buf Arena P Body).
- destruct(Ye4U a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+split;[exact(YfOy a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(YfOx a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+split;[exact(YfOo a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(YfOn a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End QcL1.

Module QcL2.
Import Qpu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QN2 QTS QbEu QIi QwH QbaE QbY0 QiF Q5m QPb Qah Qd3 QgA Qfb Qet QaJ QZ QfN QbY Qaj Qa9 Qmz QayU QwN QEe QgF QQ QbP Qbm QsJ QwG QiP QJ Q7N QHC Qkm QaR QN Qaq QG QkM Qaz Qby Qfg Qad QSk QbDb Qae Qnt QTL QbM Qav QcL1 Qi4 Qan Qi7 QdL Qau QoC.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst dispatcher.

 
Theorem Yi2s input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(byte:word 8)bs tx msg fence first owns PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->(((Ykf byte \/w2n byte=64) \/w2n byte=92) \/Ymr a(w2n byte)) ->w2n YG<=w2n bs ->
(Ymr a(w2n byte) ->Yad a ev) ->Y8 a ->
eval a Yaq=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
YaK a ev rec tail ->Y7 a bs tx msg fence first owns ->
evaluate(YA,a)=(None,out) ->Yr5 a msg ->Y90 a PropertyOfSegment ->
(forall x,Yec a ev x ->memory out x=memory a x) /\
xinv ev rec tail l out/\ Yeb a out ev rec/\ Y90 out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
pose proof Live as(_&Ps&_).
pose proof Live as(Sx& (Act&Tl&_) &Pl&L88).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcD a ev rec Sx)as Low.
destruct(Y5m input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
rewrite Bs in B;injection B as<-.
change(w2n Yz)with scratchStart in Hi.

assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Obs:Yeb a out ev rec).
{ destruct Cases as[Cases|LoadOp].
2:{ exact(proj2(proj1(Yi2q input ctxt s0 k a out _ ev rec D Ms Site LoadOp Fetch Call M Arena Sx(Buf LoadOp)Fe Gap))). }
destruct Cases as[Arith|Tload].
- assert(Price:YZJ(n2w(w2n byte))=true).
{ destruct Arith as[Ar|Eq];[exact(proj2(YgWm byte Ar))|rewrite Eq;vm_compute;reflexivity]. }
exact(proj2(YSH input ctxt s0 k a out ev rec _ D Site Price Fetch M Fe Gap Sx Call)).
- change(eval a Yaq=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
exact(proj2(YfUF input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)). }
assert(Effects:placeP out ev rec l/\
FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") /\
(forall x,w2n msg+176<=w2n x ->w2n x+8<=w2n hp ->memory out x=memory a x) /\
(forall x,YlN ev rec x ->YeC ev rec x ->scratchStart<=w2n x ->
w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i YQi ->Ylw(w2n ev+i)8 x) ->cellP a ev rec x(memory a x) ->memory out x=memory a x)).
{ destruct Cases as[Cases|LoadOp].
2:{ destruct(Yi2r input ctxt s0 k a out _ ev rec l D Ms Site LoadOp Fetch Call M Arena Sx(Buf LoadOp)Fe Gap(conj Sx(conj Pl L88)))as(Placed&Protect).
pose proof(YRP start a Ms(Yae guestAst _ s0 D)Site)as Rdy.
destruct(YgFf input ctxt s0 k a out _ ev rec hp D Site LoadOp Rdy M Arena Sx(Buf LoadOp)Fetch Fe Low Gap Hp Hi Call)as(_&Keys&Wint).
split;[exact Placed|split;[exact(Keys(strlit "heap_ptr")(or_introl eq_refl))|split]].
- intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
- intros x Cls Hd _;exact(Protect x Cls Hd). }
destruct Cases as[Cases|Tload].
2:{ change(eval a Yaq=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
destruct(YJZ input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yz)with scratchStart;lia))as(Ok1&Ok2).
assert(Sk:forall q u,reached YA a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylp input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
split;[exact(YfUK input ctxt s0 k a out ev rec l D Site Fetch M Fe Gap(conj Sx(conj Pl L88))Call)|].
destruct(Y6l input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_&Keys&Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
- intros x L H;exact(Wint x ltac:(split;right;lia)ltac:(lia)).
- intros x Cls Hd Sa _ _ _ _ Cell;exact(YfUJ input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hd Sa Cell Call). }
destruct Cases as[Ar|Eq].
- pose proof(proj1(YgWm byte Ar))as Check.
split;[exact(Yfb5 input ctxt s0 k a out ev rec l ws _ D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)|].
destruct(Yfb7 input ctxt s0 k a out ev rec _ ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
+intros x Cls Hd Sa _ _ _ _ Cell;exact(Yfb3 input ctxt s0 k a out ev rec x ws _ D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)Cell Call).
- assert(Check:YfK4(n2w(w2n byte))=true)by(rewrite Eq;exact ancestor_byte_checked).
assert(Lb:w2n bs+80<=scratchStart)by lia.
split;[exact(YfNW start a out ev rec l bs _ Ms Site Check Fetch Fe Gap Bs Lb(conj Sx(conj Pl L88))Call)|].
destruct(YfNY start a out ev rec _ bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
+intros x Cls Hd Sa _ _ _ _ Cell;exact(YfNV start a out ev rec x bs _ Ms Site Check Fetch Fe Gap Cls Hd Bs Lb ltac:(right;lia)Cell Call). }
destruct Effects as((Wo&Plo&L88o) &Heap&Wint&High).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
 
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->
w2n msg+176<=w2n x/\w2n x+8<=w2n hp).
{ intros p r b len I Rs x Cw.
pose proof(FloorAtInput ev rec tail Chain p r I b len(or_introl Rs))as Mb.
assert(Pp:YBF a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeK a ev rec Act)|exact(YeK a p r(Tl p r I))]).
destruct(YGR a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
assert(Keep:forall x,Yec a ev x ->memory out x=memory a x).
{ intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[Hlow|X].
{ destruct(YJo a ev rec hp x(YeK a ev rec Act)Fe Hp A Hlow)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2). }
pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNZ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YQi ->Ylw(w2n ev+i)8 x).
{ intros i I;unfold Ylw;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(High x Cls Hd Sa(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out(conj Sx(conj(Ba x Bm)eq_refl))).
}
split;[exact Keep|].
split.
2:{ split;[exact Obs|].
refine(Yi1X a out ev rec tail root stack PropertyOfSegment Chain N Tl Old(proj1 Wo)Obs
(Yi1U a out ev rec(proj1 Chain) (proj1(proj1 Wo))Fe Act(fun x A _=>Keep x A))_).
intros b0 len0 Alloc.
refine(Y7M a out ev rec Fe Act(fun a A _=>Keep a A)b0 len0 Alloc).
}
split;[exact Wo|split;[|exact(conj Plo L88o)]].
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite Heap;exact(conj H Bd).
- exact Keep.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
Qed.

Theorem Yi2t input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(byte:word 8)bs tx msg fence first owns PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->(((Ykf byte \/w2n byte=64) \/w2n byte=92) \/Ymr a(w2n byte)) ->w2n YG<=w2n bs ->
Yad a ev ->Y8 a ->
eval a Yaq=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
YaK a ev rec tail ->Y7 a bs tx msg fence first owns ->
evaluate(YA,a)=(None,out) ->Yr5 a msg ->Y90 a PropertyOfSegment ->
xinv ev rec tail l out/\ Yeb a out ev rec/\ Y90 out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
exact(proj2(Yi2s input ctxt s0 k a out root stack ev rec tail l byte bs tx msg fence first owns PropertyOfSegment
D Site Cases Front(fun _=>Buf)Arena Fetch M N Live Chain Rt Call FloorAtInput Old)).
Qed.
End QcL2.

Module QcL3.
Import Qpu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QbEu QkP Qi4 Qau Qfb Qb3 Qan QaJ Qap QbM Qaj QoC QQ Qcu QJ QaR QdB QN Qaa QG Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma Yi2u input ctxt s0 k a out ev rec(op:word 8)bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
(YeJ a op \/Ymr a(w2n op)) ->
w2n YG<=w2n bs ->Yad a ev ->Y8 a ->
eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->
Y7 a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
evaluate(YA,a)=(None,out) ->YeP a out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M Fe Gap X Rt Prefix Run.
pose proof Rt as(hp&os&fs&ws&Hp&_&Max&_).
pose proof(YcD a ev rec X)as Low.
assert(Effect:(forall key,List.In key YlS ->FLOOKUP(globals out)key=FLOOKUP(globals a)key) /\
forall p,w2n bs<=w2n p ->w2n p+8<=w2n hp ->memory out p=memory a p).
{ destruct Cases as[Price|Mem].
- destruct(YFu a out ev rec hp op Price Fetch M Fe Low Gap(proj1 X)Hp Max Run)
as(_&Keys&Write).
split;[intros key I;apply Keys;apply in_or_app;now left|intros p _ End;exact(Write p End)].
- assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YgFf input ctxt s0 k a out(w2n op)ev rec hp D Site Mem
(YRP start a Ms(Yae guestAst _ s0 D)Site)
M Arena X Buf Fetch Fe Low Gap Hp Max Run)as(_&Keys&Write).
split;[exact Keys|intros p L End;exact(Write p(N.le_trans _ _ _ Front L)End)]. }
destruct Effect as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
intros extra T;exists extra;split;[|auto].
refine(Yfb9 a out bs tx msg fence first extra owns(w2n bs)T Rt Prefix(N.le_refl _)_ _ _ Dom Be _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros h H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;exact Keep.
Qed.

Import QiF QbY QbP Q7N QlZ QcL2 QHC Qet.

Lemma Yi2v input ctxt s0 k a out root stack ev rec tail l(op:word 8)bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
((Ykf op \/w2n op=64 \/w2n op=92) \/YeJ a op \/Ymr a(w2n op)) ->
w2n YG<=w2n bs ->Yad a ev ->Y8 a ->
eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YaK a ev rec tail ->
Y7 a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
evaluate(YA,a)=(None,out) ->Yr5 a msg ->
YrT a bs tx msg fence first ->Yt6 a ->
((Ykf op \/w2n op=64 \/w2n op=92) ->YeP a out bs tx msg fence first) ->
YrT out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N X C Rt Prefix Run Old Own Order Read.
refine(Yi1d a out bs tx msg fence first Own _ _).
- destruct Cases as[Ar|Other];[exact(Read Ar)|].
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
exact(Yi2u input ctxt s0 k a out ev rec op bs tx msg fence first owns D Site Other
Front Buf Arena Fetch M Fe Gap(proj1 X)Rt Prefix Run).
- intros Q Prev.
destruct Cases as[Ar|[Price|Mem]].
+refine(proj1(proj2(proj2(Yi2t input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q
D Site _ Front Buf Arena Fetch M N X C Rt Run Old(conj Prev Order)))));tauto.
+pose proof Rt as(hp&os&fs&ws&Hp&_&Max&_).
exact(proj1(proj2(proj2(Yi1b input ctxt s0 k a out root stack ev rec tail op hp l Q
D Site Price Fetch M N X Hp Max C Run(conj Prev Order))))).
+exact(proj1(proj2(proj2(Yi2t input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q
D Site(or_intror Mem)Front Buf Arena Fetch M N X C Rt Run Old(conj Prev Order))))).
Qed.
End QcL3.

Module Q0o.
Import QY Qpu Qjo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeC QkN QiF Qb6 Qau QgA QkA Qh7 Qet QnZ QaJ QZ Qc4 QaX Qbe Qb4 Qak QbY QaF Qaj QcO QbB Qa4 QQ QaL QbP Qcm Qab QjZ Qzg Qai Qcz QaE QbDP Qcu QoF Qer Qew QdK QnH QJ Qac Qag Qiv QcL2 Q7N QcKU QHC Qaa QaR QN QnX QG Qat Qba QAf Qdg QbM Qi4 Qan.
Import QfY BBCopy Qlx.
Import QlZ QcL3 QkP.
Import QnY BBPc Qjo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yi2w(s t:S)Q:
Yl t=Yl s ->YMz s Q ->YMz t Q.
Proof.
intros Frame Old ev rec tail(E&R&Ch)p r I b len Item.
rewrite(f_equal(@globals 64 _)Frame:globals t=globals s)in E,R.
pose proof(Yip t s ev rec _(eq_sym(f_equal(@memory 64 _)Frame))Ch)as Chain.
apply(Old ev rec tail(conj E(conj R Chain))p r I b len).
change(YcI(Yl s)p b len);rewrite<-Frame;exact Item.
Qed.

Lemma Yyo(s t:S)msg:
Yl t=Yl s ->Yr5 s msg ->Yr5 t msg.
Proof. exact(Yi2w s t(Yi1V msg)). Qed.

Lemma YAN(s t:S)bs tx msg fence first:
Yl t=Yl s ->YrT s bs tx msg fence first ->YrT t bs tx msg fence first.
Proof.
intros Same(owns&R&All);exists owns.
exact(conj(Ya1 s t bs tx msg fence first Same owns R)
(Yi2w s t owns Same All)).
Qed.

Definition Yi2x(start:S)bs tx msg fence first(Live:S->Prop):=
forall x a u(op:word 8),Live x ->(Ykf op \/w2n op=64 \/w2n op=92) ->
Yl a=Yl x ->reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,u) ->
YeP a u bs tx msg fence first.

Theorem Yi2y {F}(start s t:state 64 F)ev rec tail l:
Yuw start s ->YaK s ev rec tail ->clock t<=clock s ->
Yeb s t ev rec ->xinv ev rec tail l t ->
Yuw start t.
Proof.
intros(B&X)Cs Time Obs Xt.
pose proof B as(ev0&rec0&tail0&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof Cs as(E&R&C).
destruct(proj1 Live)as(V&Cur&_);unfold YF in V;rewrite E in V;injection V as<-;rewrite R in Cur;injection Cur as<-.
pose proof(Yls s ev rec _ Spill _ C)as Eq;injection Eq as ->.
destruct(X ev rec tail Cs)as(_&Pk).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a)by(intros a A;apply Obs;split;[right;exact A|intro Ea;subst a;rewrite R32 in A;lia]).
destruct(YUV start s t root stack ev rec tail Nest Spill Launch Time Obs)as(Sp&La).
assert(Bt:parked_banks(memory t)tail=true)by(rewrite(YfFu s t root stack ev rec tail Nest High);exact Banks).
destruct(X ev rec tail Cs)as((l0&Xs) &_).
pose proof Xs as(_&(_&Tl&_) &_).
pose proof(YfSu s t root stack ev rec tail Nest Tl Pk High)as Pt.
pose proof Xt as(St&_).
pose proof(proj1 St)as(Et&Crt&_).
assert(Ct':YaK t ev rec tail)by exact(conj Et(conj Crt Sp)).
split.
- exists ev,rec,tail,root,stack;split;[exact St|split;[exact Nest|split;[exact Sp|split;[exact La|exact Bt]]]].
- intros ev' rec' tail'(E' &R' &C').
unfold YF in Et;rewrite Et in E';injection E' as<-;rewrite Crt in R';injection R' as<-.
pose proof(Yls t ev rec _ Sp _ C')as Eq2;injection Eq2 as<-.
exact(conj(ex_intro _ l Xt)Pt).
Qed.

Definition packet_live {F}(Live:state 64 F->Prop) (start:state 64 F)bs tx msg fence first x:=
Live x/\Yuw start x/\Yr5 x msg/\YrT x bs tx msg fence first/\Yt6 x.

Lemma Yi2z {F}(Live:state 64 F->Prop)start bs tx msg fence first head x:
live_history(packet_live Live start bs tx msg fence first)head x ->live_history Live head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- exact(history_next _ _ a b IH Past On Run(proj1 La) (fun On'=>proj1(Lb On'))).
Qed.

Definition Yi30 {F}(head:state 64 F)lower(Live:state 64 F->Prop):=
forall x,QbB.driver_prefix head x ->Yao Yar x=true ->
lower<=clock x ->live_history Live head x ->
forall a(op:word 8),Yl a=Yl x ->
reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
List.In(w2n op)YgCi ->Yd8 a/\forall ev,YF a ev ->YKj(memory a)ev=true.

Lemma Yi31 {F}(a:state 64 F)(op:word 8):
~(((Ykf op \/w2n op=64) \/w2n op=92) \/Ymr a(w2n op)) ->
~YeJ a op ->
(List.In(w2n op)YgCi ->Yd8 a/\forall ev,YF a ev ->YKj(memory a)ev=true) ->
List.In(w2n op)Yfw.
Proof.
intros Ex P Ranges.
assert(N:~Ykf op)by(intro Ar;apply Ex;left;left;now left).
assert(B:w2n op<>64)by(intro H;apply Ex;left;left;now right).
assert(T:w2n op<>92)by(intro H;apply Ex;left;now right).
assert(No:~Ymr a(w2n op))by(intro H;apply Ex;now right).
destruct(YgCu a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C&St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold YgCi in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.

Definition Yi32 {F}(start head:state 64 F)lower bs tx msg fence first(Live Aux:state 64 F->Prop):=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work YI YV(dec_clock x)=Some j ->
Aux x ->YbR start x ->Yuw start x ->Yr5 x msg ->YrT x bs tx msg fence first ->Yt6 x ->
(YbS(dec_clock x)y j ->Yj y msg 32=Yj x msg 32/\Yuw start y/\Yr5 y msg/\YrT y bs tx msg fence first/\Yt6 y) /\
(forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->~(((Ykf op \/w2n op=64) \/w2n op=92) \/Ymr a(w2n op)) ->
evaluate(YA,a)=(None,u) ->Yl y=Yl u ->
reached driver head YA a ->lower<=clock u ->
~YbS(dec_clock x)y j ->y=YjJ(dec_clock x)u pc ->
~YeJ a op ->List.In(w2n op)Yfw ->Yuw start y/\Yr5 y msg/\YrT y bs tx msg fence first/\Yt6 y).
End Q0o.

Module QcL4.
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
Import QjA QbYM QbXX QbXa QbYJ Qbum Qbuo Qbup QbrV QDo Qbuu Qbus QbYx QbXL QbYI QbkM Qbux Qbuy QbXZ Qto QbhQ QbhS Qef QCe QHg QbhV Qiz Qcv QY QT Qa3 Qke Qan QaJ QZ QfN QaF QbM Qaj Qcs QaU QqH QaN QQ Qa8 QbP Qab Qai Qao QJ QaV Qac Qbz Qkm Qaa QN Qaq QdF Qa2 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yi33 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YjH s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->Yl h=Yl s ->
caller_path emit_mark YgTr mid opcode h ->
forall b len,Yev s ev b len ->forall p,YB b len p ->
memory mid p=memory s p) ->
forall h site args x,reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "htab_set")args ->
Ygd x/\YgRV s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(YgTw h x site args(fun u=>Ygd u/\YgRV s u ev tx msg)Mh
_ _ _ At Here).
- intros u v Data Dom Be(Range&Pre).
split;[apply(Yb28 u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(YgRW s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(YJv input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top&_&_&_&Hp&Al&Max&BT' &TF' &FM' &MF' &FH' &_).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgRe s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' &len&Seg&Word)].
+exact(proj2(proj2(Prefix p Watch))).
+exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call(_&Pre).
pose proof(YJv input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h u q argv Trail Name))as Prefix.
pose proof(YFK s u ev l Slot(fun p Watch=>proj2(proj2(Prefix p(or_introl Watch)))))as Header.
pose proof(YgR1 s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
exact(YgRX input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log builder msg fence first q argv body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Ptr Msg Tx Packet Seed Header
(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)
(proj1(Prefix _(or_introl(or_introl eq_refl))))Trail Name En Call Pre).
Qed.

Theorem Yi34 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YjH s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yad h ev ->Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YMe ->lreach opcode h site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(Yh8G input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YJv input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgUz input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi33 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>YZN input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgTz s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
assert(GL:call_global_check(strlit "frame_mem_ptr")(preserves_key(strlit "frame_mem_ptr")22)opcode=true)by(vm_compute;reflexivity).
pose proof(YbG _ _(Ybx(strlit "frame_mem_ptr")22)_ GL h t r(proj1(path_mapped _ _ _ _ M Hit))Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Cells:forall off,List.In off[24;32;40] ->Yj t ev off=Yj h ev off).
{ intros off I.
assert(Small:off<=40)by(cbn in I;intuition lia).
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(Ygpe h t ev r lower(ev+n2w off)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i J E;apply(f_equal w2n)in E;cbn in I,J;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w off)%w ltac:(lia)). }
unfold Yad,Yaa;unfold Yj in Cells.
rewrite Keep,(Cells 24 ltac:(cbn;auto)),(Cells 32 ltac:(cbn;auto)),(Cells 40 ltac:(cbn;auto));auto.
Qed.

Theorem Yi35 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YjH s bs tx msg fence first ev ->
Yad s ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->
rj_inv s ev rec tail l bs tx msg fence first x ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv s ev rec tail l bs tx msg fence first z) ->
forall t,evaluate(YA,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Emit t Call.
pose proof(proj1 B)as N.
refine(YhF2 main start s t root stack ev rec tail l bs tx msg fence first Site Fetch
(path_mapped _ _ _ _ M Site)N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(YaO _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(Yi34 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log h y r Hit Eq Run Flow Low _).
change(Yad(Yl h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(YhF3 h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _
(Yji s h s root stack ev rec tail l bs tx msg fence first N Eq(proj1(proj2 B)))Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(YhFD input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal
h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4:exact(Q ltac:(cbn[Qbus.YhFA map In];auto)At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(YhF0 s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X&C&Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.

Theorem Yi36 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YjH s bs tx msg fence first ev ->
Yad s ev ->
YTf s ev tail ->
forall t,evaluate(YA,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Apart t Call.
pose proof(proj1 B)as N.
refine(Yi35 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(Ygud input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCw h x site args At Here))as Rel.
pose proof(YgpR input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b site args lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
pose proof(proj1(proj1(proj2 B)))as X.
pose proof(YFK s x ev l(proj2(proj2(proj2 X))) (fun p W=>proj2(Prefix p W)))as Header.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Hit)(Yac _ _ _ _ At))as Mx.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR _ _ _ D)).
exact(YhFG input ctxt initial k y z s root stack ev rec tail l bs tx msg fence first v
D Map(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))N
(Yji x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)
(YhFH s y root stack ev rec tail l bs tx msg fence first N(proj1(proj2 X))
(Yji x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)Log Apart
(Yp2 s x y _ _ _ _ _ Rel(YvF x y _ _ _ _ _ eq_refl))Header)Run).
Qed.
End QcL4.

Module QjT.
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
Import QjA QbYM QbXX QbXa QbYJ Qbum Qbuo Qbup QbrV QDo Qbuu Qbus QbYx QbXL QbYI QbkM Qbux Qbuy QbXZ Qto QbhQ QbhS Qef QCe QHg QbhV Qiz Qcv QY QT Qa3 Qke Qan QaJ QZ QfN QaF QbM Qaj Qcs QaU QqH QaN QQ Qa8 QbP Qab Qai Qao QJ QaV Qac Qbz Qkm Qaa QN Qaq QdF Qa2 QG.
Import SourceSemantics.
Import QcL4 QwN QbEK Qkb Qj8 Qaj QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Definition Yvt(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=
exists root stack tail l bs pl rows n bo arr tx log builder msg fence first a b,
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s/\
YcB bs tx msg fence first s ev/\
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
YjH s bs tx msg fence first ev/\YTf s ev tail.

Theorem Yi37 input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
Yvt s ev rec ->Yad s ev ->qbb s ev rec t.
Proof.
intros D start U P Site Fetch Run Time
(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B0&Loc&Init&Journal&Log&Apart)Pb.
pose proof(proj1 Init)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k s D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
destruct(Yi36 input ctxt s0 k YA s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B0 Loc Order Floor Cut Init Journal Log Pb Apart t Run)as(((X&_) &_&Obs) &Bt).
exact(conj(conj X Obs)Bt).
Qed.
End QjT.

Module QcL5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QYd Qax QQ QbRJ Qao QJ Qk5 QN QAh QEw QbRI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.

Import Qab QU QHR ReachKey QXn QjE Qpa QLf QbRH Qsz Qag Qac Qap Qae Qaa Qaf.
End QcL5.

Module QcL6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qag QcL5 QbEz QbcL.
Lemma Yi38(g x:S)val ev:
mapped g ->YdGg g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->
reached YSS g delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros M Priced Dl Project At.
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

destruct(Yc1 g x None _ _ Run)as(b&ls&sh&ret&u&_&_&_&Loc).
exists key;unfold Ya;rewrite Loc;exact Word.
Qed.

Lemma Yi39 op(mid x:S)val ev:
(op=244 \/op=250) ->mapped mid ->YdGg mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(YdGo op))mid delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Placed Dl At.
destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&u&E&R)];[discriminate Bad|].
inversion E;subst.
- refine(Yi38 g x val ev M(YUW mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as<- end;apply YaS.
- match goal with Run:evaluate(YSS,g)=(None,u)|-_=>pose proof(YQ _ _ _ _ Run(M:mapped g))as Mu end.
destruct(Ygc9 _ _ _ _(proj1(proj2(YgcA op Op)))Mu R eq_refl)as(Bad&_).
destruct Op as[->| ->];discriminate Bad.
Qed.
End QcL6.

Module QcL7.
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
Import Qaz QT QN QQ Qap QaI Qav Qae QrR Qr4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QVe Qkb QbNG QFs Qa3 Qkw Qaj5 QkE Qkh QxD.
Local Abbreviation gc:=(Yh guestFn_get_code).

Lemma Yi3A {F}(x z:state 64 F)r:panSem.code x=Yi ->evaluate(gc,x)=(r,z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];
try match goal with|- FLOOKUP _ ?k=_=>exact(YbG k _(Ybx k 16)(gc)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.





Theorem Yi3B {F}(s t o:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first:
let buf:=YE bs in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(gc,s)=(Some(panSem.Return ret),t) ->
YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros buf RM Lo Hi M B Run Fe Gap(Banks&Buffer).
destruct(YeV s ev rec(proj1 Banks))as(sp&_&L&H).
refine(YBZ o s t ev rec Fe Gap(Yi3A s t _(proj1 M)Run)_ Banks Buffer).
intros a A;apply(Yddm s t bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi M B Run).
change(scratchStart<=w2n a);lia.
Qed.

Lemma Yi3C:Yqc gc.
Proof. unfold Yqc,YbL6;intros k I;cbn[YIe map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yi3D:complete_pairs gc=true.
Proof. vm_compute;reflexivity. Qed.
End QcL7.

Module Quo.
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
Import Qaz QT QN QQ Qap QaI Qav Qae QrR Qr4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QVe Qkb QbNG QFs Qa3 Qkw Qaj5 QkE Qkh QxD.

Import SourceSemantics.
Import QcL7 Qsu Qsz QG Qai Qan QeI Qa8 QU QgL Qaj Qab Qaa QJ QjA Qac Qgr Qjl QbT QbXc Qam QbHN QgB QG8.


Import QbXj QXy Qaj0 Qag.
Lemma Yfo {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yl y=Yl x ->
YdR x bs pl rows n bo arr tx log builder msg fence first ->
YdR y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E H;exact(Yim x y _ _ _ _ _ _ _ _ _ _ _ _ H(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
Qed.

Theorem Yi3E input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
YdR ex bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
YdR ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run.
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

pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfo ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm&Cache&Idx).
pose proof(Y9v input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge Rm Cache Idx Order eq_refl
(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(Yfo z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yfo last1 ef _ _ _ _ _ _ _ _ _ _ _ _ Ft1).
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
pose proof(Yfo u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(RM2&C2&I2).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.

destruct(Ydbw en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Rz&Cz).
pose proof(Ydda en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 I2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz.
apply(Yfo last2 last1 _ _ _ _ _ _ _ _ _ _ _ _ Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
apply(Yfo u2 last2 _ _ _ _ _ _ _ _ _ _ _ _(YjD _ _ _ _ Tail2)).
exact(Yfo z2 u2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Rz(conj Cz Iz))).
Qed.
End Quo.

Module Q7t.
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
Import Qaz QT QN QQ Qap QaI Qav Qae QrR Qr4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QVe Qkb QbNG QFs Qa3 Qkw Qaj5 QkE Qkh QxD.

Import SourceSemantics.
Import QcL7 Qsu Qsz QG Qai Qan QeI Qa8 QU QgL Qaj Qab Qaa QJ QjA Qac Qgr Qjl QbT QbXc Qam QbHN QgB QG8.

Import QY QZ.
Theorem Yi3F input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
qbb o ev rec ef/\Yj ef ev 112=Yj ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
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
pose proof(YgV o ex en ev rec eq_refl Ix)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target)by(exact(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).

pose proof(YfzZ input ctxt s0 k en z o ev rec v1 sp lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Fe Gap RMen target Kp Kaddr Spen SpLo SpRec Ien)as Iz.
pose proof(proj1(YgRn input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(YgV o z u1 ev rec eq_refl Iz)as I1.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
pose proof Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:w2n(ev+n2w 112)%w=w2n ev+112)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ptr:Yj z ev 112=Yj ex ev 112).
{ exact(Y2W input ctxt s0 k en z v1(ev+n2w 112)%w sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)RMen target Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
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
pose proof(YgV o u1 en2 ev rec eq_refl I1)as Ien2.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.

pose proof(Yi3B en2 z2 o ev rec v2 bs pl rows n bo arr tx log builder msg fence first RM2(proj1 Order)(proj2 Order)
Me2 Sk Body2 Fe Gap Ien2)as Iz2.

lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
split.
2:{ unfold Yj;rewrite(f_equal memory Ft1:memory ef=memory last1),(f_equal memory Ft2:memory last1=memory last2),
(f_equal memory(YjD _ _ _ _ Tail2):memory last2=memory u2).
exact(eq_trans(Yddm en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2(ev+n2w 112)%w ltac:(change(w2n Yz)with scratchStart;lia))Ptr). }
apply(YgV o last1 ef ev rec Ft1).
apply(YgV o last2 last1 ev rec Ft2).
exact(YgV o u2 last2 ev rec(YjD _ _ _ _ Tail2)(YgV o z2 u2 ev rec eq_refl Iz2)).
Qed.

Theorem Yi3G input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
qbb o ev rec ef.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
exact(proj1(Yi3F input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run)).
Qed.
End Q7t.

Module Q9h.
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
Import Qaz QT QN QQ Qap QaI Qav Qae QrR Qr4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QVe Qkb QbNG QFs Qa3 Qkw Qaj5 QkE Qkh QxD.

Import SourceSemantics.
Import QcL7 Qsu Qsz QG Qai Qan QeI Qa8 QU QgL Qaj Qab Qaa QJ QjA Qac Qgr Qjl QbT QbXc Qam QbHN QgB QG8.


Import Q7t Q6e QpW Qbp Qad QEs Qnk QqE QaU Qag.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma Yi3H:Yqc ec.
Proof. unfold Yqc,YbL6;intros k I;cbn[YIe map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yi3I:complete_pairs ec=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi3J {F}:@YDu F YiM.
Proof.
apply(YAd YoJ(@YhN F)).
vm_compute;reflexivity.
Qed.

Lemma Yi3K {F}(x y o:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->fresh_step x y ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap(hp&stop&HF&G&Hi) (Banks&Buffer&fp0&fp&sp& (Hp&Fp&Sp) &L&H&A&B&C&Al&Af&As0).
pose proof(table_heap_before _ _ _ _ HF)as Hb;unfold Yo in Hb;rewrite Hp in Hb;injection Hb as<-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(YeV x ev rec(proj1 Banks))as(ptr&_&Lo&Hr).
destruct(YBZ o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W&Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(table_heap_after _ _ _ _ HF)|];rewrite(G(strlit "frame_mem_ptr"))by discriminate 1;rewrite(G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(table_heap_span _ _ _ _ HF)as Span;change(w2n Yz)with scratchStart in Span.
unfold YbI;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(table_heap_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.

Import QY QZ.
Theorem Yi3L input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(YiM)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(YiM,ex)=(Some(panSem.Return v),ef) ->
rjbL o ev rec ef/\Yj ef ev 112=Yj ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

set(Q:=fun y:state 64 HostMemory.HostMemory=>rjbL o ev rec y/\Yj y ev 112=Yj ex ev 112).
refine(Y1A ex ef v Q Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _).
- intros x y E _ _(H&Slot);split;[exact(rjbL_data o x y ev rec E H)|].
unfold Yj;rewrite(f_equal(@fst _ _)E:memory y=memory x);exact Slot.
- intros x y Fresh(H&Slot);split;[exact(Yi3K x y o ev rec Fe Gap Fresh H)|].
destruct Fresh as(_&_&_&_&Hi).
rewrite<-Slot;unfold Yj;apply Hi.
pose proof Fe as(Base&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached YiM ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Re.
destruct(Yi3F input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(Ypa o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdM ex en _ _ eq_refl Idx)Order eq_refl(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as((W&Buf) &Slot).
split;[|exact Slot].
exact(conj W(conj Buf(YgBS input ctxt s0 k lower en z ec _ D U P Re Yi3H Yi3I Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End Q9h.

Module QRo.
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
Import Qaz QT QN QQ Qap QaI Qav Qae QrR Qr4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QVe Qkb QbNG QFs Qa3 Qkw Qaj5 QkE Qkh QxD.

Import SourceSemantics.
Import QcL7 Qsu Qsz QG Qai Qan QeI Qa8 QU QgL Qaj Qab Qaa QJ QjA Qac Qgr Qjl QbT QbXc Qam QbHN QgB QG8.


Import Q7t Q6e QpW Qbp Qad QEs Qnk QqE QaU Qag.

Import Q9h Qbw QaJ Qbr Qao.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Definition Yi3M(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,
w2n YG<=w2n bs/\Yaj bs tx/\
Yam en bs pl rows n bo arr tx log builder msg fence first/\
YbW en bs tx/\Ya en(strlit "addr")target/\Yd5 en bs tx target.

Import QY.
Definition Yi3N(o:S)ev rec(x:S):=rjbL o ev rec x/\Yj x ev 112=Yj o ev 112.
Lemma Yi3O input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:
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
Yaf r ->rjbL o ev rec z/\Yj z ev 112=Yj x ev 112.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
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
+destruct(Yi3F input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)as((Bz&Pz) &Slot).
split;[|exact Slot].
exact(conj Bz(conj Pz(YgBS input ctxt s0 k lower en z ec _ D U P Re Yi3H Yi3I Body Logic.I Lz(proj2(proj2 Ien))))).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(YhN(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct(Yi3L input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body)as(Q&Slot).
exact(conj Q Slot).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi3J en z ex C Body).
Qed.

Lemma Yi3P input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
Yi3M(set_locals ls(dec_clock x))) ->
YcE(before_mark mark body)e(rjbL o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
exact(proj1(Yi3O input ctxt s0 k lower a u e o ev rec mark body site f args
D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)).
Qed.
End QRo.

Module QcL8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics.
Import extra.

Lemma Yi3Q input ctxt s0 k s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YiM s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->w2n YG<=w2n bs ->
let P:=fun u=>YdR u bs pl rows n bo arr tx log builder msg fence first in
P s ->Yaj bs tx ->Ya s(strlit "addr")addr ->w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->
evaluate(YiM,s)=(Some(panSem.Return ret),t) ->P t/\Ydea t bs tx ret.
Proof.
intros D start Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ydef s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs&Args&Look&Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in*end.
assert(Reach:reached YiM s(Yh guestFn_ext_code_of)u).
{ change YiM with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdGV).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }

pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Run Call)as T.
exact(Yi3E input ctxt s0 k u z val lower bs pl rows n bo arr tx log builder msg fence first addr D
(Yn _ _ _ _ _ _ Site Reach)U P ltac:(lia)Floor
(Yim s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl)Order eq_refl(or_introl(conj High Fit))Call).
Qed.
End QcL8.

Module QRP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics.
Import extra.


Import QaI QRo QcL8.

Definition YNp(en:S)bs pl rows n bo arr tx log builder msg fence first:=
exists key,w2n YG<=w2n bs/\Yaj bs tx/\
YdR en bs pl rows n bo arr tx log builder msg fence first/\
Ya en(strlit "addr")key/\Yd5 en bs tx key.

Lemma Yi3R en bs pl rows n bo arr tx log builder msg fence first:
YNp en bs pl rows n bo arr tx log builder msg fence first ->Yi3M en.
Proof.
intros(key&Low&Order& (R&_&I) &Rest).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
exact(conj Low(conj Order(conj R(conj I Rest)))).
Qed.

Lemma Yi3S(x:S)bs pl rows n bo arr tx log builder msg fence first name key p ls rt:
mapped x ->w2n YG<=w2n bs ->Yaj bs tx ->
YdR x bs pl rows n bo arr tx log builder msg fence first ->
Ya x name key ->Yd5 x bs tx key ->
QJ.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->
YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Floor Order Ix Word Key(vs&Args&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists key;refine(conj Floor(conj Order(conj _(conj eq_refl _)))).
- lazymatch goal with|-YdR ?en _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yim x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end.
- lazymatch goal with|-Yd5 ?en _ _ _=>exact(YCC x en _ _ _ Key eq_refl eq_refl eq_refl)end.
Qed.




Definition Yi3T(q:prog 64):=match q with panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of")|_=>false end.
Example ext_closed:forallb(YaG Yi3T Y1z)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example gate_no_ext:excludes_site Yi3T Y1z YSS=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yi3U op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=244 \/op=250) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
YfR mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdR mid bs pl rows n bo arr tx log builder msg fence first ->
YdGg mid ev val ->Ydea mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(YdGo op))mid site x ->YN site(strlit "ext_code_of")args ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaT _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YSS,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YQ _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygc9 _ _ _ _(proj1(proj2(YgcA op Op)))Mu R Mark)as(-> & ->).
destruct(Ydem g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(YnL mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yim mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(Ydeb mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YUW mid g _ _ eq_refl Placed)Dl(Project 1)Gate)
as(Iu& (flag&key&fee&Form&Ku) &Loc).
rewrite(Ydep op Op)in Here;destruct Here as(_& <-).
refine(Yi3S u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
End QRP.

Module QcL9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ Qsz QaM.
End QcL9.

Module QcLA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ Qsz QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=YgJ op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(YgJ op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Definition Yi3V op(q:prog 64):=match q with
|panLang.Call _ f _=>bool_decide(f=strlit "calculate_delegation_cost")
|panLang.DecCall _ _ f args _=>bool_decide(f=strlit "calculate_delegation_cost") &&negb(priced_arg op args)
|_=>false end.
Example price_shapes op:(op=244 \/op=250) ->
forallb(YaG(Yi3V op)outside_price)(functions guestAst)=true/\
excludes_site(Yi3V op)outside_price(YdK(Yh(Yh5 op)))=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
End QcLA.

Module Qrk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ Qsz QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=YgJ op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(YgJ op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.

Lemma YQq f:Ydr YhW f=true ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->
f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost".
Proof.
intros M A B;apply Ymc in M;cbn[YhW map List.In]in M.
destruct M as[<-|[<-|[<-|[<-|[]]]]];auto;contradiction.
Qed.

Definition YfY(a:S)bs pl rows n bo arr tx log builder msg fence first:=
w2n YG<=w2n bs/\Yaj bs tx/\Yet a bs pl rows n bo arr tx log builder msg fence first.
End Qrk.

Module QcLB.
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
Import QjA QIF QbYM QbYh QbXM QbXL QbXZ QbhR QbhQ QbhS Qef QHg QY QT Qan QaJ QfN QaF QcL4 QQ Qa8 QbP Qab Qai QJ Qaa QN QdF Qa2 QG Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yi3W input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YjH s bs tx msg fence first ev ->
evaluate(YA,s)=(None,t) ->Yj t msg 32=Yj s msg 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res Run.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(proj1(YgpT input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal _ Run)).
intros h site f args x body ls rt v z Hit Eq Name At Here Hx Rx En Call Bound.
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YF h ev)by(unfold YF;rewrite G;exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YgR1 s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
pose proof(YgpR input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time
Init Journal At Here)as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s x ev l Slot(fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _(or_introl eq_refl))hp Ptr)as(top&_&_&Words).
pose proof(YgR5 s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(Ph:Yo h hp)by(unfold Yo;rewrite G;exact Ptr).
destruct(YgUb input ctxt initial k h x z hp ev tx msg site args body ls rt v D
(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post&Keep).
exact(conj Post(YgB s x z tx msg Rx Keep)).
- destruct(Yi33 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res
(fun h' mid H E Path=>YZN input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(_&Cov&Cells).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgTz s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr Msg Tx Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Post&Keep&_).
exact(conj Post(YgB s x z tx msg Rx Keep)).
Qed.
End QcLB.

Module QcLC.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Qb8 Qbb Qbz QaI QaR Qas QaQ Qad QZD.
Open Scope N_scope.

Lemma Yi3X {F}(s:state 64 F)ev old msg left right:
Ybg s ev old ->Ybg s ev msg ->
List.Forall2(YaR s old)message_access_rows left ->
List.Forall2(YaR s msg)message_access_rows right ->
List.Forall2(YaR s msg)message_access_rows left.
Proof.
intros(A&B)(C&D)X Y.
assert(E:forall spec,List.In spec message_access_rows ->
Yaa(memory s)old(record_offset spec)=Yaa(memory s)msg(record_offset spec)).
{ intros spec[<-|[<-|[]]];[exact(eq_trans(eq_sym A)C)|exact(eq_trans(eq_sym B)D)]. }
revert right Y E;induction X as[|spec item rest items H T IH];intros right Y E;[constructor|].
inversion Y as[|spec' other rest' others K U];subst.
destruct H as(P&Width&Stride).
pose proof(proj1 K)as V.
assert(Same:Yx item=Yx other).
{ rewrite<-(YeJa _ _ _ _ P),<-(YeJa _ _ _ _ V);exact(E spec(or_introl eq_refl)). }
constructor.
- split;[now rewrite Same|exact(conj Width Stride)].
- exact(IH _ U(fun a I=>E a(or_intror I))).
Qed.

Lemma Yi3Y {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first old f low owns:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Ybg s ev old ->Ybg s ev msg ->
Y7 s bs tx old f low owns ->Y7 s bs tx msg fence first owns.
Proof.
intros(hp&_&_&warm&Ptr&_&_&_&Lower&Middle&Upper&End&_&_&_&_&W&_)
Old New(h&os&fs&ws&H&A&Max&Fit&_&_&_&_&Bs&Ts&O&R&V&Rest).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
exists h,os,fs,ws.
refine(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj Bs(conj Ts(conj O(conj R(conj _ Rest))))))))))))).
exact(Yi3X s ev old msg ws warm Old New V W).
Qed.
End QcLC.

Module QcLD.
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
Import Qef Qb8 QY Qet QaJ Qaj QjT Qrk QQ QbP Qab Qai QJ QcLB QcLC Qkm QN QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi3Z {F}(s:state 64 F)ev(msg:word 64):=
(forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data) /\
(forall b len,Yev s ev b len ->w2n msg+176<=w2n b).

Theorem Yi3a input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
YfY s bs pl rows n bo arr tx log builder msg fence first ->
Ybg s ev msg ->YcB bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yvt s ev rec ->Yi3Z s ev msg ->
Yj t msg 32=Yj s msg 32.
Proof.
intros D start U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal
(root&stack&tail&l&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b&
(Nest& (X& (owns&R&Own) &Obs) & (Startup&_&Access&Old) &_) &
_& (R0&Reads&Fields&Linked) &_&Res&_) (LogFloor&PacketFloor).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yi3Y s ev bs pl rows n bo arr tx log builder msg fence first old f low)as Change.
 
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Active:xinv ev rec[]l s).
{ destruct X as(Stack& (Packet&_) &Bank&Header).
refine(conj Stack(conj(conj Packet(conj _ _))(conj Bank Header))).
- intros p r Bad;inversion Bad.
- intros tab stride Htab Hstride Small p r base len Bad;inversion Bad. }
refine(Yi3W input ctxt s0 k YA s s t rec[]ev rec[]l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P(path_mapped _ _ _ _ M Site) (reached_root _ _)Fetch _ Target Order Floor
ltac:(rewrite Run;exact Time) (conj Tables(conj Reads(conj Fields Linked)))Journal _ Run).
- refine(conj(single_frame ev rec Fe Gap)(conj(conj Active(conj _ Obs))(conj(conj Startup(conj Tables(conj Access Links)))Handles))).
exists owns;split;[exact(Change owns Tables Old Links R)|].
intros p r In base len Rel.
destruct In as[Eq|Bad];[injection Eq as<- <-|inversion Bad].
exact(conj(proj1(Own ev rec(or_introl eq_refl)base len Rel))(PacketFloor base len Rel)).
- intros h data cap Slot Data Size Limit Low.
destruct(Res h data cap Slot Data Size Limit Low)as(_&other&Ro&Saved).
split;[exact(LogFloor h data Slot Data Low)|].
exists other;exact(conj(Change other Tables Old Links Ro)Saved).
Qed.
End QcLD.

Module QcLE.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbKf QEh Qs5 Qa9 Qbk QaT QG Qaf QJ QQ QT QN Qao Qaz Qau Qaj QaI Qae QdF Qa8 QgZ Qb06 QbLd Qck QGU Qab Qaa QSg Qac Qag QbYR QbeX Qef Qmz QEe QCB QU QaJ Qby QeE Qah QaC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YVU input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d body en ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yaj bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) /\
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)).
Proof.
intros D start Site Later R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof R as(h&old&fresh&warm&_&_&Limit&Positive&Tlo&Fence&Msg&Bound&B&T&_).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&Q&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Path.
destruct(YCd input ctxt s0 k st _ en bs tx D Visit Path B T Positive)as(j&Low&High&Name).
destruct journal_globals_fixed as((Stable&JK) & (Fixed&CK)).
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
rewrite(proj2(Yak _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(YAH start st M(Qau.Yae _ _ _ D)Visit)as(buf&actual&stop& (_&_&Cap&_) &_).
destruct(Ylp input ctxt s0 k d _ en D Site Later)as(base&BG&K).
rewrite B in BG;injection BG as<-.
pose proof(YlF bs ltac:(lia)).
split;[split;lia|]. split;[exact K|]. split;[lia|]. split;[exact High|].
rewrite(proj2(Yak _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.

Theorem Yi3b input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->
reached YA d(Yh guestFn_modify_state_commit)en ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first/\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))as Me.
destruct(YVU input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:Yow tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(YgU6 en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New&Index&Floor&All&High&_).
exact(conj(conj New(conj Index(conj Floor All)))High).
- destruct(Yghw en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New&Index&Floor&All&_&High&_).
exact(conj(conj New(conj Index(conj Floor All)))High).
Qed.
End QcLE.

Module QcLF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYa Qhh QKq QT QcLE QaJ QQ QJ QbLj QN Qaq QdF QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.

Theorem Yi3c input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first ca ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->
reached YA d(Yh guestFn_destroy_storage)en ->
mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Ycb en bs tx msg fence first ca ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
evaluate(Yh guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first/\
Ycb t bs tx msg fence first ca/\YK9 en t bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YB msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path M(R&Ix&Order&Links)Key J Run.
destruct(YVU input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(SK&K&Before&After&Cap).
pose proof(YgUR en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(Y3O en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as(T&I&F&A&High&Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(Yb9 en t bs tx msg fence first ca(fun owns H=>proj1(proj2 Step owns H))Key).
Qed.
End QcLF.

Module QVg.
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
Import Qjl Qeb QbJ QaB QT QU Qnk QaJ Qap QSs QbEX QFs Qbr Qaj QbNG QVe Qkb Qsu QpW Qsz QQ QbT Qbm Q9Q QMe Qc5 Qab Qai Qaf Qao QOh QJ Qbw Qgr Qac Qbo QgB Qnx Qaa QaI QN QkE Qqd Qnw QG QaQ Qam QaiZ Qaj3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Definition YGd {F} initial(s:state 64 F)tx key:=
account_key_phase initial s tx key \/Ye2 s tx 8 20 key.

Lemma readable_frame {F} phase(s t:state 64 F)tx key:Yl t=Yl s ->
YGd phase s tx key ->YGd phase t tx key.
Proof.
intros E[A|B];[left;exact(account_key_phase_frame phase s t tx key E A)|right;exact(YnC s t tx 8 20 key E B)].
Qed.
Theorem Yi3d {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R s ->YGd phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdX 8 "addr",s)=(None,t) ->
R t/\(phase=true ->YGd false t tx key).
Proof.
intros R Tables[Old|Res]M K Run.
- destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key Tables Old M K Run)as(Rt&Next).
split;[exact Rt|intro E;left;exact(Next E)].
- destruct(Yg9J s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" 20 key(or_introl eq_refl)ltac:(cbn;lia)M Tables Res K Run)as(Rt&Next).
split;[exact Rt|intro E;right;exact Next].
Qed.

Theorem Yi3e input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account_optional)en ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->YGd true en tx target ->
Ya en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->
memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdX 8 "addr")(YmO(Yh guestFn_get_account_optional))en result rv eq_refl Run)as(after&Mark&Tail).
pose proof(Yi3d true en after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
pose proof(Ydbu en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(Yddh en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")YwR)by(unfold YwR;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 en after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yh guestFn_get_account_optional)en(YmO(Yh guestFn_get_account_optional))after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(Yx3 _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycl after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yi3d false m z bs pl rows n bo arr tx log builder msg fence first target Rm(readable_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(Ydbu m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(Yddh m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yl m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ya6 _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(Yfa0 input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Visit Where)Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite<-H1;change(memory(Yl result)addr=memory(Yl after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.

Theorem YIF input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
forall key,YGd true s tx key ->Ya s(strlit "addr")key ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Root)as Cs.
destruct(Yd9N input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite YvS in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If Yqn Ygf panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-YvS;exact(reached_root _ _)).
destruct(YJS _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yd1 _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(readable_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qaa.Yn _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(Yi3e input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.

Theorem Yi3f input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YH ev ->w2n rec+104<=w2n ev ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
forall key,YGd true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)
by(intros a A;exact(YIF input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YsV en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(YsV en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(YsV en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(YsV en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKC en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(YBZ o en z ev rec Fe Gap Gk High Bs Ps).
Qed.

Definition Y5T(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,
Yam en bs pl rows n bo arr tx log builder msg fence first/\YGd true en tx key/\Ya en(strlit "addr")key.

 
Lemma Yi3g input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
mapped start' ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z/\
Y5T(set_locals ls(dec_clock x))) ->
YcE root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re&Low& (bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypa o x _ ev rec eq_refl Ix).
destruct(YeV _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi3f input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.

Lemma Yi3h input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y5T(set_locals ls(dec_clock x))) ->
YcE(before_mark mark body)e(rjbL o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YrZ a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "get_account")args p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->
reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\Y5T(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(YrZ a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(Yn _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(Yi3g input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS
x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(YgBS input ctxt s0 k lower _ z _ r D U P(Yn _ _ _ _ _ _ Site Rp)YgBQ YgBR Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QVg.

Module QL3.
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
Import Qjl Qhh QbeZ QCe Qb6 QYi QT QU Qan Qu4 QbT Qai QJ Qag Qaa QN Qaq QdF QG Qad Qm5 Qef QXq QbeN QRD Qab Qbp Qac QQ QcLE Qya QaJ QeE QVg Qbs QaA QjI Qbt Qb9 Qaij Qas QaW Qbd QaQ QaH Qbb Qcp QaI QO4 QeI QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi3i input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
Tables s ->Ya s(strlit "addr")ca ->YcL bs ca ->
w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
refine(YLL input ctxt initial k getter s s t ret Tables D Site
(reached_root _ _)I _ _ _ _ Call).
- intros u w Frame L.
exact(Yel u w bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Indexes&Ord&Links)F.
exact(Yr0 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F).
- intros en last rv At Fr Ad L Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
exact(YfvC input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D(Yn _ _ _ _ _ _ Site At)U P ltac:(lia)L Floor(Ad ca Addr)Key Opt).
Qed.

Lemma Yi3j {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YbW s bs tx ->w2n key+27<=w2n bs+80 ->Y9z true s tx key.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaR s base)specs items ->List.In spec specs ->
Yan s base(record_offset spec)(Yx q) ->YaP s hp q ->Yau q=20 ->Y69 hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybl s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya7 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
Qed.

Local Abbreviation nonce:=(Yh guestFn_increment_nonce).

Theorem Yi3k input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d nonce s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t/\forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Sp Floor Call Time.
assert(Phase:YGd true s tx ca).
{ pose proof(proj1(proj2 I))as Reads.
destruct(Ywd bs tx msg fence first s ca K Reads)as[[Low|High]|[Res _]].
- left;right;exact(Yi3j s bs pl rows n bo arr tx log builder msg fence first ca(proj1 I)Reads Low).
- left;left;exact(conj(proj1 Reads)High).
- right;exact Res. }
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z/\Key z).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct K as[Sep|Created].
- exact(conj(Yi3i input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))(or_introl Sep)).
- pose proof(Yb9 s g _ _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Created)as Kg.
destruct(YYJ input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Kg Floor Get ltac:(lia))as(New&Keep&_).
exact(conj New(or_intror(Yb9 g z _ _ _ _ _ _ Keep Kg))). }
unshelve epose proof(YghX s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz).
pose proof(Yr0 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yb9 z u _ _ _ _ _ _(fun X H=>proj1(Yxt z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Yi3b input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as(Final&High).
split;[exact(Yel last t _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yy End)(f_equal memaddrs End)(f_equal be End)Final)|].
intros a H Fit.
rewrite(f_equal memory End:memory t=memory last),High by exact H.
rewrite(fresh_high _ _ _ _ Fresh a H),<-(f_equal memory E:memory g=memory s).
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
exact(YIF input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Visit)
(proj1(Yel s g _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I))ca(readable_frame true s g tx ca E Phase)Arg
ltac:(rewrite(f_equal globals E:globals g=globals s);exact Sp)Fit H U P Get ltac:(lia)).
Qed.
End QL3.

Module QcLG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qbg QY QT QbKq QbLW QbLx QU QdI QaC QQ Qbc Qab Qac Qag Qaf QJ Qeu QaI Qaa QN Qaz Qby Qam QbLy Qae.

Open Scope N_scope.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation set_account:= (Yh guestFn_set_account).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation journal_set:= (Yh guestFn_jset).
Local Abbreviation Yuk:= (Yh guestFn_sk_make).

Import SourceSemantics.
Import QbLz Qs5 QeE Qah Qa9 QbKf Qau QG Qaj.
Local Opaque evaluate guestAst Yi.

Definition Yi3l {F}(en:state 64 F)(R:state 64 F->Prop)log:Prop:=
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
(forall u,reached commit en journal_set u ->R u) /\
(forall u,reached commit en clear_storage u ->
R u/\(forall z,reached clear_storage u table_set z ->R z) /\
(forall z,reached clear_storage u journal_del z ->R z)).

Example commit_journal_stable:keeps_key(strlit "journal")Ydj commit=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yi3m input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start commit en ->
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
Yi3l en R log ->Yfvj en R bs log.
Proof.
intros D start M Visit R(J&Writes&Clear).
pose proof(YP _ _(proj1 M)_ _ Visit)as Ce.
assert(Binding:forall body u,(body=journal_set \/body=journal_del) ->reached commit en body u ->Yfvf u log).
{ intros body u Kind At.
destruct(Yfjg start u body M(Qau.Yae _ _ _ D)
Kind(Yn _ _ _ _ _ _ Visit At))as(hp&buf&_&_&_&_&Cap).
split;[|exact Cap].
rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Ce commit_journal_stable At));exact J. }
split.
- intros u At;exact(conj(Writes u At)(Binding _ _(or_introl eq_refl)At)).
- intros u At;destruct(Clear u At)as(Ru&Setters&Deletes).
refine(conj Ru(conj Setters(conj _ _))).
+intros z Key.
destruct Ru as(h&old&fresh&warm&_&_&_&_&_&_&_&_&BG&_).
exact(Yfrg input ctxt s0 k u bs D(Yn _ _ _ _ _ _ Visit At)BG _ z Key).
+intros z Del;exact(conj(Deletes z Del)(Binding _ _(or_intror eq_refl)(Yn _ _ _ _ _ _ At Del))).
Qed.
End QcLG.

Module QcLH.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbKf Qs5 Qca Qa9 Qbk QeL QaT Qc8 Qah QG Qaf QJ QQ QT QN Qaa Qao Qaz Qby QcY Qdx QbBl QbBm QaC QeE Qau Qaj QaI Qae.
Open Scope N_scope.
Local Opaque evaluate.

Import QcLG QEh QgZ QbLz QbKq QJ5 Qab Qag Qac.
Local Opaque Yi guestAst.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_set:= (Yh guestFn_jset).

Example write_after_init:
Ye7 Yd3 ProofBatch0087.Qs5.Y1b
ProofBatch0087.Qs5.Yfjf journal_set=false.
Proof. vm_compute;reflexivity. Qed.

Theorem Yi3n input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start commit en ->
(body=journal_set \/body=clear_storage) ->reached commit en body u ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yam u bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\w2n(YE bs)+64<=w2n tx.
Proof.
intros D start Root Kind Visit J(hp&old&fresh&warm&_&_&Limit&Positive&TF&FM&MF&End&B&T&_).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:Ye7 Yd3 ProofBatch0087.Qs5.Y1b
ProofBatch0087.Qs5.Yfjf body=false).
{ destruct Kind as[->| ->];[exact write_after_init|exact destroy_requires_initialization]. }
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _ C Good Bad(Yn _ _ _ _ _ _ Root Visit))as(q&st&Q&Init&Path).
pose proof(Yc5 Yd3 _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YCd input ctxt s0 k st _ u bs tx D Init Path B T Positive)as(j&Low&High&Name).
destruct journal_globals_fixed as((Stable&JK) &_).
pose proof(Yak _ _ JK _ _ _ _(YP _ _ C _ _ Init)Stable Path)as FromInit.
pose proof(Yak _ _ JK _ _ _ _(YP _ _ C _ _ Root)commit_journal_stable Visit)as FromCommit.
rewrite<-(proj2 FromCommit),(proj2 FromInit),Name in J;injection J as<-.
pose proof(YlF bs ltac:(lia));lia.
Qed.

Theorem Yi3o input ctxt s0 k en t bs pl rows n bo arr tx log builder msg fence first ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start commit en ->
Yi3l en(fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first)log ->
scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros D start M Visit L High Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
destruct(Yi3m input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D M Visit L)as(Journal&Clear).
refine(YZx en t(fun st=>memory st a=memory en a)ret Map Run _ _ _ eq_refl).
- intros u v Frame Old;exact(eq_trans(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)Frame)Old).
- intros u v _ Same _ _ Old;rewrite(f_equal fst Same:memory v=memory u);exact Old.
- intros body u v val Kind At Eval Old;rewrite<-Old.
assert(Tables:Yam u bs pl rows n bo arr tx log builder msg fence first).
{ destruct Kind as[->| ->];[exact(proj1(Journal u At))|exact(proj1(Clear u At))]. }
destruct(Yi3n input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first D Visit Kind At(proj1 L)Tables)as(Before&After&Buffer).
destruct Kind as[->| ->].
+destruct(Journal u At)as(_&Log&Cap).
exact(YfsG en u v bs pl rows n bo arr tx log builder msg fence first val a Map Tables Before After Log Cap At Eval High).
+exact(Yfvi u v bs pl rows n bo arr tx log builder msg fence first val a(path_mapped _ _ _ _ Map At)(Clear u At)Before After Buffer High Eval).
Qed.
End QcLH.

Module QcLI.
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
Import QQ QG QfQ QMm QiY QaM QbN Qcv Qdy Qav QfM Qax Qaa QJ Qaf Qao QcT Qbl QjX Qau Qaj QN.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QNf QT.
Definition Yi3p(p:prog 64):=match p with
|DecCall k One f[Var Local addr]_=>
bool_decide(k=strlit "a") &&bool_decide(f=strlit "get_account") &&bool_decide(addr=strlit "addr")
|_=>false end.
Example nonce_heap_checks:
forallb(YaG Yi3p QiY.writer_family)(functions guestAst)=true/\
forallb(YaG Yi3p Yje)(functions guestAst)=true/\
excludes_site Yi3p Yje YfX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yi3q {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_increment_nonce)s ->
Ygd s.
Proof.
intros M Base Hit.
destruct nonce_heap_checks as(Writers&Init&First).
exact(Ydcn start s Yi3p(Yh guestFn_increment_nonce)M
Base Writers Init eq_refl eq_refl First eq_refl Hit).
Qed.
End QcLI.

Module QcLJ.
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
Import QbK QT Qa3 QQ4 Qdo QQ Qg7 QJ8 QN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Example is_account_alive_frame_globals:
call_global_check(strlit "ev")(enabled(YFd(strlit "ev")))(Yh guestFn_is_account_alive)=true/\
call_global_check(strlit "cur_cont")(enabled(YFd(strlit "cur_cont")))(Yh guestFn_is_account_alive)=true/\
call_global_check(strlit "evm_empty")(enabled(YFd(strlit "evm_empty")))(Yh guestFn_is_account_alive)=true/\
call_global_check(strlit "frame_mem_ptr")(enabled(YFd(strlit "frame_mem_ptr")))(Yh guestFn_is_account_alive)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example get_account_optional_scratch_check:arena_check Yde0(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi3r {F}(s t:state 64 F)sp v:
mapped s ->YlB sp(globals s) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return v),t) ->YlB sp(globals t).
Proof.
intros M Sp Run.
pose proof(Yoz Yqa(@Yso(YlB sp)F) (@YCx(YlB sp)(YTK sp)F)Yddz Yddx(Yddy sp))as Env.
exact(YpB _(YTK sp)_ Env _ get_account_optional_scratch_check s t _ M Sp Run Logic.I).
Qed.

Theorem Y5r {F}(s t:state 64 F)r:
code s=Yi ->evaluate(Yh guestFn_is_account_alive,s)=(r,t) ->
forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct is_account_alive_frame_globals as(G1&G2&G3&G4).
destruct K as[->|[->|[->| ->]]].
- exact(YbG _ _(@YmP F _)_ G1 s t r C Run).
- exact(YbG _ _(@YmP F _)_ G2 s t r C Run).
- exact(YbG _ _(@YmP F _)_ G3 s t r C Run).
- exact(YbG _ _(@YmP F _)_ G4 s t r C Run).
Qed.
End QcLJ.

Module QcLK.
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
Import QcLJ Qkh Qbg QT QxD Qr4 QU Qnk QaJ Qap QbEX QFs QrR Qbr Qaj QbNG QVe Qkb Qsu QpW Qsz QQ QbT Qbm Qab Qai Qao QJ Qbw Qaa QXy QaI QN Qb9L QkE QG Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem Yi3s input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YH ev ->w2n rec+104<=w2n ev ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.

pose proof(YQ2 en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi3r x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yfa1 input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Y5r en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Y5r en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Y5r en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Y5r en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
exact(Ypa o last _ ev rec eq_refl(YBZ o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.

Lemma Yi3t:Yqc(Yh guestFn_is_account_alive).
Proof. unfold Yqc,YbL6;intros k I;cbn[YIe map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yi3u:complete_pairs(Yh guestFn_is_account_alive)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yi3v input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
mapped start' ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
(forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached QG.entry_call start(Yh guestFn_is_account_alive)(set_locals ls(dec_clock x)) /\lower<=clock z/\
ga_rt(set_locals ls(dec_clock x))) ->
YcE root start'(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re&Low& (bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypa o x _ ev rec eq_refl Ix).
destruct(YeV _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi3s input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma Yi3w input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
YcE(before_mark mark body)e(rjbL o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YrZ a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "is_account_alive")args p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->
reached QG.entry_call start(Yh guestFn_is_account_alive)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(YrZ a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(Yn _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(Yi3v input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS
x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(YgBS input ctxt s0 k lower _ z _ r D U P(Yn _ _ _ _ _ _ Site Rp)Yi3t Yi3u Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QcLK.

Module QcLL.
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
Import Qjl Qeb QbJ QaB QT QU Qnk Qap QSs QbEX QFs Qbr Qaj QbNG QVe Qsu QpW QQ QbT Qbm Q9Q QMe Qc5 Qab Qai Qaf Qao QOh QJ Qgr Qac Qbo QgB Qnx Qaa QaI QN QkE Qqd Qnw QG QaQ Qam QaiZ Qaj3.

Import QcLK QVg Qsz Q8J Qkb QaJ Qa2 QhT QaU Qbw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YSV root(h:S)f(Seed:S->Prop):=
forall site args x p ls rt,YN site f args ->lreach root h site x ->
QJ.entry_call x f args p ls rt ->Seed(set_locals ls(dec_clock x)).


Lemma Yi3x input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
YSV(before_mark mark body)h(strlit "get_account")Y5T ->
Yhx(before_mark mark body)h(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypa o x _ ev rec eq_refl Ix).
destruct(YeV _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi3f input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcLL.

Module QEF.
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
Import QT Qa3 QSs QFs QQ Qe8 QcCk Qg7 Qaf QJ Qfd QJ8 QN Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).

Example nonce_keys_check:
List.forallb(fun k=>call_global_check k(enabled(YFd k))nonce_copy_tail)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Example nonce_evm_check:evm_free YeH nonce_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yi3y {F}(s t:state 64 F)sp v:
mapped s ->YlB sp(globals s) ->evaluate(nonce_body,s)=(Some(panSem.Return v),t) ->
forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Sp Run k In.
assert(Shape:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail)by reflexivity.
rewrite Shape in Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 M)Fn Lookup)as ->.
rewrite(f_equal globals Frame:globals t=globals last).
pose proof nonce_keys_check as All;rewrite List.forallb_forall in All.
rewrite(YbG _ _(@YmP F k)nonce_copy_tail(All k In)_ _ _(YP _ _(proj1 M)_ _ Post)Tail).
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:try solve[apply(YsV(set_locals ls(dec_clock s))mid _(proj1 M)Get);auto 5].
change(YlB sp(globals s))in Sp.
unfold YlB,scratch_key in Sp;rewrite Sp;exact(YKC(set_locals ls(dec_clock s))mid sp value M Sp Get).
Qed.
End QEF.

Module QcLM.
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
Import QL3 QdF Qef QU Qan QcLH QcLG QcLI Qcv QT QbLz QcLL QEF Qau QaJ Qap Qaj QbNG QaC QfQ Qkb Qsu Qsz QQ QbT Qe8 QcCk Qab QVg Qai Qao QJ Qgr Qac QhT Qaa QaI QN QkE Qa2 QG Qaz Qad Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).

Definition Yi3z(s:S):=
forall en,reached nonce_body s(Yh guestFn_modify_state_commit)en ->
exists bs pl rows n bo arr tx log builder msg fence first,
Yi3l en(fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first)log.

Definition Yi40(s:S):=
exists bs pl rows n bo arr tx log builder msg fence first addr,
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
Ya s(strlit "addr")addr/\Ycv bs tx msg fence first s addr/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs.

Definition Yi41(s:S):=Yi3z s \/Yi40 s.
Definition Yi42(s:S):=(Y5T s/\Yi3z s) \/Yi40 s.

Theorem Yi43 input ctxt s0 k(d s t o:S)ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d nonce_body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YH ev ->w2n rec+104<=w2n ev ->Yi42 s ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros D start Site Rd U P Run Low Fr Gap Seed I.
pose proof(Yn _ _ _ _ _ _ Site Rd)as Visit.
destruct Seed as[Seed|Indexed].
2:{ destruct Indexed as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&Tables&Addr&Key&J&Floor).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YeV s ev rec(proj1(proj1 I)))as(sp&Sp&Bound&Cap).
destruct(Yi3k input ctxt s0 k d s t key lower bs pl rows n bo arr tx log builder msg fence first ret sp
D Site Rd U P Ms Tables Addr Key J Sp Floor Run Low)as(_&High).
refine(YBZ o s t ev rec Fr Gap(Yi3y s t sp ret Ms Sp Run)_(proj1 I)(proj2 I)).
intros a Hi;exact(High a ltac:(lia)ltac:(lia)). }
destruct Seed as((bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Phase&Addr) &Sites).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Qau.Yae _ _ _ D)as Base.
pose proof(Yi3q start s Map Base Visit)as Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YeV s ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
refine(YBZ o s t ev rec Fr Gap(Yi3y s t sp ret Ms Sp Run)_(proj1 I)(proj2 I)).
set(H:=fun x:S=>forall a,w2n rec<=w2n a ->memory x a=memory s a).
refine(Yhjb s t ret(fun x=>H x/\Ygd x)H Ms
(conj(fun a _=>eq_refl)Init)_ _ _ _ _ _ Run).
- intros u v E A;change(H(Yl v) /\Ygd(Yl v));rewrite E;exact A.
- intros u v E A;change(H(Yl v));rewrite E;exact A.
- intros en last v At Frame Arg(Old&Heap)Get.
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Time.
split.
+intros a Hi;rewrite<-(Old a Hi).
exact(YIF input ctxt s0 k en last v a sp lower bs pl rows n bo arr tx log builder msg fence first
D Root(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Frame RM)key
(readable_frame true s en tx key Frame Phase)(Arg key Addr)
ltac:(rewrite(f_equal globals Frame:globals en=globals s);exact Sp)ltac:(lia)ltac:(lia)U P Get ltac:(lia)).
+exact(Yv5 QG.entry_call start 0(proj1 Map)Base
(Yvo start Map Base)(Yh guestFn_get_account,en)Root eq_refl _ _ Get
Logic.I(N.le_0_l _)Heap).
- intros pre At(_&hp&Ptr&_&Hi&Al);exists hp;exact(conj Ptr(conj Al Hi)).
- intros pre updated hp next At(Old&h&Ptr&Lo&_) [Before After Al Span _ _ _ _ _]Keys Keep.
split.
+intros a Hi;rewrite(Keep a ltac:(lia));exact(Old a Hi).
+unfold Yo in Before;rewrite Ptr in Before;injection Before as<-.
exists next;split;[exact After|split;[exact(N.le_trans _ _ _ Lo(proj1 Span))|exact(conj(proj2 Span)Al)]].
- intros en last v At Arg(Old&_)Edit a Hi.
destruct(Sites en At)as(b&p&r&count&out&ar&tr&l&bu&m&f&fst&Layout).
rewrite<-(Old a Hi).
exact(Yi3o input ctxt s0 k en last b p r count out ar tr l bu m f fst v a D Map
(Yn _ _ _ _ _ _ Visit At)Layout ltac:(lia)Edit).
Qed.

Lemma Yi44 input ctxt s0 k lower(a u h o:S)ev rec body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "increment_nonce")args ->
YSV(body)h(strlit "increment_nonce")Yi42 ->
Yhx(body)h(qbb o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd At)(YNe x site _ args p ls rt Here Enter))as Rp.
pose proof(Ya6 _ _ _ _ _ _ _ _ Rp DRun Body)as Bound.
assert(Low:lower<=clock z)by lia.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi43 input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(Ypa o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl).
Qed.
End QcLM.

Module QcLN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeS Qbem QkY QY QT QU Qa0 Qaf QJ Qac Qaa QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yi45(s:S)ca body(u v:S):Prop:=
reached Yge s body u/\Ya u(strlit "addr")ca/\
exists ret,evaluate(body,u)=(Some(panSem.Return ret),v).

Definition Yi46(s:S)ca z:Prop:=
exists a b c d e f,
Yl a=Yl s/\Yi45 s ca(Yh guestFn_destroy_storage)a b/\
Yl c=Yl b/\Yi45 s ca(Yh guestFn_mark_account_created)c d/\
Yl e=Yl d/\Yi45 s ca(Yh guestFn_increment_nonce)e f/\
Yl z=Yl f.

Theorem Yi47(s z:S)m ca:
code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->
Yj s m 32=panSem.Word ca ->evaluate(Yge,s)=(None,z) ->
Yi46 s ca z.
Proof.
intros C M K Cell Prefix.
assert(Site:reached Yge s Yghm s).
{ eapply reached_child;[apply reached_root|].
unfold Yge;cbn[Yh guestFn_start_child body].
lazymatch goal with|-child_run(If ?g ?a ?b)_ _ _=>
exact(branch_run g a b s(n2w 1)ltac:(cbn[eval];rewrite K;reflexivity))end. }
rewrite evaluate_eqn in Prefix;cbn[Yge Yh guestFn_start_child body evaluate_body eval]in Prefix.
rewrite K in Prefix.
destruct(YgiW s z m ca C M Cell Prefix)as(x&fin&At&Eq&Target&Writes&Out).
pose proof(Yn _ _ _ _ _ _ Site At)as W.
destruct(Ya4 _ _ _ _ Writes)as(y&Delete&More).
destruct(Ya4 _ _ _ _ More)as(w&Mark&Nonce).
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
pose proof(reached_child _ _ _ _ _ _ Y(seq_right_run _ _ _ _ Mark))as N.
destruct(YgiX x y(strlit "destroy_storage")(strlit "addr")(Yh guestFn_destroy_storage)ca
(YP _ _ C _ _ W)ltac:(vm_compute;reflexivity)Target Delete)as(a&b&v&P&A&Addr&Del&B&Ty).
destruct(YgiX y w(strlit "mark_account_created")(strlit "addr")(Yh guestFn_mark_account_created)ca
(YP _ _ C _ _ Y)ltac:(vm_compute;reflexivity)Ty Mark)as(c&d&v' &Q&D&Adr&Mk&E&Tw).
destruct(YgiX w fin(strlit "increment_nonce")(strlit "addr")(Yh guestFn_increment_nonce)ca
(YP _ _ C _ _ N)ltac:(vm_compute;reflexivity)Tw Nonce)as(e&f&v'' &R&F&Arg&Inc&G&_).
exists a,b,c,d,e,f.
refine(conj(eq_trans A Eq)(conj _(conj(eq_trans D B)(conj _(conj(eq_trans F E)(conj _(eq_trans Out G))))))).
- split;[eapply Yn;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply Yn;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- split;[exact(Yn _ _ _ _ _ _ N R)|split;[exact Arg|now exists v'']].
Qed.
End QcLN.

Module QcLO.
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
Import QzX QkQ Qqa QY QT Qkd Qau QaJ QZ Qap Qbr Qaj Qkb QpW QQ Qe8 Qaw Qab Qai QfW Qao QJ QhT Qaa QN QkE Qa2 QG Qd8 QnE.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yi48 input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->
Yhx(before_mark mark body)h(qbb o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl.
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
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Order&_).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YP7(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m& -> &Lo&Hi&Gm).
destruct(YVK(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
split.
- refine(Yfyw x z o ev rec fp sp m Fe Gap Ga Fp Sp Lo ltac:(lia)Cap Gm _(proj1 Ix)).
intros addr A;apply Outside;unfold Yxa;lia.
- apply(YiL x z ev);[| |exact(proj2 Ix)].
+change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+intros i I;unfold YmJ in I;unfold Yj;apply Outside;unfold Yxa;right.
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcLO.

Module QcLP.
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
Import QblB QY QT Qog QU QZ Qap QaG QbU QT3 Qbq QbNF Qkb Qsu QQ QqE Qab Q3O Qao Qbw Qag Qkw Qy3 QN Qam Qay Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Definition qroom {F}(o:state 64 F)ev rec(x:state 64 F):=qbb o ev rec x/\Yiq x ev.

Lemma Yi49 {F}(o x z:state 64 F)ev rec:
Yy z=Yy x ->qroom o ev rec x ->qroom o ev rec z.
Proof.
intros D(Ix&Fit);split;[exact(Ypa o x z ev rec D Ix)|].
refine(YY3 x z ev Fit _);intros;unfold Yj;now rewrite(f_equal fst D:memory z=memory x).
Qed.

Lemma Yi4A {F} root(start o:state 64 F)ev rec site args:
mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "charge_state_gas")args ->
YcE root start(qroom o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At(Ix&Fit)Enter Body Fl.
split;[exact(YfzM root start o ev rec site args M Fe Gap Here x p ls rt r z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx&_) &_).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(Yfz6(set_locals ls(dec_clock x))z ev _ YbNy r(proj1 Mx)Ev Fe
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
refine(YY3 x z ev Fit _).
intros i[-> | ->];apply Kp;right;right;[exists 16|exists 232];cbn;tauto.
Qed.

Lemma Yi4B {F}(x z o:state 64 F)ev rec r:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->qroom o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaW r ->
qroom o ev rec z.
Proof.
intros Mx Fe Gap(Ix&Fit)Run Flow.
split;[exact(YfzN x z o ev rec r Mx Fe Gap Ix Run Flow)|].
destruct Ix as((Sx&Ox) &Bx).
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YDu F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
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
refine(YY3 x(set_locals(locals x)u)ev Fit _).
intros i I;apply Keep;intros j J Eq;apply Ydn in Eq;
change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
Qed.

Lemma Yi4C {F}(x z o:state 64 F)ev rec a e r:
Yvn[64;72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->
qroom o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaW r ->qroom o ev rec z.
Proof.
intros Sq Fe Gap(Ix&Fit)Run Flow.
split;[exact(YfzO x z o ev rec a e r Sq Fe Gap Ix Run Flow)|].
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
refine(YY3 x z ev Fit _).
intros j J;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));intro Eq.
apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in In;intuition lia.
Qed.
End QcLP.

Module QcLQ.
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
Import Qch QjP QT Qke Q8J QcLL QcLO QEF QcLM QyR QaJ Qap Qbr Qaj QCd Qkb Qsu Qsz QQ Qe8 Qab Qai Qao QJ QhT Qaa QN Qa2 QG QRT Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark Ysg YcR).
Definition YSu f:=YO4 f||bool_decide(f=strlit "child_message").
Example tail_covered:create_checked YSu prefix=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yi4D input ctxt s0 k lower(a u h o:S)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YcR h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "increment_nonce")args ->
YSV prefix h(strlit "increment_nonce")Yi42 ->
Yhx prefix h(qbb o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u h x z Ysg YcR site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi43 input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(Ypa o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl).
Qed.

Import Qb3.
Definition tail_active(h:S):=exists ev rec,Yay h ev rec.
Definition tail_sites(o:S)ev rec(h:S):=
YSV prefix h(strlit "increment_nonce")Yi42/\
forall w last ex,tail_active h ->reached YcR h YhO w ->qbb o ev rec w ->
evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.

Lemma Yi4E input ctxt s0 k lower(a u h last o:S)ev rec ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YcR h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->tail_sites o ev rec h ->qbb o ev rec h ->
evaluate(YcR,h)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap(Seed&Launch)I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.
assert(W:Yhyd o ev rec prefix h YSu).
{ intros site f args Name Here;unfold YSu,YO4 in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi4D input ctxt s0 k lower a u h o ev rec site args D U P Root Rd DRun Cut M Fe Gap Here Seed).
- exact(Yi48 input ctxt s0 k lower a u h o ev rec Ysg YcR site args D U P Root Rd DRun Cut Fe Gap Here). }
destruct(YDo _ _ _ sc_cut YcR h h last _ ex(reached_root YcR h)Run)as[Pre|(w&lst&Path&Site&Bind)].
{ exact(Yhye h last o ev rec _ _ YSu tail_covered M Fe Gap W I Pre eq_refl). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yhye h pre o ev rec _ None YSu tail_covered M Fe Gap W I Exec Logic.I)as Ipre.
pose proof(Ypa o pre w ev rec(eq_sym Data)Ipre)as Iw.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Sc&Ret)|(_&Sc)].
- exfalso;rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;discriminate Ret.
- exact(YgV o lst last ev rec Exit(Launch w lst ex(ex_intro _ ev(ex_intro _ rec(proj1(proj1 I))))(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Iw Sc)).
Qed.
End QcLQ.

Module QcLR.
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
Import Qjl QjA QbXc Qar QT QU QbHN Qan Qap Qaj QgL Qkb Qsu QG8 QQ QbT Qa8 Qab Qai QJ QeI Qgr Qaa Qaj5 QaI QN QkE QG Qam Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Theorem Yi4F input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n rec<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr Above.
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
pose proof(YgV o ex en ev rec eq_refl Ix)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target)by(exact(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).

pose proof(Y2W input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
pose proof(proj1(YgRn input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.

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
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.

pose proof(Yddm en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yz)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _=>_ end]=>destruct x end;inversion Tail2;subst;
change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.

Theorem Yi4G input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr Above.
exact(Yi4F input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr ltac:(lia)).
Qed.
End QcLR.

Module QcLS.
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
Import QblB Q6e Qar QY QT QU QEs QcLR Qan QZ Qap Qaj QgL QVe Qsu Q7t Q9h QpW QG8 QQ QbT Qa8 Qab Qai QJ QeI Qgr Qy3 Qaa QaI QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Definition has_room {F}(o:state 64 F)ev rec(x:state 64 F):=rjbL o ev rec x/\Yiq x ev.

Lemma Yi4H {F}(x z:state 64 F)ev:
YH ev ->Yiq x ev ->
(forall a,w2n ev<=w2n a ->memory z a=memory x a) ->Yiq z ev.
Proof.
intros(L&H&_)Fit K.
change scratchEnd with 2965299200 in H.
apply(YY3 x z ev Fit);intros i I;unfold Yj;apply K.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yi4I input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(YiM)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(YiM,ex)=(Some(panSem.Return v),ef) ->
forall q,w2n rec<=w2n q ->memory ef q=memory ex q.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run q Above.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

refine(proj2(Y1A ex ef v(fun y=>rjbL o ev rec y/\memory y q=memory ex q)Mx Run _
(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E _ _(Bx&Fx);split;[exact(rjbL_data o x y ev rec E Bx)|].
now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx);split;[exact(Yi3K x y o ev rec Fe Gap Step Bx)|].
destruct Step as(hp&stop&HF&G&Hi).
rewrite<-Fx;apply Hi.
destruct(YeV x ev rec(proj1(proj1 Bx)))as(sp&_&Lo&Bound);lia. }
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
2:{
exact(Yi4F input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(Ypa o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdM ex en _ _ eq_refl Idx)Order eq_refl(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl)Body q Above). }
exact(conj W(conj Buf(YgBS input ctxt s0 k lower en z ec _ D U P Re Yi3H Yi3I Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.

Theorem Yi4J input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(YiM)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(YiM,ex)=(Some(panSem.Return v),ef) ->
Yiq ex ev ->Yiq ef ev.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run Fits.
apply(Yi4H ex ef ev Fe Fits).
intros q Above.
exact(Yi4I input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run q ltac:(lia)).
Qed.
End QcLS.

Module QcLT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qap QZ Qy3 QY QcLS Qkb Qsu Qag QcLP.
Import Parameters SourceSemantics.
Open Scope N_scope.

 
Definition parent_watch {F}(origin:option(state 64 F))(x:state 64 F)ev:=
match origin with
|None=>Yiq x ev
|Some s=>Yj x ev 112=Yj s ev 112
end.

Definition Yi4K {F}(origin:option(state 64 F))(o:state 64 F)ev rec x:=
qbb o ev rec x/\parent_watch origin x ev.

Lemma Yi4L {F} origin(x z:state 64 F)ev:
YH ev ->parent_watch origin x ev ->
(forall a,w2n ev<=w2n a ->memory z a=memory x a) ->parent_watch origin z ev.
Proof.
destruct origin as[s|];[|exact(Yi4H x z ev)].
intros(_&Roof&_)Eq Keep;change scratchEnd with 2965299200 in Roof.
unfold parent_watch,Yj in*;rewrite Keep;[exact Eq|].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Yi4M {F} origin(o x z:state 64 F)ev rec:
Yy z=Yy x ->Yi4K origin o ev rec x ->Yi4K origin o ev rec z.
Proof.
intros E(B&Watch);split;[exact(Ypa o x z ev rec E B)|].
destruct origin.
- unfold parent_watch,Yj in*;rewrite(f_equal fst E:memory z=memory x);exact Watch.
- exact(proj2(Yi49 o x z ev rec E(conj B Watch))).
Qed.
End QcLT.

Module QcLU.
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
Import QzX Qcv QkQ Qqa QT Qke QcLH QcLL QL3 QcLO QEF QcLI QcLM QcLP QyR QcLQ Qkd Qau QaJ Qap Qbr Qaj QfQ Qkb Qsu Qsz QQ QbT Qe8 Qaw QcCk Qab QVg Qai QcLS QfW Qao QJ Qgr Qac QhT Qy3 Qaa QN QkE Qa2 QG Qad Qam QnE QcLT.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).

Theorem Yi4N saved input ctxt s0 k(d s t o:S)ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d nonce_body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YH ev ->w2n rec+104<=w2n ev ->Yi42 s ->qbb o ev rec s ->parent_watch saved s ev ->parent_watch saved t ev.
Proof.
intros D start Site Rd U P Run Low Fr Gap Seed I Fits.
apply(Yi4L saved s t ev Fr Fits);intros cell Above.
pose proof(Yn _ _ _ _ _ _ Site Rd)as Visit.
destruct Seed as[Seed|Indexed].
2:{ destruct Indexed as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&Tables&Addr&Key&J&Floor).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YeV s ev rec(proj1(proj1 I)))as(sp&Sp&Bound&Cap).
destruct(Yi3k input ctxt s0 k d s t key lower bs pl rows n bo arr tx log builder msg fence first ret sp
D Site Rd U P Ms Tables Addr Key J Sp Floor Run Low)as(_&High).
exact(High cell ltac:(lia)ltac:(lia)). }
destruct Seed as((bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Phase&Addr) &Sites).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Qau.Yae _ _ _ D)as Base.
pose proof(Yi3q start s Map Base Visit)as Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YeV s ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).

set(H:=fun x:S=>forall a,w2n rec<=w2n a ->memory x a=memory s a).
enough(Final:H t)by exact(Final cell ltac:(lia)).
refine(Yhjb s t ret(fun x=>H x/\Ygd x)H Ms
(conj(fun a _=>eq_refl)Init)_ _ _ _ _ _ Run).
- intros u v E A;change(H(Yl v) /\Ygd(Yl v));rewrite E;exact A.
- intros u v E A;change(H(Yl v));rewrite E;exact A.
- intros en last v At Frame Arg(Old&Heap)Get.
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Time.
split.
+intros a Hi;rewrite<-(Old a Hi).
exact(YIF input ctxt s0 k en last v a sp lower bs pl rows n bo arr tx log builder msg fence first
D Root(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Frame RM)key
(readable_frame true s en tx key Frame Phase)(Arg key Addr)
ltac:(rewrite(f_equal globals Frame:globals en=globals s);exact Sp)ltac:(lia)ltac:(lia)U P Get ltac:(lia)).
+exact(Yv5 QG.entry_call start 0(proj1 Map)Base
(Yvo start Map Base)(Yh guestFn_get_account,en)Root eq_refl _ _ Get
Logic.I(N.le_0_l _)Heap).
- intros pre At(_&hp&Ptr&_&Hi&Al);exists hp;exact(conj Ptr(conj Al Hi)).
- intros pre updated hp next At(Old&h&Ptr&Lo&_) [Before After Al Span _ _ _ _ _]Keys Keep.
split.
+intros a Hi;rewrite(Keep a ltac:(lia));exact(Old a Hi).
+unfold Yo in Before;rewrite Ptr in Before;injection Before as<-.
exists next;split;[exact After|split;[exact(N.le_trans _ _ _ Lo(proj1 Span))|exact(conj(proj2 Span)Al)]].
- intros en last v At Arg(Old&_)Edit a Hi.
destruct(Sites en At)as(b&p&r&count&out&ar&tr&l&bu&m&f&fst&Layout).
rewrite<-(Old a Hi).
exact(Yi3o input ctxt s0 k en last b p r count out ar tr l bu m f fst v a D Map
(Yn _ _ _ _ _ _ Visit At)Layout ltac:(lia)Edit).
Qed.

Local Abbreviation prefix:=(before_mark Ysg YcR).
Lemma Yi4O saved input ctxt s0 k lower(a u h o:S)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YcR h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "increment_nonce")args ->
YSV prefix h(strlit "increment_nonce")Yi42 ->
Yhx prefix h(Yi4K saved o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4D input ctxt s0 k lower a u h o ev rec site args D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u h x z Ysg YcR site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4N saved input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(Ypa o x _ ev rec eq_refl Ix)Fits).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl).
Qed.

Lemma Yi4P saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->
Yhx(before_mark mark body)h(Yi4K saved o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi48 input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)|].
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
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Order&_).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YP7(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m& -> &Lo&Hi&Gm).
destruct(YVK(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
apply(Yi4L saved x z ev Fe Fits);intros addr A;apply Outside;unfold Yxa;lia.
Qed.
End QcLU.

Module QIG.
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
Import Qhh Qya QQQ Qb6 Qbep QeE QkY QY QU QcLF QcLM QcLN Qan QaJ Qap QbNG Qkb Qsu QQ QbT Qab Qai QJ Qac Qag Qaa QN QkE QdF QG Qae QcLU QcLT.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yi4Q(s:S):=
exists bs pl rows n bo arr tx log builder msg fence first m ca,
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "cm")m/\Ya s(strlit "kind")(n2w 2) /\
Yj s m 32=panSem.Word ca/\Ycb s bs tx msg fence first ca.

Lemma Ynz(x y:S)bs pl rows n bo arr tx log builder msg fence first ca:
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycb u bs tx msg fence first ca in
Yl y=Yl x ->Tables x ->Key x ->Tables y/\Key y.
Proof.
intros Tables Key Eq Tbl K;split.
- exact(Yel x y bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(Yb9 x y bs tx msg fence first ca(Ya1 x y _ _ _ _ _ Eq)K).
Qed.

Theorem Yi4R input ctxt s0 k lower(d u s z o:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Yge s ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->mapped s ->Yi4Q s ->qbb o ev rec s ->
evaluate(Yge,s)=(None,z) ->qbb o ev rec z/\Yj z ev 112=Yj s ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M
(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&m&ca&T&J&Floor&Cm&Kind&Cell&K)I Pre.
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
as(Tb&Kb&_&High&_).
destruct(Ynz b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YSf c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv&Keep&Hi&_).
pose proof(Yb9 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ynz v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya6 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
assert(Seed:Yi42 e).
{ right.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
exact(conj Te(conj Arg(conj(or_intror Ke)(conj(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re
(proj1 journal_globals_fixed))Jd)Floor)))). }
destruct(YeV s ev rec(proj1(proj1 I)))as(sp&_&Bound&Cap).
assert(Preserve:forall x,w2n rec<=w2n x ->memory e x=memory s x).
{ intros x H;change(w2n Yz)with scratchStart in Hi;rewrite(f_equal memory E:memory e=memory v),Hi,(f_equal memory B:memory c=memory b),
High,(f_equal memory A:memory a=memory s);[reflexivity|lia|lia]. }
assert(Ie:qbb o ev rec e).
{ refine(YBZ o s e ev rec Fe Gap _ Preserve(proj1 I)(proj2 I)).
+intros key In.
rewrite(f_equal globals E:globals e=globals v),
(Yghr c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In),
(f_equal globals B:globals c=globals b),
(Yghr a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In),
(f_equal globals A:globals a=globals s);reflexivity.
}
split.
- exact(YgV o f z ev rec F(Yi43 input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie)).
- rewrite(f_equal(fun state=>Yj state ev 112)F:Yj z ev 112=Yj f ev 112).
refine(Yi4N(Some s)input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie _).
refine(Yi4L(Some s)s e ev Fe eq_refl _).
intros x H;apply Preserve;lia.
Qed.
End QIG.

Module QcLV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBd QkY QT QU Qjs QJ Qac QN QEC QbDM Qay QcK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QFn Qe8 QIm QyR Qag QQ Qaa.

Lemma Yi4S(s t:S)err:
code s=Yi ->evaluate(Yh guestFn_start_child,s)=(Some(Exception evm_tag err),t) ->
exists z,reached(Yh guestFn_start_child)s Yge(Yju s) /\
evaluate(Yge,Yju s)=(None,z) /\Yy t=Yy z.
Proof.
intros C Run;rewrite start_child_exn_shape in Run|-*.
destruct(Yd7x true _ _ _ _ _ _ err Run)as(v&u& [= <-] &B& ->).
lazymatch type of B with evaluate(?q,_) =_=>change(evaluate(q,Yju s)=(Some(Exception evm_tag err),u))in B end.
destruct(YFx Yge _(Yju s)u err C ltac:(vm_compute;reflexivity)B)as(z&Pre&Tail).
exists z;split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
split;[exact Pre|].
destruct(YJA _ _ _ _ _ Tail)as[(r&_&Guard)|(v&Guard&Rest)].
- destruct(YdJp _ _ _ _ _ _ Guard)as(M&G);exact(f_equal2 pair M G).
- exfalso;pose proof(evaluate_code_invariant _ _ _ _ Guard)as Cv.
rewrite(evaluate_code_invariant _ _ _ _ Pre)in Cv;change(code v=code s)in Cv;rewrite C in Cv.
destruct(YFx panLang.Skip _ v u err Cv eq_refl Rest)as(w&Skip&Start).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YFx YdJo _ v u err Cv ltac:(vm_compute;reflexivity)Start)as(y&Open&After).
exact(YdBn y u err(eq_trans(evaluate_code_invariant _ _ _ _ Open)Cv)After).
Qed.
End QcLV.

Module QcLW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhh Qbeg QkY QY QT QU QIG QcLV QyR Qan QaJ Qap Qaj Qkb Qsu QQ Qe8 QFn Qab Qai QJ Qac Qag Qaa QN QdF QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yi4T(s:S):=
exists bs pl rows n bo arr tx log builder msg fence first m ca,
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "cm")m/\
Yj s m 32=panSem.Word ca/\Ycb s bs tx msg fence first ca.

Definition Yi4U(s:S)msg:=
exists bs pl rows n bo arr tx log builder fence first m ca,
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "cm")m/\
Yj s m 32=panSem.Word ca/\Ycb s bs tx msg fence first ca.

Lemma Yi4V msg(s t:S)err:
code s=Yi ->Yi4U s msg ->evaluate(YhO,s)=(Some(Exception evm_tag err),t) ->
exists en z,(Yi4U en msg/\Ya en(strlit "kind")(n2w 2) /\
FLOOKUP(locals en)(strlit "cm")=FLOOKUP(locals s)(strlit "cm")) /\reached YhO s Yge en/\Yl en=Yl s/\
evaluate(Yge,en)=(None,z) /\Yy t=Yy z.
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&T&J&Floor&Cm&Cell&K)Run;unfold YhO in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,_))as[[r|]last]eqn:Body;[destruct r|];try discriminate Run.
1:destruct(negb _)in Run;discriminate Run.
injection Run as -> -> <-.
assert(At:reached YhO s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=rt)];exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]. }
change(extra.OPT_MMAP(eval s)Qbeg.create_args=Some vs)in A.
cbn[Qbeg.create_args extra.OPT_MMAP eval]in A;rewrite Cm in A.
destruct(FLOOKUP(locals s)(strlit "child_mark"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "child_mem_mark"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
destruct(Yi4S(set_locals ls(dec_clock s))last err C Body)as(z&R&Pre&Data).
exists(Yju(set_locals ls(dec_clock s))),z.
split.
{ subst ls;split;[|split;[reflexivity|rewrite Cm;reflexivity]];exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca.
lazymatch goal with|-Ybu ?en _ _ _ _ _ _ _ _ _ _ _ _/\ _=>destruct(Ynz s en bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts&Ks)end.
exact(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell Ks))))). }
exact(conj(Yn _ _ _ _ _ _ At R)(conj eq_refl(conj Pre Data))).
Qed.

Lemma Yi4W(s t:S)err:
code s=Yi ->Yi4T s ->evaluate(YhO,s)=(Some(Exception evm_tag err),t) ->
exists en z,Yi4Q en/\reached YhO s Yge en/\Yl en=Yl s/\
evaluate(Yge,en)=(None,z) /\Yy t=Yy z.
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&msg&Seed)Run.
assert(At:Yi4U s msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder;exact Seed).
destruct(Yi4V msg s t err C At Run)as(en&z& ((b&p&rs&ct&out&ar&tr&l&build&fence&first&m&ca&T&J&Floor&Cm&Cell&K) &Kind&_) &Rest).
exists en,z;split;[|exact Rest].
exists b,p,rs,ct,out,ar,tr,l,build,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))).
Qed.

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
Lemma Yi4X input ctxt s0 k lower(a u w last o:S)ev rec ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->
Yi4T w ->qbb o ev rec w ->
evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last/\Yj last ev 112=Yj w ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(Yi4W w last ex(proj1 Mw)Seed Run)as(s&z&Ready&At&Frame&Pre&Data).
destruct(Yi4R input ctxt s0 k lower a u s z o ev rec D U P Root
(Yn _ _ _ _ _ _ Rd At)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw At)
Ready(YgV o w s ev rec Frame I)Pre)as(Q&Slot).
split;[exact(Ypa o z last ev rec Data Q)|].
unfold Yj in Slot|-*;rewrite(f_equal fst Data:memory last=memory z),Slot,(f_equal memory Frame:memory s=memory w);reflexivity.
Qed.

Lemma Yi4Y input ctxt s0 k lower(a u w last o:S)ev rec ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->
Yi4T w ->qbb o ev rec w ->
evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
exact(proj1(Yi4X input ctxt s0 k lower a u w last o ev rec ex
D U P Root Rd DRun Cut Fe Gap Seed I Run)).
Qed.
End QcLW.

Module QcLX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXE QcC1 QcBo Qc2u Qdw Qb5 QbWY Qde QT QU Qcc Qau QIZ Qaj QbPM QNh Qcn QQ Qab QJ Qaa QN QG QcHF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import panLang.
 
Theorem Yi4Z input ctxt s0 k b t bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start YaV b ->
evaluate(Yj2,b)=(None,t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->
Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbP b bo arr pl rows n bs cell ->
YbP t bo arr pl rows n bs cell.
Proof.
intros D start Checked Rb Run Ws Pl Low Cat.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(YgW start M(Yae _ _ _ D)(YgY _(proj1 M)Checked))as[U P].
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
rewrite(proj2 beacon_call_shape)in Run.
destruct(YZy b t YkN(proj1 Mb)Run)as(ls&rv&z&Body& -> &Rs&Entry).
set(sys:=set_locals ls(dec_clock b))in*.
assert(Site:reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply Yn;[|exact Rs].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ Rb Site)as Root.
destruct(Yg3v input ctxt s0 k b sys D Rb Site U P)
as(_&_&_&_&_&_&ws&Wh&_&Sw&_).
rewrite Ws in Wh;injection Wh as<-.
destruct(YW1 start b 0 M(Yae _ _ _ D)U P Rb(N.le_0_l _))as(before&Rbefore&ToB&BeB&_).
destruct(YXh input ctxt s0 k 0 D U P before Rbefore(N.le_0_l _))as(be&hp&Be&_).
rewrite Be in BeB.
pose proof(YhTB input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB)as Room.
pose proof(YgQn YkN sys input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB Entry Root)as Band.
destruct(Yhi0 input ctxt s0 k b sys z 0 bs pl rows n bo arr cell(be+n2w 32)%w rv
D Rb Pl Entry Root U P(N.le_0_l _)Body Cat Sw Low Band Room
(fun j=>Yhhg YkN sys j input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB Entry Root))
as(Early&Join&_).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(YyP b sys bo arr pl rows n bs cell Mb eq_refl Cat)as C.
destruct(YhWO input ctxt s0 k b sys z rv 0 bs pl rows n bo arr cell D Rb Pl Root Body(N.le_0_l _)U P Low Early Join C)as(Final&_).
exact(YyP z(set_locals(locals b)z)bo arr pl rows n bs cell
(YQ _ _ _ _ Body Ms)eq_refl Final).
Qed.
End QcLX.

Module QcLY.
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
Import Qbg QD6 Qhh Qb6 QbhE QYi QT QU Qan Qaj QgL Quo QQ QbT Qbm Qab Qai QJ Qac Qaa QN QG Qaz QcLJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Import alignment.

Theorem Yi4a input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
w2n YG<=w2n bs ->w2n bs<=w2n(YE bs) ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ycb en bs tx msg fence first key ->Ya en(strlit "addr")key ->
YdR z bs pl rows n bo arr tx log builder msg fence first/\
Yb6 en z bs tx msg fence first/\
(forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
Proof.
intros D start At0 U P Run Low Floor Order Ix Created Ka.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.

lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Out.
assert(Ez:Yl z=Yl last)by(rewrite<-Out;reflexivity).
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.

pose proof(Yn _ _ _ _ _ _ At0 At)as Site.
pose proof(Yfo en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 en x bs tx msg fence first key(Ya1 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(Yk3 x bs tx msg fence first key Cx(proj2(proj2 Index)))as(Tx&Bl).
assert(Arg:Ya x(strlit "addr")key)by reflexivity.
pose proof(Ygp4 input ctxt s0 k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D Site U P ltac:(lia)Floor Order Index Tx Bl Arg B)as Post.
pose proof(YgaM input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D Site U P B ltac:(lia)Floor key Tx Bl Arg(proj1 Index))as Pass.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split;[apply(Yfo last z _ _ _ _ _ _ _ _ _ _ _ _ Ez);exact(Yim y last _ _ _ _ _ _ _ _ _ _ _ _ Post Data Dom Byte)|].
split.
- intros X R.
pose proof(Pass X(Ya1 en x _ _ _ _ _ eq_refl X R))as Ry.
exact(Ya1 last z _ _ _ _ _ Ez X(YR3 y last bs tx msg fence first X Ry Data Dom Byte)).
- intros sp Sp.
rewrite(f_equal globals Ez:globals z=globals last),(f_equal snd Data:globals last=globals y).
exact(Yi3r x y sp _ Me Sp B).
Qed.
End QcLY.

Module QcLZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QQl Qcw QT Qah QaT Qa9 Qj0 Qbk QcB Qdv Qaf QJ Qjb QN QG Qnd Qh8.

Open Scope N_scope.

Local Fixpoint preceding_calls(p:prog 64):list funname:=
if Yd3 p then[]else
match p with
|Seq a b|If _ a b=>preceding_calls a++preceding_calls b
|While _ b|Dec _ _ _ b=>preceding_calls b
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b
|Call _ f _=>[f]
|_=>[]
end.

Local Fixpoint preceding_functions fuel seen pending:=
match fuel,pending with
|S k,f::tail=>
if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(YcLo f)++tail)
|_,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000[](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition witness_read_suffix(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.

Local Example witness_after_initialization:
forallb(cut_entry Yd3 witness_read_suffix before_name)(functions guestAst)=true/\
Ye7 Yd3 witness_read_suffix before_name QG.entry_call=true/\
Ye7 Yd3 witness_read_suffix before_name(Yh guestFn_ws_storage_root_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example nibble_stable:keeps_key YaH YsP Yem=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque functions keeps_key Qah.entry_ok forallb.

Theorem Yi4b input ctxt initial k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_ws_storage_root_of)s ->
Ycvd s YaH 64.
Proof.
intros D start Visit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct witness_after_initialization as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q&st&K&Before&After).
pose proof(Yc5 Yd3 _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycww input ctxt initial k st D Before)as(bs&ptr&B&P&Fit).
pose proof(YP _ _ C _ _ Before)as Code.
exists bs,ptr;split;[|split;[|exact Fit]].
- rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Code
(proj2 block_pointer_after_init)After));exact B.
- rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _ Code nibble_stable After));exact P.
Qed.
End QcLZ.

Module QcLa.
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
Import QbK Qbby Qbbz Qcv QT Qa3 Qau QQ4 Qan Qdo Qaj Qdy QfQ QQ QcB Qab Qai Qg7 Qaf Qao QJ Qcq QJ8 QN QG Qb3M Qad Qae.

Import Qbc0 QcLZ Qbc4 Qbbp Qb9E Qb9J Qnw QaI QbNG QFs Qsu Qkb QkE Qaa Qac Qap Qsz QU QbT Qgr Qbw QQl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Theorem Yi4c input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
qbb o ev rec s ->qbb o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgbW _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(YgV o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycl s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf5z x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G&hp&H&Fit).
pose proof(YgV o s x ev rec Ex I)as Ix.
destruct(YeV x ev rec(proj1(proj1 Ix)))as(sp&Sp&Floor&Cap).
assert(Iy:qbb o ev rec y).
{ refine(YBZ o x y ev rec Fr Gap _ _(proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold YwR,frame_keys in*;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(Yf5U x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yz)with scratchStart;lia. }
pose proof(YgV o y a ev rec Ea Iy)as Ia.
apply(YgV o b t ev rec Et).
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4b input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YwR ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold YwR;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
refine(YBZ o a b ev rec Fr Gap _ _(proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name YgbM \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold YgbM;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbG _ _(@YmP _ name)root_read(All name InK)a b _(proj1 Ma)Read).
+rewrite Spa;exact(YgbL a b sp q Ma Spa Read).
- intros addr Hi;refine(YgbD input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yz)with scratchStart in Lim;lia.
Qed.
End QcLa.

Module QcLb.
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
Import QbJ QCx QbZW Q06 Qbbn Q0S QbbS Qbbg Qx2 Qar QT QU Qau Qan Qap Qaj QaC QQ Qa8 Qc5 Qab Qai QOh QJ Qag Qfd Qaa QmS QaR QN QkE Qqd QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import Qbba QaI Qgr Qnx QRD Qd5 Qme QbT.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqn Ygf panLang.Skip).

Local Example optional_decl:
FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem Yi4d input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->w2n YG<=w2n bs ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
Ye2 en tx 8 20 target ->Ye2 en bs 72 20 target ->
Ya en(strlit "addr")target ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->
Yam z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Root U P Time Sponge RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root(Yh guestFn_get_account)en)as Visit.
destruct(Yd9N input ctxt s0 k en z ret D Root Run)as(args&ls0&result&y&A0&L0&Get0&HighK).
rewrite YvS in Visit,Run,Root.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yd1 _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).

assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc5.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).

pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
pose proof(proj1(YgaK input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Root ReadSite)U P Get0 ltac:(lia)Sponge target
(YnC en e _ _ _ _ eq_refl Tk)
(YnC en e _ _ _ _ eq_refl Bk)K
(Ycl en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)))as Ry.
destruct Ry as(hp&old&fresh&warm&L).
pose proof L as(Ptr&Align&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(Ygap start en y(set_var(strlit "a")result(set_locals(locals en)y))last z _ hp ret
M0(Qau.Yae _ _ _ D)Root Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop&Out).
exists stop,old,fresh,warm.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(YqN y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L
(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out)
(G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_).
intros a Cell.
exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Sponge
(YHS y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ys0 y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End QcLb.

Module QcLc.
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
Import Qjl Qeb QbJ QaB QT QU Qnk Qap QSs QbEX QFs Qbr Qaj QbNG QVe Qsu QpW QQ QbT Qbm Q9Q QMe Qc5 Qab Qai Qaf Qao QOh QJ Qgr Qac Qbo QgB Qnx Qaa QaI QN QkE Qqd Qnw QG QaQ Qam QaiZ Qaj3.

Import QcLK QVg Qsz Q8J Qkb QaJ Qa2 QhT QaU Qbw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QcLL QcLa QcLb Qbbp Qe8 Qfd QbT Qgr Qaa Qnx Qan QaI QU Qsu.
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.


Definition deploy_seed(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,
w2n YG<=w2n bs/\
Yam en bs pl rows n bo arr tx log builder msg fence first/\
Ye2 en tx 8 20 target/\Ye2 en bs 72 20 target/\
Ya en(strlit "addr")target.

Theorem Yi4e input ctxt s0 k(en z o:S)ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YH ev ->w2n rec+104<=w2n ev ->deploy_seed en ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start Visit U P Run Low Fr Gap
(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Sponge&RM&Tk&Bk&Addr)I.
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
pose proof(Ycl en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(YnC en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Yi4d input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target
D Root U P ltac:(lia)Sponge Re Te(YnC en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(YeV en ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
pose proof(Yi3f input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(YgV o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
apply(YgV o last z ev rec Frame).
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(Yi4c input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key
(Ycl mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(YgV o mid x ev rec eq_refl Im)).
Qed.

Lemma Yi4f input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "account_deployable")args ->
YSV(before_mark mark body)h(strlit "account_deployable")deploy_seed ->
Yhx(before_mark mark body)h(qbb o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4e input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(Ypa o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QcLc.

Module QcLd.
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
Import QcLJ Qkh Qbg QT QxD Qr4 QU Qnk QaJ Qap QbEX QFs QrR Qbr Qaj QbNG QVe Qkb Qsu QpW Qsz QQ QbT Qbm Qab Qai Qao QJ Qbw Qaa QXy QaI QN Qb9L QkE QG Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.


Import QcLK QVg QhT Qa2 QcLL QcLc Qan QbZW QaR QgL Qnx.
Import alignment.
Theorem Yi4g input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YH ev ->w2n rec+104<=w2n ev ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
forall key,YGd true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.

pose proof(YQ2 en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi3r x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yi3e input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Y5r en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Y5r en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Y5r en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Y5r en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
exact(Ypa o last _ ev rec eq_refl(YBZ o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma Yi4h input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
YSV(before_mark mark body)h(strlit "is_account_alive")Y5T ->
Yhx(before_mark mark body)h(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypa o x _ ev rec eq_refl Ix).
destruct(YeV _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi4g input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.


Definition Yi4i(s:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first addr owns,
w2n YG<=w2n bs/\YdR s bs pl rows n bo arr tx log builder msg fence first/\
Y7 s bs tx msg fence first owns/\owns addr 24/\aligned 3 addr/\Ya s(strlit "addr")addr.

Lemma Yi4j s:Yi4i s ->deploy_seed s.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&owns&Floor& (RM&Cache&Read) &Own&Room&Al&Addr).
destruct(YT4 s bs tx msg fence first addr(ex_intro _ owns(conj Own Room))Al Read)as(Tk&Bk).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj Floor(conj RM(conj Tk(conj Bk Addr)))).
Qed.

Lemma Yi4k s:deploy_seed s ->Y5T s.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&_&RM&Tk&_&Addr).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj RM(conj(or_intror Tk)Addr)).
Qed.
End QcLd.

Module QcLe.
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
Import QaA Qhh Qb8m Qb8D QbN1 Qbd QRS Qadb QcF QY QT QU QrX QpK QQ Q1O Qb9 Qadc QFp QVm Qoh QIw Qb8A Qbj QaI QaR QN Qaq Qas Qnw QaQ Qad Qbt QaW Qcp.
Open Scope N_scope.

Local Abbreviation setter:= (Yh guestFn_htab_set).

Local Opaque evaluate Yi guestAst.

 
Lemma Yi4l {F}(x:state 64 F)bs tx msg fence first ca hp row:
let spec:=Build_record_table 152 20 24 4 in
Ycb x bs tx msg fence first ca ->
Yj x msg 152=panSem.Word(Yx row) ->
Yo x hp ->Ybe x hp row ->YII hp row ca.
Proof.
intros spec(Al&_&owns& (top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&T&Group&_&Bounds) &Own)
Slot H Ready.
pose proof(Yc0 x hp top H Ptr)as Eq;subst top.
destruct(Ybl x msg message_access_rows warm spec T(or_introl eq_refl))as(pre&actual&post&Ord& (Field&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R&Apart).
assert(Eq:row=actual)by(apply(Ya7 x hp hp row actual Ready R);
pose proof(proj2 Field)as B;change(Yj x msg 152=panSem.Word(Yx actual))in B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_&_&End).
change(Yau row=20)in Bytes.
refine(YeeG hp row ca 3 Al ltac:(lia)End _).
intros b len c n[-> ->]Seg;exact(Apart ca 24 c n Own Seg).
Qed.
Theorem Yi4m {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->Y7 s bs tx msg fence first owns ->
warm_binding s msg r ->YaP s hp r ->Yo s hp ->
YII hp r key ->
Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
Yf4L s t tx hp/\exists top,Yo t top/\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M(h0&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
Slot Row H Q ArgD Key Val Run.
pose proof(Yc0 s hp h0 H Ptr)as E;subst h0.
destruct(YfyH s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybl s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya7 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(Ykj s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run)as Keep.
assert(Mutable:Yf4L s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(YWa off I)as(specQ&InSpec&Mut&E);subst off.
destruct(Ybl s tx tx_rows fresh specQ Tx InSpec)as(preR&row&postR&Parts& (Sq&_)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(Ya7 s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:Yx r<>Yx q)by(intro Bad;exact(Yf2T(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(proj1(Yfg _ _)Peer b len Seg)Cell). }
rewrite Eq in Gr,ND.
destruct(YoS s t hp ret M H A Max Run)as(_&top&P&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Next:exists arrays,YcY t top owns(front++YdA r arrays::post) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ destruct(YeKh s t hp r key value ret Row H A Max Q M ArgD Key Val Run)
as[Same|(ns&ord&stop&Ps&_&Grown)].
- exists(table_arrays_at r);replace(YdA r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(YqI _ _ _ _ Same(proj1 Span))as New.
exact(YdFn s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(Yc0 t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(YdFp s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays&Group&W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(YBU s t ret M Run)as Gl.
exists top,old,fresh,(pre++YdA r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YTY t msg _ pre r post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*
replace((old++fresh)++(pre++YdA r arrays::post))with(front++YdA r arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QcLe.

Module QcLf.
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
Import QVB QaA QaB QUv Qhh Qb6 Qfn QY QT QU QcLe Qly Qap QgL QaH Quo QQ QgD QR1 Qbn Qac Qbo QaR QN Qas Qaz QaQ Qc0 QhR Qad Qcp Q63 QWc QkP Qef.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma Yi4n {F}(s t:state 64 F)child tab key:
mapped s ->Ya s(strlit "contract_address")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->evaluate(YtF,s)=(None,t) ->
exists setter_entry fin rv,
Yl setter_entry=Yl s/\Yl t=Yl fin/\locals t=locals s/\
Ya setter_entry(strlit "t")tab/\Ya setter_entry(strlit "key")key/\
Ya setter_entry(strlit "value")(n2w 1) /\
evaluate(Yh guestFn_htab_set,setter_entry)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev(D&Slot)Run.
destruct(Yc1 s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaD warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yl z=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(panSem.code entry)with(panSem.code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in*end.
exists setter_entry,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.

Theorem Y6S {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:
mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Yj s msg 152 ->YjK s msg 152 ->
Ya s(strlit "contract_address")ca ->Ycb s bs tx msg fence first ca ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YtF,s)=(None,t) ->
locals t=locals s/\Ycb t bs tx msg fence first ca/\
YdR t bs pl rows n bo arr tx log builder msg fence first/\
YeP s t bs tx msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&_).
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
assert(Pass:YeP s t bs tx msg fence first).
{ intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yid en bs tx msg fence first O X Rm
(Ya1 s en _ _ _ _ _ Entry X Old))as Joined.
exists Both;split;[|intros;now right].
refine(Yg7 fin t bs tx msg fence first Both Exit _).
refine(proj1(Yi4m en fin bs tx msg fence first r hp ca(n2w 1)rv Both _ _ _
Me Joined(or_introl SlotE)Re H Query Tab Key V SetCall)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
split;[exact Names|split;[exact(YRA s t bs tx msg fence first ca Pass Created)|]].
split;[|exact Pass].
destruct(Pass O(proj1 I))as(Y&Rt&Inc).
refine(Yfo fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit(conj _(conj _ _))).
+exact(Yej fin bs tx msg fence first O Y
(Yg7 t fin bs tx msg fence first Y(eq_sym Exit)Rt)Inc).
+exact(Ydbl en fin bs pl rows n bo arr tx log builder msg fence first
(YE bs)warm_fields(Build_record_table 152 20 24 4) (Yx r)ca(n2w 1)rv
Rm Cache(or_introl eq_refl)eq_refl SlotE Me Tab Key V SetCall).
+exact(Ydej en fin bs pl rows n bo arr tx log builder msg fence first
(Yx r)ca(n2w 1)rv Rm Idx SlotE Me Tab Key V SetCall).
Qed.
End QcLf.

Module QcLg.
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
Import QYQ QaA QbJ QaB QY QT QU Qke QcA Qap Qbr QbNG Qkb Qsu Qsz QQ Qbn QjV Qao Qac Qbz QhT Qbo QzR Qjh QaI QN QkE Qas Qa2 QaQ Qc0 QhR Qad Qbt Q63 Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

 
Theorem Yi4o {F}(s t o:state 64 F)ev rec r hp addr ret:
YH ev ->w2n rec+104<=w2n ev ->w2n Yz<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yx r) ->
Ybe s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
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
pose proof(YK2 en fin hp r addr(n2w 1)rv(YCO s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YV4 en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YBZ o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf&Pf).
exact(YgV o fin t ev rec FrT(conj Bf Pf)).
Qed.

Definition Yi4p(s:S)ev:=exists hp r,
Yj s ev 168=Word(Yx r) /\ Ybe s hp r/\
Yo s hp/\ w2n hp<=w2n Yz.

Lemma Yi4q(s:S)ev bs pl rows n bo arr tx log builder msg fence first:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 168=Yj s msg 152 ->Yi4p s ev.
Proof.
intros(hp&old&fresh&warm&Hp&_&Lim&_&_&_&_&_&_&_&_&_&Warm&Group&_)Link.
destruct(Ybl s msg message_access_rows warm(Build_record_table 152 20 24 4)
Warm(or_introl eq_refl))as(pre&r&post& -> & (_&Cell) &_).
exists hp,r;split;[rewrite Link;exact Cell|].
split;[|exact(conj Hp Lim)].
refine(proj1(proj1 Group r _));apply in_or_app;right;apply in_or_app;right;now left.
Qed.

Definition YVz:=match before_mark gc_m2 YgH with Seq _ b=>b|_=>panLang.Skip end.

Lemma Yi4r(s o:S)ev rec site args:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi4p s ev ->
YN site(strlit "warm_address")args ->
Yhx(before_mark gc_m2 YgH)s(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap(hp&row&Cell&Ready&Hp&Lim)Here x p ls rt r z Route Ix Enter Body Fl.
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address")
[Var Local(strlit "contract_address")])YVz)s site x)in Route.
assert(E:x=s).
{ destruct(YeD _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeQF _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1(proj1 Ix))as Ex.
destruct(YeV s ev rec Ex)as(sp&_&Low&High).
assert(HL:w2n Yz<=w2n rec)by(change(w2n Yz)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi4o en z o ev rec row hp addr rv Fe Gap HL M(proj1(proj1 Ex))Cell
(YCO s en hp row eq_refl Ready)Hp Lim Addr(Ypa o s en ev rec eq_refl Ix)Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y18 en z ex(proj1 M)Body).
Qed.
End QcLg.

Module QcLh.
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
Import QbJ QUv Qhh Qb6 QY QT QU Qke QcLd QcLL QcLf QcLg Qly Qan QcA Qap Qbr QaF QgL Quo Qsz QQ Qab QVg Qbn QjV QJ Qac Qbz Qjh QN Qa2 Qaz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import Qa8 Qef.
Definition Yi4s(s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,
YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 168=Yj s msg 152/\YjK s msg 152/\
Ya s(strlit "contract_address")ca/\Ycb s bs tx msg fence first ca/\
YdR s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yaj bs tx/\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender.

Definition Yi4t(t:S):=exists bs pl rows n bo arr tx log builder msg fence first ca,
w2n YG<=w2n bs/\YdR t bs pl rows n bo arr tx log builder msg fence first/\
Ycb t bs tx msg fence first ca/\Ya t(strlit "contract_address")ca/\
w2n bs<=w2n(YE bs) /\exists ev,YH ev/\YF t ev.

Lemma Yi4u(s t:S)ev:mapped s ->Yi4s s ev ->
evaluate(YtF,s)=(None,t) ->Yi4t t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&
Fr&Ev&Link&Tr&K&Key&I&Floor&Order&_)Run.
destruct(Y6S s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names&KeyT&It&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj It(conj KeyT(conj _(conj _ _)))));[unfold Ya;rewrite Names;exact K|pose proof(proj1 Order);lia|].
exists ev;split;[exact Fr|].
destruct(Yi4n s t ev(Yaa(memory s)ev 168)ca M K Ev
(conj(Ycf s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Run)
as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals t=globals fin),
(YV4 en fin _(proj1 Me)Call _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
Qed.

Lemma Yi4v(s:S)f p ls rt expected:
mapped s ->Yi4t s ->
FLOOKUP Yi f=Some([(strlit "addr",One)],(expected,One)) ->
QJ.entry_call s f QUv.YnO p ls rt ->
Yi4i(set_locals ls(dec_clock s)).
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&
Floor&Ix&Created&K&_)Fn(vs&Args&Look&_).
rewrite(proj1 M)in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr&_).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s)).
destruct(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)
as(Al&_&X&R&Own).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,X.
exact(conj Floor(conj(Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(conj R(conj Own(conj Al Addr))))).
Qed.

Definition Yi4w:=match YVz with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.

Lemma Yi4x(s:S)ev:
mapped s ->Yi4s s ev ->
YSV(before_mark gc_m2 YgH)s(strlit "is_account_alive")Y5T.
Proof.
intros M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(u&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)u site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&z&_&_&_&_&Rest)].
+pose proof(proj2 Here)as Eq;subst args.
apply Yi4k;apply Yi4j.
exact(Yi4v u(strlit "is_account_alive")p ls rt(Yh guestFn_is_account_alive)Mx(Yi4u s u ev M Seed Warm)
ltac:(vm_compute;reflexivity)Enter).
+exfalso;exact(YgA _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
Qed.
End QcLh.

Module QcLi.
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
Import Qaz QT QN QQ Qap QaI Qav Qae QrR Qr4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QVe Qkb QbNG QFs Qa3 Qkw Qaj5 QkE Qkh QxD.

Import SourceSemantics.
Import QcL7 Qsu Qsz QG Qai Qan QeI Qa8 QU Qaj Qab Qaa QJ QjA Qac Qgr Qjl QbT QbXc Qam QbHN QgB QG8.


Import Qpa QbNE Qb8 Qbz QZ QcA QY Qmc Qly Qas QiE Qb8R QgL.

Lemma Yi4y {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
YfR s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YjK s msg 152/\YjK s msg 160.
Proof.
intros(_&_&_& (L&H) &a&b&RM& (floor&Rows) &_).
split;intros hp Ptr;
destruct(YxN s bs tx hp msg fence first _ ev floor a b RM Ptr Rows L H)
as(A&B&_&_&Ra&Rb&_).
- exists a;split;[rewrite A,L;apply Ybp|exact Ra].
- exists b;split;[rewrite B,H;apply Ybp|exact Rb].
Qed.

Lemma Yi4z {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
YH ev ->w2n rec<=w2n ev ->
YfR s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
Y8 t ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
(forall off,off=152 \/off=160 ->Yj t msg off=Yj s msg off) ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
YbT t msg 152 ->YbT t msg 160 ->
YfR t ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fe Gap(_& (fp&sp&Fp&Sp&Bound) &St& (L&H) &_)Arena Keys Hi Slots RM W1 W2.
assert(Links:Ybg t ev msg).
{ pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
unfold Ybg,Yaa in*;unfold Yj in Slots.
split;rewrite Hi by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);
rewrite Slots by auto;assumption. }
split;[exact Arena|split].
- exists fp,sp;rewrite !Keys by(cbn;tauto);auto.
- exact(conj(Yfyj s t ev rec(w2n rec)Fe Gap Keys Hi St)
(conj Links(Yf8A t ev bs pl rows n bo arr tx log builder msg fence first RM Fe Links W1 W2))).
Qed.
End QcLi.

Module QcLj.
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
Import Qaz QT QN QQ Qap QaI Qav Qae QrR Qr4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QVe Qkb QbNG QFs Qa3 Qkw Qaj5 QkE Qkh QxD.

Import SourceSemantics.
Import QcL7 Qsu Qsz QG Qai Qan QeI Qa8 QU Qaj Qab Qaa QJ QjA Qac Qgr Qjl QbT QbXc Qam QbHN QgB QG8.


Import Qpa QbNE Qb8 Qbz QZ QcA QY Qmc Qly Qas QiE Qb8R QgL.


Import QcLi QajA QbGK QXy Qaj0.

Local Abbreviation gc:=(Yh guestFn_get_code).

Theorem Yi50 input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ev rec ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start gc en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(gc,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YH ev ->w2n rec<=w2n ev ->Yaj bs tx ->
YfR en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YE bs)) ->
YfR z ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap(Lo&Hi)Live(RM&Cache&Ix)Sk.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Men.
pose proof Live as(Arena& (fp&sp&Fp&Sp&_&SpRec) &_&Links&a&b&_& (floor&Rows) &_).
pose proof Arena as(hp&f&top& (_&_&Top) &_&_&Bot&Bound&_).
rewrite Sp in Top;injection Top as<-.
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory en addr).
{ intros q H;apply(Yddm en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run).
change(scratchStart<=w2n q);lia. }
assert(Slots:forall off,off=152 \/off=160 ->Yj z msg off=Yj en msg off).
{ pose proof RM as(h&old&fresh&warm&_&_&Limit&_&_&Fence&End&First&_).
intros off I;unfold Yj;apply(Yfed en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run);
rewrite Yq by(change(dimword 64)with 18446744073709551616;change(w2n Yz)with 2952790016 in Limit;lia);lia. }
destruct(Yde4 en z bs pl rows n bo arr tx log builder msg fence first ret floor ev a b
Men RM Sk Lo Hi Fe Rows Links Run)as(next&A&B&_&_&Ra&Rb&_).
pose proof(proj1(Ydbw en z bs pl rows n bo arr tx log builder msg fence first ret RM Cache Lo Hi Men Sk Run))as Rz.
refine(Yi4z en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live
(YgBS input ctxt s0 k lower en z gc _ D U P At Yi3C Yi3D Run Logic.I Low Arena)
(Yi3A en z _(proj1 Men)Run)High Slots Rz _ _).
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
- exists next,a;split;[|exact Ra].
rewrite Slots by auto;rewrite A,Ybp,<- (proj1 Links);unfold Yaa;rewrite High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
- pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
exists next,b;split;[|exact Rb].
rewrite Slots by auto;rewrite B,Ybp,<- (proj2 Links);unfold Yaa;rewrite High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.
End QcLj.

Module QcLk.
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
Import Qaz QT QN QQ Qap QaI Qav Qae QrR Qr4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QVe Qkb QbNG QFs Qa3 Qkw Qaj5 QkE Qkh QxD.

Import SourceSemantics.
Import QcL7 Qsu Qsz QG Qai Qan QeI Qa8 QU Qaj Qab Qaa QJ QjA Qac Qgr Qjl QbT QbXc Qam QbHN QgB QG8.


Import Qpa QbNE Qb8 Qbz QZ QcA QY Qmc Qly Qas QiE Qb8R QgL.


Import QcLi Qbqi QSs QbqM Qad.
Local Abbreviation ga:=(Yh guestFn_get_account).

Theorem Yi51 input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ev rec ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start ga en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(ga,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YH ev ->w2n rec<=w2n ev ->w2n YG<=w2n bs ->
YfR en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")key ->w2n Yz<=w2n key ->w2n key+20<=dimword 64 ->
YfR z ev rec ev bs pl rows n bo arr tx log builder msg fence first/\
YdR z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap Floor Live(RM&Cache&Ix)Ka HighKey Fit.
pose proof Live as(Arena& (fp&sp&Fp&Sp&_&SpRec) &_).
pose proof Arena as(hp&f&top& (_&_&Top) &_&_&Lo&Bound&_).
rewrite Sp in Top;injection Top as<-.
assert(SpLo:scratchStart<=w2n sp)by lia.
pose proof(YfZ en bs tx key Ix(or_introl(conj HighKey Fit)))as(Kp&_).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)
by(intros a A;exact(Y2W input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YsV en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(YsV en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(YsV en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(YsV en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKC en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }

assert(Pin:Yog en en bs tx msg).
{ split;[exact(conj Cache(conj Ix(Yi4y en ev rec bs pl rows n bo arr tx log builder msg fence first Live)))|auto]. }
destruct(Yh6e en input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first ret
D At U P RM Ka(or_introl(or_intror(conj HighKey Fit)))Floor Run Low Pin)as(Rz& (Cz&Iz&A&B) &Slots).
split;[|exact(conj Rz(conj Cz Iz))].
refine(Yi4z en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live
(YgBS input ctxt s0 k lower en z ga _ D U P At YgBQ YgBR Run Logic.I Low Arena)
Gk High Slots Rz _ _).
all:destruct Rz as(h&old&fresh&warm&Ptr&_);exists h;auto.
Qed.
End QcLk.

Module QcLl.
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
Import Qaz QT QN QQ Qap QaI Qav Qae QrR Qr4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QVe Qkb QbNG QFs Qa3 Qkw Qaj5 QkE Qkh QxD.

Import SourceSemantics.
Import QcL7 Qsu Qsz QG Qai Qan QeI Qa8 QU QgL Qaj Qab Qaa QJ QjA Qac Qgr Qjl QbT QbXc Qam QbHN QgB QG8.


Import QcLj QcLk Quo Qpa Qag.
Theorem Yi52 input ctxt s0 k ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
YH ev ->w2n rec<=w2n ev ->YfR ex ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdR ex bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
YfR ef ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Fe Gap Ix Ready Order Addr High Fit Run.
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

let T:=constr:(fun u:state 64 HostMemory.HostMemory=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first)in
assert(Same:forall x y,Yl y=Yl x ->T x ->T y)
by(intros x y E;exact(YnL x y ev rec ev bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))).
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(Yi51 input ctxt s0 k en z ev rec v1 lower bs pl rows n bo arr tx log builder msg fence first target
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Fe Gap Sponge(Same ex en eq_refl Ix)
(Yfo ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)eq_refl High Fit)as(Iz&Rz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Same last1 ef Ft1).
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

pose proof(Yfo z en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as Ready2.
pose proof(proj1 Ready2)as RM2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.


pose proof(Ya6 _ _ _ _ _ _ _ _ In2 Run0 Body2)as Tz2.
pose proof(Yi50 input ctxt s0 k en2 z2 ev rec v2 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In2)U P Body2 ltac:(lia)Fe Gap Order(Same z en2 eq_refl Iz)Ready2 Sk)as Iz2.
apply(Same last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
exact(Same u2 last2(YjD _ _ _ _ Tail2)(Same z2 u2 eq_refl Iz2)).
Qed.
End QcLl.

Module QcLm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.




Example price_setup_route op:(op=244 \/op=250) ->
route_to price_site price_leaf Y1z(Yob op)=Some(Ygc4 op).
Proof. intros[->| ->];reflexivity. Qed.
End QcLm.

Module QcLn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QYd Qax QQ QbRJ Qao QJ Qk5 QN QAh QEw QbRI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.

Import Qab QU QHR ReachKey QXn QjE Qpa QLf QbRH Qsz Qag Qac Qap Qae Qaa Qaf.

Import QbEz Qbg QadY QEa QEN QbU.
Definition Yi53 f:=bool_decide(strlit "charge_gas"=f) ||bool_decide(strlit "extend_memory_cost2"=f) ||arithmetic_reader 12 f.
Definition Yi54 f:=Yi53 f||bool_decide(f=strlit "calculate_delegation_cost").

Example early_warm_check op:(op=244 \/op=250) ->
rrk_check wcall wcx(wlf op)Yi54(YgJ op)(Yob op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.


Example early_price_check op:(op=244 \/op=250) ->
rrk_check QbEz.price_site QbEz.YfbH(wlf op)Yi54(YgJ op)(Yob op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Theorem Yi55 {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in

forall site f args,Yi53 f=true ->YN site f args ->YdFV(Yob op)s P site f args.
Proof.
intros M Fr Root Sep P site f args Check Here;unfold Yi53 in Check;apply orb_true_iff in Check as[Effect|Pure].
+apply orb_true_iff in Effect as[X|X];apply bool_decide_spec in X;intros x b ls rt rv t At Px Enter Run;
eapply(YdFi op s ev rec root bs pl rows n bo arr tx log builder msg fence first site f args M Fr Root Sep ltac:(intuition congruence)x b ls rt(Some(panSem.Return rv))t At Px Enter Run Logic.I);intuition congruence.
+intros x p ls rt rv t At Px Enter Run;destruct Enter as(vs&A&Look&_);pose proof(YP _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YbQ 12 f Pure vs p ls rt Look(set_locals ls(dec_clock x))t _ C Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(YnL x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.

Theorem Yi56 {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in

(forall site args,YN site(strlit "calculate_delegation_cost")args ->
YdGN(Yob op)s P(YgJ op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args) ->
P s ->Ya s(YgJ op)(ev+n2w 240)%w ->
forall mark allow,forallb(YaG mark allow)(functions guestAst)=true ->
rrk_check mark allow(wlf op)Yi54(YgJ op)(Yob op)=true ->
forall site t,reached(Yob op)s site t ->mark site=true ->P t/\Ya t(YgJ op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Root Geo P CD Ps Key mark allow Closed Check site t R Mk.
assert(Tr:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros x y E;apply(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first);
[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Yi55 op s ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Geo)as Call.
assert(Leaves:forall q,wlf op q=true ->forall x y,reached(Yob op)s q x ->P x ->Ya x(YgJ op)(ev+n2w 240)%w ->
evaluate(q,x)=(None,y) ->P y).
{ intros q L x y Rq Px Kx E;unfold wlf in L;apply orb_true_iff in L as[L|L].
- exact(YdGQ op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Geo L x y Rq Px E).
- apply YgBY in L;subst q.
exact(YdGn x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M Rq)Fr Root Px Kx E). }
assert(Calls:forall site' f args,Yi54 f=true ->YN site' f args ->
YdGN(Yob op)s P(YgJ op)(ev+n2w 240)%w site' f args).
{ intros site' f args A Here;unfold Yi54 in A;apply orb_true_iff in A as[A|A].
- intros x b ls' rt' rv y Rx Px _ En E;exact(Call site' f args A Here x b ls' rt' rv y Rx Px En E).
- apply bool_decide_spec in A;subst f;exact(CD site' args Here). }
destruct(YgBV mark allow(wlf op)Yi54(YgJ op)(Yob op)s P(ev+n2w 240)%w
Tr Leaves Calls Closed(Yob op)Check s site t(proj1 M)(reached_root _ _)Ps Key R Mk)as(Pt&Kt).
exact(conj Pt Kt).
Qed.
End QcLn.

Module QPy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ Qsz QaM.

Import Qadq QcLn QXn.
 
Definition YrD {F} main(start:state 64 F)(P:state 64 F->Prop):=
forall site x args ls rt,reached main start site x ->YN site(strlit "calculate_delegation_cost")args ->
QJ.entry_call x(strlit "calculate_delegation_cost")args YiM ls rt ->
let en:=set_locals ls(dec_clock x)in P en ->
forall pc l sh v y,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),y) ->P y.

Lemma Yi57 {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->YH root ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrD(Yob op)s P ->
forall site args,YN site(strlit "calculate_delegation_cost")args ->
YdGN(Yob op)s P(YgJ op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args.
Proof.
intros M Ev Root P Code site args Here x p ls rt rv t R Px _ Entry Run.
pose proof(path_mapped _ _ _ _ M R)as Mx.
set(en:=set_locals ls(dec_clock x))in*.
assert(Pen:P en)by(exact(YnL x en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Px)).
pose proof Entry as(vs&_&L&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd L)as ->.
apply(YdGa en t ev rec root bs pl rows n bo arr tx log builder msg fence first rv Mx Ev Root Pen Run).
exact(Code site x args ls rt R Here Entry Pen).
Qed.

Lemma Yi58 op main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->
mapped start ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrD main start P ->
reached main start(price_and_warm name(YdGo op))s ->P s ->
reached(price_and_warm name(YdGo op))s delegated_warm x ->
exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in*.
- destruct(Ygc9 _ _ _ _(proj1(YgcA op Op)) (Ms:mapped en)Tail eq_refl)as(Bad&_);discriminate Bad.
- match goal with R:evaluate(YiM,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnL x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.

match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
pose proof(YdGh en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed;
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;
refine(Yi39 op mid x rv ev Op(YQ _ _ _ _ Call Ms)(YUW z mid ev rv eq_refl Placed)_ Tail)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma Yi59 input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=244 \/op=250) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdR s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(YgJ op)(ev+n2w 240)%w ->
YrD(Yob op)z P ->
reached(Yob op)z(Ygc4 op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YgJ op)]YiM ls rt ->
reached QG.entry_call start YiM(set_locals ls(dec_clock s))) ->
reached(Ygc4 op)s site x ->lower<=clock x ->
YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
YNp(set_locals ls0(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold Ygc4,price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in*;

assert(Aen:Ya en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(Yim s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygc9 _ _ _ _(proj1(YgcA op Op)) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
exact(Yi3S en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(YiM,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnL x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.


pose proof(YaE _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(YdGh en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;
pose proof(YdGa en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;
destruct(Yi3Q input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;
refine(Yi3U op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op(YQ _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yim y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YUW y mid ev rv eq_refl Placed)(Ydeb y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QPy.

Module Q0U.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Import QbcO Qxg QxQ Qf5.
Example paid_shapes op:(op=241 \/op=242) ->
forallb(YaG(Yi3V op)outside_price)(functions guestAst)=true/\
excludes_site(Yi3V op)outside_price(YeA op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Lemma YQM input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P site x args ls rt At Here Enter en Pen pc l sh v y Ex Body.
subst f0.

assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
destruct(paid_shapes op Op)as(Closed&Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgJ op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3V]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(YgcN op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.

destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNe x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached YA a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).

set(inner:=set_locals l(dec_clock en))in*.
exact(Yi52 input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia)
(YnL en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen)
(Yim x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
End Q0U.

Module QcLo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Import QbcO Qxg QxQ Qf5 Qbr Q0U QbcN.

Definition Yi5A bs pl rows n bo arr tx log builder msg fence first(en:S):=
YdR en bs pl rows n bo arr tx log builder msg fence first/\
exists key,Ya en(strlit "addr")key/\Yd5 en bs tx key.
Lemma Yi5B(x:S)bs pl rows n bo arr tx log builder msg fence first name key p ls rt:
mapped x ->w2n YG<=w2n bs ->Yaj bs tx ->
YdR x bs pl rows n bo arr tx log builder msg fence first ->
Ya x name key ->Yd5 x bs tx key ->
QJ.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->
Yi5A bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros M Floor Order Ix Word Key(vs&Args&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
match goal with|-Yi5A _ _ _ _ _ _ _ _ _ _ _ _ ?en=>
split;[exact(Yim x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)|];
exists key;exact(conj eq_refl(YCC x en _ _ _ Key eq_refl eq_refl eq_refl))end.
Qed.
Lemma Yi5C op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
YfR mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdR mid bs pl rows n bo arr tx log builder msg fence first ->
YdGg mid ev val ->Ydea mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->Yi5A bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaT _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YSS,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YQ _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygc9 _ _ _ _(proj1(proj2(YgcH op Op)))Mu R Mark)as(-> & ->).
destruct(Ydem g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(YnL mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yim mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(Ydeb mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YUW mid g _ _ eq_refl Placed)Dl(Project 1)Gate)
as(Iu& (flag&key&fee&Form&Ku) &Loc).
destruct(proj2(proj2(YgcH op Op)))as(rest&Eq);rewrite Eq in Here;destruct Here as(_& <-).
refine(Yi5B u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yi5D input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdR s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(YgJ op)(ev+n2w 240)%w ->
YrD(YeA op)z P ->
reached(YeA op)z(YgcG op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YgJ op)]YiM ls rt ->
reached QG.entry_call start YiM(set_locals ls(dec_clock s))) ->
reached(YgcG op)s site x ->lower<=clock x ->
YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
Yi5A bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgcG,price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in*;

assert(Aen:Ya en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(Yim s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygc9 _ _ _ _(proj1(YgcA 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
exact(Yi5B en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(YiM,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnL x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.


pose proof(YaE _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(YdGh en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;
pose proof(YdGa en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;
destruct(Yi3Q input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;
refine(Yi5C op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op(YQ _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yim y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YUW y mid ev rv eq_refl Placed)(Ydeb y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi5E input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
reached QG.entry_call start(Yh(Yaz op))e ->
reached(YeA op)e site x ->lower<=clock x ->
YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->Yi5A bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ygc2 price_site price_leaf Y1z price_leaf_closed _ _(proj1(YgcH op Op))
e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(YgcN op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
refine(Yi5D input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(YgI YbX _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YgJ op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YNe s a _ _ _ l ty Call Enter)).
Qed.
End QcLo.

Module Q5v.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcK QTC QHR Qar QT QU QYd Q5l QEs Qbf Qax Qap QAX QgL Q8D Qbl Qbx QG8 QQ Qfv QFc Q2H Q8j QbGU Q8Z Qao QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbcM Qbo Qab Qaa Qaf QjE QLf Qac Qag QcL6 QcL5 Qam Qpa QAh QbEz QbcL.


Import Qaj Qae Quo Qai Qan Qa8 QajQ QG QbT.
Import SourceSemantics Parameters.
Import extra.


Import QaI QRo QcL8.


Import QRP QZ QaM.

Import QcL9 QEw Qk5 QbRK QAX Qkd.

Import QcLA QpW Qbw QaJ QPu Qb3 Qav Qb8 QiE QbU QbT.


Import QcLm Qrk QPy QcLn QbY7 QbRJ QbRI QbRH Qsz ReachKey QXn.
Import QbcO Qxg QxQ Qf5 Qbr Q0U QbcN.

Import QcLo QPx Q3s.

Import Qad QdB Qbj QakG QaG QaK QT3 Q3O QadX Qbu QbX QqH Qbg QEN.
Definition Yi5F {F}(x:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
YdR x bs pl rows n bo arr tx log builder msg fence first.
Section Sender.
Context {F:Type}(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:=(fun x:state 64 F=>Yi5F x ev bs pl rows n bo arr tx log builder msg fence first).
Lemma Yi5G(x y:state 64 F):Yl y=Yl x ->P x ->P y.
Proof.
intros E(V&I);split;[rewrite(f_equal(@globals _ _)E:globals y=globals x);exact V|exact(Yfo x y _ _ _ _ _ _ _ _ _ _ _ _ E I)].
Qed.
Lemma YE0(s t:state 64 F):P s ->
(forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros(V&Rt&Cache&Idx)Keys Ev D B Keep.
split;[now rewrite Ev|].
pose proof Rt as(hp&_&_&_&H&Al&Lim&_&_&_&Top&End&_).
assert(Hp:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact H).
assert(W:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia).
split;[apply(YVb s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt H Hp Al(conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(Ydg7 s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply W]].
Qed.
Hypothesis Fe:YH ev.
Lemma Yi5H a i:w2n a+8<=scratchStart ->i<=280 ->a<>(ev+n2w i)%w.
Proof.
intros L H ->;pose proof Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq in L by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi5I x y a e:Yvn[72;184]a e=true ->P x ->evaluate(panLang.Store a e,x)=(None,y) ->P y.
Proof.
intros Sq I Run;pose proof(proj1 I)as Ev.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YE0 x y I);try assumption;try solve[rewrite(proj2(Ybj _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(YAb _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run))).
apply(Yi5H addr i Low);cbn in In;intuition lia.
Qed.
Lemma Yi5J x y f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
mapped x ->P x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->P y.
Proof.
intros K M I Enter Run;pose proof(proj1 I)as Ev;pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(en:=set_locals ls(dec_clock x))in*.
destruct K as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
pose proof(YdFh en y _ _(or_intror eq_refl)(proj1 M)Run)as G.
apply(YE0 x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:YeW(Yh guestFn_charge_gas)en addr).
{ apply(YBA(Yh guestFn_charge_gas)en ev(Ydr[]) [64;184]addr(proj1 M)Ev(YyU[]0 eq_refl) (Ywf[]_ eq_refl)eq_refl).
intros i In;apply(Yi5H addr i Low);cbn in In;intuition lia. }
exact(YgR(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ y Run).
- pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)QT3.charge_lookup Found)as ->.
pose proof(YfZU en y _(proj1 M)Run)as G.
apply(YE0 x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A&K&W).
apply(YGl en y ev _ _ _(proj1 M)Ev A K W charge_cw Run addr).
intros i In;apply(Yi5H addr i Low);cbn in In;intuition lia.
Qed.
End Sender.
End Q5v.

Module QA1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qmw QkP QbVz QY QT QZ Qap QaK QaG QbU Qbu QT3 QQ Q5v Q3O QJ Qag QaI QmS QaR QN QadX QdB Qad Qam QaW QbX Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

 
Definition Y7J {F}(s t:state 64 F) (ev:word 64):=
memaddrs t=memaddrs s/\be t=be s/\
(forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory t a=memory s a).

Lemma YQJ {F}(s t:state 64 F)ev:
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Y7J s t ev.
Proof.
intros E D B;refine(conj D(conj B(conj _ _))).
- intros;now rewrite(f_equal snd E:globals t=globals s).
- intros;now rewrite(f_equal fst E:memory t=memory s).
Qed.
Lemma Y93 {F}(s t u:state 64 F)ev:
Y7J s t ev ->Y7J t u ev ->Y7J s u ev.
Proof.
intros(D&B&K&W)(D' &B' &K' &W').
refine(conj(eq_trans D' D)(conj(eq_trans B' B)(conj _ _))).
- intros k In;exact(eq_trans(K' k In)(K k In)).
- intros k In;exact(eq_trans(W' k In)(W k In)).
Qed.
Theorem Yi5K {F}(s t:state 64 F)bs tx msg fence first owns:
Y7 s bs tx msg fence first owns ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
Y7 t bs tx msg fence first owns.
Proof.
intros(hp&old&fresh&warm&Hp&Al&Lim&O1&O2&O3&O4&O5&Bs&Ts&Rb&Rt&Rm&G&Nd&Own)Dom Be Keys Keep.
assert(SS:w2n Yz=scratchStart)by(reflexivity).
assert(KeepH:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Keep;lia).
pose proof(w2n_lt hp)as Hd.
exists hp,old,fresh,warm;split;[unfold Yo;rewrite Keys by(cbn;auto);exact Hp|].
split;[exact Al|split;[exact Lim|split;[exact O1|split;[exact O2|split;[exact O3|split;[exact O4|split;[exact O5|]]]]]]].
split;[rewrite Keys by(cbn;auto);exact Bs|split;[rewrite Keys by(cbn;auto);exact Ts|]].
split;[|split;[|split;[|split;[exact(Yf2N s t hp owns _ G Dom Be KeepH)|split;[exact Nd|exact Own]]]]].
- apply(Yf2O s t bs _ _ 80);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rb].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf2O s t tx _ _ 72);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rt].
intros row In;unfold tx_rows in In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf2O s t msg _ _ 176);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rm].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
Qed.

Lemma YBE(s t:S)ev bs pl rows n bo arr tx log builder msg fence first:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Y7J s t ev ->
Yln s t ev msg/\YeP s t bs tx msg fence first.
Proof.
intros(hp&_&_&_&_&_&Hi&_&_&_&Msg&Fit&_)(D&B&K&W).
split.
- split;[unfold Yj;apply W;left|intros a A;exact(W a(or_intror A))].
refine(N.le_trans _ _ _ _ Hi);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros owns R;exists owns;split;[exact(Yi5K s t bs tx msg fence first owns R D B K(fun a A=>W a(or_introl A)))|auto].
Qed.

Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YH ev.
Lemma Yi5L a i:w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->i<280 ->a<>(ev+n2w i)%w.
Proof. intros[L|H]Fit;[apply(Yi5H ev Fe a i L);lia|exact(YdFA ev a i H Fit)]. Qed.
Lemma Yi5M(x y:state 64 F)a e:Yvn[72;184]a e=true ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->evaluate(panLang.Store a e,x)=(None,y) ->Y7J x y ev.
Proof.
intros Sq Ev Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj D(conj B(conj _ _)));try assumption;try solve[rewrite(proj2(Ybj _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(YAb _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run))).
apply(Yi5L addr i Low);cbn in In;intuition lia.
Qed.
Lemma Yi5N(x y:state 64 F)f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->Y7J x y ev.
Proof.
intros K M Ev Enter Run;pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(en:=set_locals ls(dec_clock x))in*.
destruct K as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
pose proof(YdFh en y _ _(or_intror eq_refl)(proj1 M)Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:YeW(Yh guestFn_charge_gas)en addr).
{ apply(YBA(Yh guestFn_charge_gas)en ev(Ydr[]) [64;184]addr(proj1 M)Ev(YyU[]0 eq_refl) (Ywf[]_ eq_refl)eq_refl).
intros i In;apply(Yi5L addr i Low);cbn in In;intuition lia. }
exact(YgR(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ y Run).
- pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)QT3.charge_lookup Found)as ->.
pose proof(YfZU en y _(proj1 M)Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A&K&W).
apply(YGl en y ev _ _ _(proj1 M)Ev A K W charge_cw Run addr).
intros i In;apply(Yi5L addr i Low);cbn in In;intuition lia.
Qed.
End Writes.
End QA1.

Module QcLp.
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
Import QcLJ QbJ QME QUv Qhh QN7 Qb6 QT QU QcLY QcLh QZ QaF Quo QQ QA1 Q5v Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Lemma Yi5O input ctxt s0 k lower(s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->Yi4t s ->
QJ.entry_call s(strlit "is_account_alive")QUv.YnO b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
Yi4t(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&
Floor&Ix&Created&K&Order&ev&Fr&Ev) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4a input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor Order(Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post&Pass&_).
pose proof(Yb9 en z bs tx msg fence first ca Pass
(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj(Yfo z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yb9 z q bs tx msg fence first ca(Ya1 z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order _))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- exists ev;split;[exact Fr|].
change(YF z ev);unfold YF.
rewrite(Y5r en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
Qed.

Lemma Yi5P(s t:S)ev:
Yi4t s ->YF s ev ->gas_step s t ev ->YY8 s t ->Yi4t t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&
Floor&Ix&Created&K&Order&child&Fr&Ev)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Y7J s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBE s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj _(conj(YRA s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first s t
(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- exists ev;split;[exact Fr|unfold YF;rewrite G;exact Act].
Qed.
End QcLp.
