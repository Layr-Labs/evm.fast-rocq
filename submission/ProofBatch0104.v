From Candidate Require Import ProofBatch0089 ProofBatch0085 ProofBatch0103 ProofBatch0097 ProofBatch0102 ProofBatch0099 ProofBatch0100 ProofBatch0086 ProofBatch0090 ProofBatch0054 ProofBatch0000 ProofBatch0034 ProofBatch0080 ProofBatch0014 ProofBatch0001 ProofBatch0082 ProofBatch0055 ProofBatch0024 ProofBatch0039 ProofBatch0007 ProofBatch0065 ProofBatch0002 ProofBatch0013 ProofBatch0062 ProofBatch0047 ProofBatch0098 ProofBatch0095 ProofBatch0093 ProofBatch0094 ProofBatch0006 ProofBatch0021 ProofBatch0023 ProofBatch0067 ProofBatch0066 ProofBatch0077 ProofBatch0058 ProofBatch0011 ProofBatch0003 ProofBatch0078 ProofBatch0092 ProofBatch0101 ProofBatch0071 ProofBatch0026 ProofBatch0018 ProofBatch0081 ProofBatch0022 ProofBatch0004 ProofBatch0053 ProofBatch0075 ProofBatch0052 ProofBatch0028 ProofBatch0012 ProofBatch0056 ProofBatch0051 ProofBatch0046 ProofBatch0037 ProofBatch0036 ProofBatch0032 ProofBatch0020 ProofBatch0044 ProofBatch0040 ProofBatch0061 ProofBatch0029 ProofBatch0063 ProofBatch0035 ProofBatch0057 ProofBatch0038 ProofBatch0025 ProofBatch0005 ProofBatch0041 ProofBatch0070 ProofBatch0079 ProofBatch0069 ProofBatch0072 ProofBatch0064 ProofBatch0073 ProofBatch0059 ProofBatch0068 ProofBatch0074 ProofBatch0076 ProofBatch0060 ProofBatch0049 ProofBatch0010 ProofBatch0045 ProofBatch0088 ProofBatch0009 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0084 ProofBatch0083.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module Qbmz.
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
Import QGb Qjg Qbmx Qhh QbkG Qbl5 Qya Qbmy Qbl7 Qben Qbff Qbep Qblj QDI QbNA Qx2 QbmW Qar QT Qan QrP QaJ Qaj QEe QaC QQ Qa8 Qab Qai QJ Qcd Qac Qaa QN QdF QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yh0I input ctxt initial k sys d(s z:S)ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot main sys ->reached main sys YA d ->
reached YA d(Yh guestFn_start_child)s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Tables s ->Ycb s bs tx msg fence first ca ->
w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->Ya9 boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Ygx bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->creation_trace s ca z ->
Rows z/\Cache z/\Yq2 s z ws bs.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs
(a&b&c&v&e&f&A& (Del&_&ret&Done) &B& (Mark&Arg&rv&Mk) &E& (Inc&Addr&ri&Run) &F).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(Yn _ _ _ _ _ _ Path Del)as Da.
pose proof(Yn _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,Yl y=Yl x ->Rows x ->Cache x ->Rows y/\Cache y).
{ intros x y Eq R C;exact(conj(YcN x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R)
(YcK x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra&Ca).
destruct(YLJ bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta&Ka).
destruct(Ylp input ctxt initial k d _ a D Sd Da)as(base&BG&K).
pose proof(proj1 Ta)as(_&_&_&_&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in BG;injection BG as<-.
destruct(YguT bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb&Cb).
destruct(Ygi3 input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb&Kb&_).
destruct(Frame b c B Rb Cb)as(Rc&Cc).
destruct(YLJ bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kc).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sd(Yn _ _ _ _ _ _ Path Mark)))as Mc.
destruct(Ygvv c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv
Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv&Cv).
destruct(YSf c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv&Pass&_).
destruct(Frame v e E Rv Cv)as(Re&Ce).
destruct(YLJ bs pl rows n bo arr tx log buf msg fence first v e ca E Tv
(Yb9 c v _ _ _ _ _ _ Pass Kc))as(Te&Ke).
pose proof(Yn _ _ _ _ _ _ Path Inc)as De.
destruct(Ygvx input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run)as(Rf&Cf).
destruct(Frame f z F Rf Cf)as(Rz&Cz).
refine(conj Rz(conj Cz _)).
pose proof Ra as(prior& (rn&_&_& (ptr&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof Ta as(R&Index&Ord&All).
destruct(YgzG a b bs pl rows n bo arr tx log builder msg fence first ret
Ma R Index Ord All Order K Before After J Cap Done)as(_&_&_&_&_&Clear).
pose proof(Yh0H c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as Marked.
pose proof(Yh0G input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run)as Nonce.
intros q Low Top.
rewrite(f_equal memory F:memory z=memory f),(Nonce q Low Top),(f_equal memory E:memory e=memory v).
rewrite(Marked q ltac:(lia)Top),(f_equal memory B:memory c=memory b),(Clear q ltac:(lia)),(f_equal memory A:memory a=memory s);reflexivity.
Qed.
End Qbmz.

Module Qbn0.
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
Import QGb QZ6 Qjg QFa Qhh Qbmu Qbmv QbeU QOM Qbf6 Qbew QON Qbmw Qbev QPc Qben Qbmz QblE Qbk0 Qbk1 QB2 QhF QfJ Q6d Q5h Qw3 QxJ Qbff Qef Qb6 Qbm8 Qbmt Qblj QDI QbNA QbVi Qbmc QEl Qar QY Qgu QT Qah QU Qb3 Qan QrP QaJ QZ QbF Qap Qbh QbY QFs QaC QQ Qa8 QbP QiU Qab Qai Qcu QAe QJ QaV Qac Qag Qaa QmS QN QkE QdF QG Qaz Qad Qbi Qav.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanCreationGuardStorage.
Theorem Yh0J input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>Ynb s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call boot main sys ->reached main sys YA d ->
reached YA d(Yh guestFn_start_child)en ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
YrV boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yl d=Yl s ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Ycb en bs tx msg fence first ca ->
w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->
reached root a site en ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->Yl t=Yl z ->
YrV boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->
YrV boot t bs pl rows n bo arr tx log buf address msg fence first lo kb/\Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall ws item L,Ycd a ws bs ->
Ygx bs pl bo tx log msg fence L item ->
Ybw a bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
YbF a ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\
YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first/\Ycd t ws bs).
{ intros ws item L Placed Gap Ra Ca.
pose proof Stored as(w&q&_&Work&_&_&_&C&_).
destruct(live_cache_unique a ws item w q(proj1 Ca)(proj1 C))as(-> & ->).
destruct(Yk2 a ws bs item(proj1 Ca)Placed)as(Base&Span).
pose proof(YbD _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(Yh0I input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(Yjb boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame(YTI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout))
Tables K Floor Order High After Work Base Span Gap _ _ Trace)as Result.
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yww a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+constructor;[exact H|unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|
rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
- destruct Result as(Rz&Cz&Band).
refine(conj(YcN z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rz)
(conj(YcK z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Cz)_)).
apply(Yhb a t ws bs item kb pl rows n bo arr tx log builder msg fence first Ca Placed).
pose proof Ca as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max.
intros q Bottom Top;rewrite(f_equal memory End:memory t=memory z),(Band q ltac:(lia)Top);apply Outside;lia. }
split.
- destruct Stored as(ws&item&L&Work&PW&Placed&LL&C&Gap&Rows).
destruct(Move ws item L Placed Gap Rows C)as(Rt&Ct&Pt).
exists ws,item,L;exact(conj Work(conj PW(conj Pt(conj LL(conj Ct(conj Gap Rt)))))).
- intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Ra&Ca).
pose proof Stored as(w&q&_&_&_&Pa&_&C&_).
destruct(live_cache_unique a ws item w q(proj1 Ca)(proj1 C))as(-> & ->).
destruct(Move ws item L Pa(proj1 Gap)Ra Ca)as(Rt&Ct&_);exact(conj Rt Ct).
Qed.
End ScanCreationGuardStorage.

Section ScanCreationGuardDispatch.
Definition Yh0K(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall(a z last:S)ev rec ca sender sp m v,
reached YA s YfE z/\evaluate(YfE,z)=(Some(panSem.Return v),last) /\
mapped z/\YH ev/\w2n rec+104<=w2n ev/\
w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
Ybh z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
YiP z(strlit "csnap"::YfD) /\Ya z(strlit "child_mark")sp/\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca/\
Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\
Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ycv bs tx msg fence first z sender/\Ycb z bs tx msg fence first ca/\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec/\Yay a ev rec/\Yay z ev rec/\
YoD a ev rec/\Yj a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,YaK a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\
YrV start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ynb s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YrV start last bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem Yh0L op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YrV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->Yh0K start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yh0C start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold Yh0C.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(Yn _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry At))as Ma.
destruct(Yh0F a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YgiF a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YgiZ en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)
as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgwA input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))Floor(YTI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)
Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(Yh0J input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
destruct(YeV a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ygis a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
destruct(Yghq en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)
as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(YgyP start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Sz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(Yer z y ev rec(f_equal(@Yy _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(YgyP start last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfD ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
apply(Next a z last ev rec ca sender sp m v).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfD List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfD List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfD List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgK a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(YiS a en bs tx msg fence first owns R(YbD _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End ScanCreationGuardDispatch.

Section ScanCreationLaunchStorage.
Local Transparent Yi guestAst evaluate.
Lemma Yh0M:forallb(fun k=>forallb(Qah.entry_ok k Yd3S)(functions guestAst) &&
Qah.keeps_key k Yd3S(Yh guestFn_frame_open))Yrn=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Theorem Yh0N input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
reached QG.entry_call boot main sys ->reached main sys YA s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YrV boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ->
Ycj s ->Yh0K boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaO _ _ _ _ Dispatch))as Time.
unfold Yh0K.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&
Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&
_&_&_&_&_&_&Stored&Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Ygii YA s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&
Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YXb input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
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
destruct(YLJ bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YUq op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Ym1 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya1 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgK z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key Yrn ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)Yh0M key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Ynb s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgzN s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al
(conj(N.le_refl _)Lim) (eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(Yh0E z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Before After Front(YTI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(Last:Ynb s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Y7t s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(YbD _ _ _ _ At);exact(YbD _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
destruct(Y6Z s bs pl rows n bo arr tx log buf address msg fence first lo boot parent kb(YTI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Good E0)
as(w&q&list0&P0&G0&F0&C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid&CacheMid).
destruct Stored as(ws&item&L&Work&PW&Placed&Loc&Prefix&_).
destruct(live_cache_unique z ws item w q(proj1 Prefix) (proj1(proj2(Prior w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;refine(conj Work(conj PW(conj _(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
apply(Yhb z last ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
destruct(Yk2 z ws bs item(proj1 Prefix)Placed)as(Bot&Top).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite Keys by(cbn[Yrn List.In];auto 8).
destruct Prefix as((_&_&_&_&_&N0&_) &_);exact N0. }
assert(Band0:Yq2 z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1&old1&fresh1&warm1&_&_&Lim1&BT&TF&FM&MF&FH&_).
change(w2n hp1<=scratchStart)in Lim1;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Bot Top Work(proj1 Work)Name Band0 Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_&Band).
intros q I Jq;rewrite(f_equal fst End:memory last=memory final);apply Band;lia.
Qed.
End ScanCreationLaunchStorage.
End Qbn0.

Module Qbn1.
Import Qqp Qcu QbVm Qbm5 Qbm6 Qbm8 QbmM Qbmk Qbmm Qbmt Qbn0 QbSx Q6O Qb7z Q8t Q6d Qhl Qo3 QbVi Qb4 QaJ Qbe QaF QpV.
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
Import QblM QbXH QbVm Q6d Qga QbR9 Qok QvS Q8t Qbad Qbi8 QblS Qbm1 Qbm3 Qbm4 Qx2 QbVi QblP Qar QT Qau QT7 Qcx Qan Qc4 QaX Qbe QcO QaC Qpd QbB Qa4 QQ QaL Qa8 Qcm Qab Qai QaE QJ Qaa QN QhQ QG Qat Qaz Qd0 Qav.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>Yfy x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YAm bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcx.finish_body).

Local Abbreviation Valid:=(fun x:S=>Layout x/\G x/\Good x/\Boundary x/\
Yey bs tx msg fence first x/\Y8 x/\YlJ x/\FLOOKUP(globals x)Yee=Some(ValWord kb)).

Lemma Yh0O input ctxt s0 k sys lower(x y:S):
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n(YE bs)+64<=w2n log ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start driver head ->mapped head ->mapped start ->YhA start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n pl ->w2n kb+128<=w2n pl ->
Ybc start pl ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
Yaj bs tx ->lo<=w2n stop ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n tx+72<=w2n address ->
QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Valid x ->Layout y ->Boundary y ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<clock x ->YA1 start head bs pl rows n bo arr tx log buf address msg fence first lo lower ->
YqX head lower ->G y ->YgyJ x packet ->~cache_step x y pl bs msg ->YgyJ y packet.
Proof.
intros main Root Path U P Time KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit DispatchOrder Len Fit B80 AfterLog Addr Pr On Step Again Vx Ly By Low Pl Bo Lt Past Credit Gy Clear NoCache.
destruct(YgyH start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
input ctxt s0 k sys lower x y Root Path U P Time KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit DispatchOrder Len Fit B80 AfterLog Addr Pr On Step Again Vx Ly By Low Pl Bo NoCache)
as(pc&op&b&Pc&Fetch&Price&Kind&Site&LogDispatchBody&End).
set(a:=Ybm(Ya5(dec_clock x))pc)in*.
destruct Vx as(Lx&Gx&GoodX& (_&_&Joint) &ReadX&_).
assert(AtHead:YuX start head a lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists lower,x;exact(conj(N.le_refl _)(conj Pr(conj On(conj Lt(conj eq_refl(conj Past Credit)))))). }
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a eq_refl Gx)as Ga.
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y b(eq_sym End)Gy)as Gb.
pose proof(YgyP start x a bs pl rows n bo arr tx log buf address msg fence first lo kb B80 AfterLog eq_refl
(YgyU start x bs pl rows n bo arr tx log buf address msg fence first packet kb Lx Clear))as Ca.
pose proof(YvV bs pl rows n bo arr tx log buf address msg fence first lo x a eq_refl GoodX)as GoodA.
pose proof(Ynn bs tx msg fence first x a eq_refl ReadX)as ReadA.
pose proof(Ypn bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)a eq_refl Joint)as JointA.
assert(Placed:Ycj a).
{ destruct JointA as(_& (ev&rec&_&_&Fr&L&Gap&St&_) &_).
exists ev,rec;exact(conj Fr(conj L(conj Gap St))). }
destruct(YeQ x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Inside.
pose proof(Yn _ _ _ _ _ _ Inside Site)as LogDispatchSite.
apply(YgyV start y bs pl rows n bo arr tx log buf address msg fence first packet kb).
apply(YgyP start b y bs pl rows n bo arr tx log buf address msg fence first lo kb B80 AfterLog End).
assert(Sponge:w2n YG<=w2n bs)by lia.
subst start.
destruct(classic(w2n op=244 \/w2n op=250))as[QuietOp|NotQuiet].
{ destruct(proj1(proj1 Gb))as(stopB&_&_&_&HpB&AlB&LimB&_).
exact(Ygyy(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
D Mstart(Qau.Yae guestAst _ s0 D)U P Root
Path LogDispatchSite
Time AtHead Sponge KeyGap QuietOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca SP(ex_intro _ stopB(conj HpB(conj AlB LimB)))). }
destruct(classic(w2n op=241 \/w2n op=242))as[PaidOp|NotPaid].
{ exact(Ygze(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
D Mstart(Qau.Yae guestAst _ s0 D)U P Root
Path LogDispatchSite
Time AtHead Sponge KeyGap PaidOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP). }
enough(Cases:w2n op=240 \/w2n op=245).
{ refine(Ygzk(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
D Mstart(Qau.Yae guestAst _ s0 D)U P Root
Path LogDispatchSite
Time AtHead Sponge KeyGap Cases Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP _).
refine(Yh0D(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
D Mstart U P Root(Yn _ _ _ _ _ _ Path LogDispatchSite)
Time Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
refine(Yh0L(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
D Mstart U P Root(Yn _ _ _ _ _ _ Path LogDispatchSite)
Time Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
exact(Yh0N input ctxt s0 k sys a lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
D U P Root(Yn _ _ _ _ _ _ Path LogDispatchSite)
Time Sponge SP B80 AfterLog Ca GoodA Placed). }
lia.
Qed.
End Cleanup.
End Qbn1.

Module Qbn2.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qol QhF QaWv QT Qah Qf6 QU Qax Qanm QaM Qhf Qann Qbl Qai QdR Qc8 Qaf QJ Qcd QuS Qanj Qhn QN Qas QG QcE QeD Qad Qam Qae QcL.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.


Theorem constructor_cache_placement input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists out hp ws bs item,reached QG.entry_call start constructor_tail out/\
reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo out hp/\w2n hp<=w2n Yz/\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\YbU out hp ws item/\Ycz out hp/\
Ycd out ws bs/\
(exists lo hi,Y7i lo hi/\YsR out ws bs lo hi/\You start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(Code:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(Ycq5 input ctxt s0 k sys D Sys)
as(h&hdr&si&pl&arr&n&Site&Route&H&Max&Table&Si&Obj&
PlLo&PlHi&Arr&Count&Bound&Order&Room&Values).
destruct(reached_header_witness_workspace input ctxt s0 k h D Site)
as(heap&ws&bs&item&Ptr&_&_&Bs&Older&Workspaces&Cache&lo&hi&Low&High&Forest&Registry).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Table as(bs' &read&Block&_&_&Below&Fit&_).
rewrite Bs in Block;injection Block as<-.
assert(C:code h=Yi)by exact(YP _ _ Code _ _ Site).
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)
h(Yh guestFn_process_unchecked_system_transaction)sys)in Route.
destruct(Ya2 _ _ _ _ Route)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=
Some([(strlit "si",One)],(Yf0,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>
destruct E as(vs&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->end.
pose proof(YaT _ _(proj1 header_excludes_system)Yf0
(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)
sys C(proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;
destruct E as(vs&Args&Lookup&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_&&_)%bool in Lookup;
[injection Lookup as PC Binds Res;subst;try clear Res|discriminate Lookup].
lazymatch goal with Run:evaluate(Yf0,?entry)=(Some(panSem.Return ?rv),?fin) |- _=>
set(en:=entry)in*;set(ret:=rv)in*;set(last:=fin)in*;rename Run into Main
end.
assert(At:reached QG.entry_call start Yf0 en)
by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(Arg:Ya en(strlit "si")si)by reflexivity.
pose proof(YaE _ _ _ _ Tail)as Time;change(clock sys<=clock last)in Time.
pose proof(proj2(proj2(proj2 Forest)))as RegistryCeiling.
destruct(Yduk input ctxt s0 k en last hdr si pl arr n ret lower hi ws bs item lo hi
D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Cache Forest
(proj1 Registry)RegistryCeiling(proj1(proj2 Registry))Older ltac:(lia)Prior Saved Main ltac:(lia))
as(hp&Hp&Span&New&Graph&Keep).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)last)).
exists out,hp,ws,bs,item;split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[exact Hp|split;[exact(proj2 Span)|]].
split.
+change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
rewrite(Yap _ _(proj1 block_pointer_after_init)(Yf0,en)C eq_refl _ _ Main);exact Bs.
+split;[exact Older|split;[exact Workspaces|split;[exact New|]]].
pose proof(YcqN input ctxt s0 k en last hdr si pl arr n ret lower
D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Prior Saved Main ltac:(lia))as BlockTable.
split.
*change(Ycz last hp).
exact(Yp6 last last hdr hp BlockTable(proj1 Span)
eq_refl eq_refl(fun _ _ _=>eq_refl)).
*split.
{ destruct(Yg0A input ctxt s0 k h D Site ws bs(proj1 Cache)Bs)as(l&r&Min&Placed).
exists l,r;split;[exact Min|].
pose proof Cache as(_& (_&Slot) &_&Gap&_).
pose proof(Older(Yx item)88(or_introl(conj eq_refl eq_refl)))as Space.
apply(Yrg h out ws bs l r(Yx item)Placed Slot Gap).
intros a LowA HighA;exact(Keep a ltac:(lia)ltac:(lia)). }
exists lo,hi;split;[exact(conj Low High)|split;[exact Graph|]].
assert(WsFit:w2n ws+8<=w2n hdr).
{ pose proof Cache as(_&_&_&Record&_).
pose proof(Older(Yx item)88(or_introl(conj eq_refl eq_refl)))as Space;lia. }
destruct(evaluate_invariants _ _ _ _ Main)as(Domain&_&Endian&_).
change(You start last ws lo hi).
exact(YLK start en last ws lo hi Registry Domain Endian
(Keep ws RegistryCeiling WsFit) (fun a Low High=>Keep a Low ltac:(lia))).
Qed.
End Qbn2.

Module Qbn3.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbA Qge QaB Qbn2 Qol QhF QaWv QT Qah Qf6 Qau Qax Qbh Qaj Qa9 Qann QNQ Qbl QQ Qab Qai Qc8 Qaf QJ Qcd QuS QN Qas QG QcE Qm1 Qhy Qhx Qad Q7I Qav Qae QcL.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.


Lemma placed_cache_frame {F}(s t:state 64 F)hp ws bs item:
YbU s hp ws item ->Ycd s ws bs ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Ycd t ws bs.
Proof.
intros(_& (_&Slot) &_&Gap&Ready)(lo&hi&Min&Placed)Keep.
exists lo,hi;split;[exact Min|].
apply(Yrg s t ws bs lo hi(Yx item)Placed Slot Gap).
pose proof(proj2(Yda s hp item(Yx item)88 Ready(or_introl(conj eq_refl eq_refl))))as Space.
intros a L U;apply Keep;lia.
Qed.
Local Example constructor_hash_shape:
Qf6.constructor_tail=Seq Skip YpT.
Proof. vm_compute;reflexivity. Qed.

Local Lemma constructor_route_after_skip {F}(s sys:state 64 F):
reached Qf6.constructor_tail s(Yh guestFn_process_unchecked_system_transaction)sys ->
reached YpT s(Yh guestFn_process_unchecked_system_transaction)sys.
Proof.
rewrite constructor_hash_shape.
intros Visit;destruct(Ya2 _ _ _ _ Visit)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(p&u&SkipStep&_)];[discriminate Bad|inversion SkipStep].
- match goal with Run:evaluate(Skip,_)=(None,_)|-_=>
rewrite evaluate_eqn in Run;injection Run as<-;exact Tail
end.
Qed.

Local Example hash_prefix_retains_witness_pointer:
keeps_key(strlit "ws")Ynj YpT=true.
Proof. vm_compute;reflexivity. Qed.
Local Example hash_prefix_retains_block_pointer:
keeps_key(strlit "bs")Ydj YpT=true.
Proof. vm_compute;reflexivity. Qed.


Theorem placed_cache_at_versioned input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists t hp ws bs item,reached QG.entry_call start Ys7 t/\
reached Ys7 t(Yh guestFn_process_unchecked_system_transaction)sys/\
Y8 t/\Yo t hp/\w2n hp<=w2n Yz/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\YbU t hp ws item/\Ycz t hp/\
Ycd t ws bs/\
(exists lo hi,Y7i lo hi/\YsR t ws bs lo hi/\You start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
destruct(constructor_cache_placement input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(out&hp&ws&bs&item&Ctor&Desc&H&Max&Bs&Older&Workspace&Cache&Read&Placed&lo&hi&SourceLow&Forest&Registry).
assert(At:reached QG.entry_call start YpT out).
{ rewrite constructor_hash_shape in Ctor.
eapply reached_child;[exact Ctor|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(constructor_route_after_skip out sys Desc)as Route.
destruct(YcsS start out sys hp lower M(Yae _ _ _ D)
At Route(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read Prior Saved Cut)
as(t&Vvh&Prefix&End&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YP _ _(proj1 M)_ _ At)as C.
assert(Dom:memaddrs t=memaddrs out).
{ rewrite(proj2(path_mapped _ _ _ _ M Vvh)),(proj2(path_mapped _ _ _ _ M At));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _ C
hash_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C
hash_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact Vvh|split;[exact End|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YBS out t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(Yp6 t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+split.
{ apply(placed_cache_frame out t hp ws bs item Cache Placed).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B]. }
exists lo,hi;split;[exact SourceLow|split].
*refine(Ycpf out t ws bs hp lo hi Forest H
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(Y2a _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YLK start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.


Local Example versioned_prefix_retains_witness_pointer:
keeps_key(strlit "ws")Ynj Ys7=true.
Proof. vm_compute;reflexivity. Qed.
Local Example versioned_prefix_retains_block_pointer:
keeps_key(strlit "bs")Ydj Ys7=true.
Proof. vm_compute;reflexivity. Qed.

Theorem placed_cache_at_validation input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists t hp ws bs item,reached QG.entry_call start Ym4 t/\
reached Ym4 t(Yh guestFn_process_unchecked_system_transaction)sys/\
Y8 t/\Yo t hp/\w2n hp<=w2n Yz/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\YbU t hp ws item/\Ycz t hp/\
Ycd t ws bs/\
(exists lo hi,Y7i lo hi/\YsR t ws bs lo hi/\You start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
destruct(placed_cache_at_versioned input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(b&hp&ws&bs&item&Vvh&End&Ab&H&Max&Bs&Older&Workspace&Cache&Read&Placed&lo&hi&SourceLow&Forest&Registry).
destruct(YcsV start b sys hp M Vvh End Ab
(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read)
as(t&At&Prefix&Rest&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YP _ _(proj1 M)_ _ Vvh)as C.
assert(Dom:memaddrs t=memaddrs b).
{ rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2(path_mapped _ _ _ _ M Vvh));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _ C
versioned_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C
versioned_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact At|split;[exact Rest|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YBS b t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(Yp6 t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+split.
{ apply(placed_cache_frame b t hp ws bs item Cache Placed).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B]. }
exists lo,hi;split;[exact SourceLow|split].
*refine(Ycpf b t ws bs hp lo hi Forest H
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(Y2a _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YLK start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
End Qbn3.

Module Qbn4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaB QhF Qbn3 QaWv QT Qau Qax Qaj Qg4 Qann Qbl Qjp QQ Qab Qai Qxa QJ Qcd QuS QN Qas QG QcE Qdb QeD Qad Qam Qano QaXw Qay Qae QcL.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example validation_digit_observer:
Ydug(Ykz "validate_header")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example validation_digit_mark:Ykz "validate_header" Ym4=true.
Proof. vm_compute;reflexivity. Qed.


Theorem placed_cache_at_environment input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists out hp ws bs item,reached QG.entry_call start Yoo out/\
reached Yoo out(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo out hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\ YbU out hp ws item/\ Ycz out hp/\
Ycd out ws bs/\
(exists lo hi,Y7i lo hi/\YsR out ws bs lo hi/\You start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(Yae _ _ _ D)as Base.
destruct(placed_cache_at_validation input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s&hp&ws&bs&item&Visit&Next& (h&fp&sp&P&O) &H&Max&Bs&Older&Workspace&Cache&Tab&Placed&lo&hi&SourceLow&Forest&Registry).
unfold Yo in H;rewrite(proj1 P)in H;injection H as<-.
destruct(Ydui start s(Ykz "validate_header")Ym4 M Base
(YGx _ _ D)validation_digit_observer validation_digit_mark Visit)
as(digits&DigitOrigin&W&_).
pose proof Workspace as(Sponge&_& (d&Orig&Below) &_).
unfold Yo in Orig,DigitOrigin.
pose proof(eq_trans(eq_sym DigitOrigin)Orig)as SameDigits;injection SameDigits as<-.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycsj start s M Base Visit)as Scratch.
change(reached(Seq YJK Yoo)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 header_excludes_system)YJK _ _ sys
(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YJK,s)=(None,_) |- _=>pose proof E as Normal;
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Run&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=
Some([(strlit "parent",One);(strlit "h",One)],(Yxh,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start Yxh en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkC _ _ _ _ Normal). }
pose proof(Ycug start en digits M At W)as Writes.
destruct(Yduq en mid _ fp sp digits ws bs item lo hi rv
Ms P O Scratch Sponge Below Bs Older Cache Tab Forest Writes Run)
as(stop&Ptr&Grow&Limit&Record&Own&Read&Graph&Keep).
exists(set_locals(locals s)mid),stop,ws,bs,item.
split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[exact Record|split;[exact Older|split;[exact Workspace|]]]]].
split;[exact Own|split;[exact Read|]].

pose proof(Y2a _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
pose proof(proj1 Registry)as SpongeHi.
pose proof(proj1(proj2(proj2 Registry))digits DigitOrigin)as DigitsHi.
split.
{ apply(placed_cache_frame s mid _ ws bs item Cache Placed).
intros a L U;apply Keep;lia. }
exists lo,hi;split;[exact SourceLow|split;[exact Graph|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
change(You start mid ws lo hi).
refine(YLK start en mid ws lo hi Registry Domain Byte _ _).
{ apply Keep;lia. }
intros a Low High;apply Keep;lia.
Qed.
End Qbn4.

Module Qbn5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaB QhF Qbn4 Qbn3 Qch Qb0 QaWv QT Qah QbC Qau Qho QgU Qax Qbh Qdo Qbr Qaj QaM Qann QNQ Qbl Qea Qbx QQ Qab Qai Qc8 Qaf QJ Qcd QaS QuS Qaa QN Qas QG QcE Qm1 QeD Qad Qam QgR Qae QcL.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example environment_keeps_witness_pointer:
keeps_key(strlit "ws")Ynj(before_mark(Ykz "execute_block")Yoo)=true.
Proof. vm_compute;reflexivity. Qed.


Theorem placed_cache_at_execute_suffix input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists t hp ws bs item,reached QG.entry_call start Yy6 t/\
reached Yy6 t(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo t hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\ YbU t hp ws item/\ Ycz t hp/\
Ycd t ws bs/\
(exists lo hi,Y7i lo hi/\YsR t ws bs lo hi/\You start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(Yae _ _ _ D)as Base.
destruct(placed_cache_at_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&Placed&lo&hi&SourceLow&Forest&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(Ycuk start s lower M Base Prior Saved Visit
ltac:(pose proof(YaE _ _ _ _ Next);lia))as(h&fp&sp&P&O).
unfold Yo in H;rewrite(proj1 P)in H;injection H as<-.
destruct(Ycui _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdO _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Check&_).
destruct(YfH _ _ _ _ _
(Ytx _ _ _ _ _ _ _ U Check(proj1 Ms)Path))as(last&Run&Mg).
pose proof(f_equal snd Mg:globals last=globals t)as G.
pose proof(f_equal fst Mg:memory last=memory t)as Data.
assert(Credit:YaJ(w2n h)(globals t)).
{ rewrite<-G;refine(YpB _(YsE _)_(YbJD _)
(before_mark(Ykz "execute_block")Yoo)_ s last None Ms _ Run Logic.I).
- vm_compute;reflexivity.
- exists h;exact(conj(proj1 P)(conj(N.le_refl _)Max)). }
destruct Credit as(stop&Ptr&Grow&Limit).
assert(WsKeep:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ rewrite<-G;exact(Yap _ _(proj1 decoder_keeps_ws) (_,s)(proj1 Ms)
environment_keeps_witness_pointer _ _ Run). }
assert(BsKeep:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-G;exact(Yap _ _(proj1 block_pointer_after_init) (before_mark(Ykz "execute_block")Yoo,s)(proj1 Ms)
eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;rewrite<-Data;exact(Ycr0 s last h fp sp Ms P O Run a Low). }
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ At)as Byte.
exists t,stop,ws,bs,item;split;[eapply Yn;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- exact(YBS s t h stop ws item Cache Grow Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split.
+exact(Yp6 s t h stop Tab Grow BsKeep Dom(fun a _ Low=>Keep a Low)).
+split;[exact(placed_cache_frame s t h ws bs item Cache Placed(fun a _ Low=>Keep a Low))|].
exists lo,hi;split;[exact SourceLow|split].
*exact(Ycpf s t ws bs h lo hi Forest(proj1 P)
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep(fun a _ Low=>Keep a Low)).
*pose proof(Y2a _ _ _ _ Cache)as Fit.
exact(YLK start s t ws lo hi Registry Dom Byte
(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.

Theorem placed_cache_at_execute_body input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists en hp ws bs item,reached QG.entry_call start YiK en/\
reached YiK en(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo en hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
(forall b len,YZ item b len ->w2n b+len<=w2n bs) /\
Ya9 start ws/\ YbU en hp ws item/\ Ycz en hp/\
Ycd en ws bs/\
(exists lo hi,Y7i lo hi/\YsR en ws bs lo hi/\You start en ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
destruct(placed_cache_at_execute_suffix input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s&hp&ws&bs&item&Visit&Next&Facts).
assert(Cs:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YP _ _ Cs _ _ Visit)as C.
change(reached(Seq Yn5 Yauo)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(p&en&Call&Rest)];[discriminate Bad|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiK,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hp,ws,bs,item;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|].
exact(conj Rest Facts).
- pose proof(YaT _ _(proj1 header_excludes_system)Yauo _ _ sys
(Yfb _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qbn5.

Module Qbn6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbn5 QhF Qbn3 Qhk QbV Qgt QaXz Qb0 QaWv QT Qah Qau Qax Qbh Qaj QaM Qann QNQ Qbl Qbx QQ QaZ6 Qab Qai Qcz QJ Qcd QaS QuS Qaa QN Qas QG QcE Qm1 QeD Qad QhM Qav Qae QcL.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example execute_block_keeps_witness_pointer:
keeps_key(strlit "ws")Ynj YiK=true.
Proof. vm_compute;reflexivity. Qed.


Theorem placed_cache_at_builder input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists b hp ws bs bo item,reached QG.entry_call start Ywl b/\
reached Ywl b(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo b hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,YZ item p len ->w2n p+len<=w2n bs) /\
Ya9 start ws/\ YbU b hp ws item/\ YKr b bo bo/\
Ycd b ws bs/\
(exists lo hi,Y7i lo hi/\YsR b ws bs lo hi/\You start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(Yae _ _ _ D)as Base.
destruct(placed_cache_at_execute_body input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(en&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&Placed&lo&hi&SourceLow&Forest&Registry).
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya2 _ _ _ _ R1)as[(Bad&_)|(q&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
change(Yo s hp)in H.
change(YbU s hp ws item)in Cache.
change(Ycz s hp)in Tab.
change(You start s ws lo hi)in Registry.
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs))in Bs.
assert(Begin:reached YiK en Yas s)
by(eapply reached_child;[eapply reached_child;[constructor|exact E1]|exact E2]).
pose proof(Yn _ _ _ _ _ _ Visit Begin)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ M Visit)as Men.
assert(A:Y8 s).
{ eapply(YkR YhT start s Yas lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O).
unfold Yo in H;rewrite(proj1 P)in H;injection H as<-.
change(reached(Seq Ytp(Seq YpW Yr4))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(q&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)Ytp _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(q&out&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YpW _ _ sys(Yfb _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with Alloc:evaluate(Ytp,s)=(None,?mid),
Clear:evaluate(YpW,?mid)=(None,?out) |- _=>
set(output:=out)in*;
destruct(Ycuz s mid output bo bo fp sp Ms P O(N.le_refl _)Tab Alloc Clear)
as(Out&Room&Pa&Oa&KeepTable);
destruct(Ycyd s mid output bo bo fp sp Ms P O(N.le_refl _)Alloc Clear)
as(_&BsClear&KeepClear)
end.
assert(Ready:YKr output bo bo).
{ split;[exact Out|split;[apply N.le_refl|split;[|exact KeepTable]]].
exists(Yab bo(n2w 88));exact(conj(proj1 Pa)(conj Room(proj1(proj2 Oa)))). }
assert(After:reached YiK en Yr4 output)
by(eapply reached_child;[eapply reached_child;[exact Begin|exact E3]|exact E4]).
pose proof(path_mapped _ _ _ _ Men After)as Mo.
destruct(Ycyc _ output sys bo bo Mo Ready R4)
as(b&Path&Tail&Layout& (_&BsFactory&KeepFactory)).
pose proof(Yn _ _ _ _ _ _ After Path)as Reached.
pose proof(Layout)as(_&_& (stop&Ptr&Grow&Limit) &_).
assert(Dom:memaddrs b=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Men Reached));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Reached)as Byte.
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(proj1 Men)execute_block_keeps_witness_pointer Reached))as WsKeep.
exists b,stop,ws,bs,bo,item;split;[eapply Yn;[exact Visit|exact Reached]|split;[exact Tail|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsFactory,BsClear|split;[exact Older|split;[exact Workspace|]]]]].
assert(Keep:forall addr,w2n addr+8<=w2n bo ->memory b addr=memory s addr)
by(intros addr Space;rewrite KeepFactory,KeepClear by exact Space;reflexivity).
split.
- exact(YBS s b bo stop ws item Cache ltac:(lia)Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split;[exact Layout|].
split;[exact(placed_cache_frame s b bo ws bs item Cache Placed(fun a _ Low=>Keep a Low))|].
exists lo,hi;split;[exact SourceLow|split].
+assert(Frontier:YaJ(w2n bo)(globals b))by(exists stop;split;[exact Ptr|lia]).
assert(Key:FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(now rewrite BsFactory,BsClear).
exact(Ycpf s b ws bs bo lo hi Forest(proj1 P)
Frontier Key WsKeep(fun a _ Low=>Keep a Low)).
+pose proof(Y2a _ _ _ _ Cache)as Fit.
exact(YLK start s b ws lo hi Registry Dom Byte
(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End Qbn6.

Module QL1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbn6 QhF Qbn3 Qb5 Qhk Qgt QaWv QT Qah Qau Qax Qaj QaM Qann QNQ Qbl QeR Qbx QQ Qab Qai QJ Qcd QaS QuS Qfr Qaa QN Qas QG Qm1 QeD Qad Qae QcL.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Lemma builder_rows_before_buffer {F}(s:state 64 F) (rows:list builder_table)lo buf:
initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof.
revert lo;induction rows as[|r rows IH];intros lo Init;[exact Init|].
destruct Init as(stop&_&Room&_&Rest);specialize(IH stop Rest);lia.
Qed.

Local Example builder_prefix_keeps_witness_pointer:
keeps_key(strlit "ws")Ynj Ywl=true.
Proof. vm_compute;reflexivity. Qed.


Theorem placed_cache_at_beacon input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists b hp ws bs bo item,reached QG.entry_call start YaV b/\
reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys/\
Yo b hp/\ w2n hp<=w2n Yz/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,YZ item p len ->w2n p+len<=w2n bs) /\
Ya9 start ws/\ YbU b hp ws item/\ YKr b bo bo/\
YTc b(w2n bo+88) /\
Ycd b ws bs/\
(exists lo hi,Y7i lo hi/\YsR b ws bs lo hi/\You start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
destruct(placed_cache_at_builder input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s&hp&ws&bs&bo&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Layout&Placed&fLo&fHi&WitnessLow&Forest&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycv7 start s lower M(Yae _ _ _ D)Prior Saved Visit
ltac:(pose proof(YaE _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&ret&E&Tail)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YO0 _ _ _(proj1 Ms)eq_refl Tail)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&out&Sk&Rest)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _
(Yfb _ _ _ _(proj1 Ms)E)eq_refl Rest)as Bad;discriminate Bad. }
match goal with Run:evaluate(panLang.Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
match goal with Run:evaluate(YO0,s)=(None,?st)|-_=>
set(b:=st)in*;pose proof(Ycv8 s b bo bo Ms A Layout Run)as Out;
destruct(Ycyg s b(w2n hp)Ms A(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)
as(Regions&lo&Low&_&BsKeep&Keep);
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte
end.
pose proof Regions as(origin&buf&stop&Front&Ptr&Align& (Room&Limit) &Key&Tables).
pose proof(builder_rows_before_buffer b YvL origin buf Tables)as Grow.
assert(At:reached Ywl s YaV b).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact Sk]. }
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)
builder_prefix_keeps_witness_pointer At))as WsKeep.
pose proof Layout as(_&_& (cursor&Current&End&_) &_).
unfold Yo in H;rewrite H in Current;injection Current as<-.
exists b,stop,ws,bs,bo,item;split;[eapply Yn;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- refine(YBS s b hp stop ws item Cache ltac:(lia)Dom Byte WsKeep _).
intros addr _ Bound;apply Keep;lia.
- split;[exact Out|].
split.
+exists origin,buf,stop;split;[lia|exact(conj Ptr(conj Align(conj(conj Room Limit)(conj Key Tables))))].
+split.
{ apply(placed_cache_frame s b hp ws bs item Cache Placed);intros a L U;apply Keep;lia. }
exists fLo,fHi;split;[exact WitnessLow|split].
*assert(Frontier:YaJ(w2n hp)(globals b))by(exists stop;split;[exact Ptr|lia]).
refine(Ycpf s b ws bs hp fLo fHi Forest H Frontier BsKeep WsKeep _).
intros addr A0 B0;apply Keep;lia.
*pose proof(Y2a _ _ _ _ Cache)as Fit.
exact(YLK start s b ws fLo fHi Registry Dom Byte
(Keep ws ltac:(lia)) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End QL1.

Module Qbn7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QlK QNQ Qcd QcL Qm1 QcB Qcw Qf7 Qgg Qcq QaM Qai QaS Qah Qax Qfz QQ QG QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae Qan QdE QaWu QCr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example witness_decode_keeps_cache_pointer:
keeps_key(strlit "ws")Ynj after_block_read=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yh0P input ctxt s0 k sys en last lower hp base ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
Yo en base ->w2n hp<=w2n base<=w2n Yz ->
Ya9 start ws ->YbU en hp ws item ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
exists stop,Yo last stop/\ w2n base<=w2n stop<=w2n Yz/\ YbU last stop ws item/\
(forall lo hi,YFv en ws hp lo hi ->YFv last ws hp lo hi) /\
YVu start en last hp.
Proof.
intros D start Sys Visit Prior Saved H(Fit&Max)Workspace Cache Run Time.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(YP _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge&_&_& (nib&Startup&Room)).
assert(Ptr:FLOOKUP(globals en)YaH=Some(ValWord nib)).
{ rewrite(Ykc input ctxt s0 k sys after_block_read en D Sys Visit);exact Startup. }
destruct(Yho after_block_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl
(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop&Stop&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (after_block_read,en)Ce
witness_decode_keeps_cache_pointer _ _ Run)as WsKeep.
assert(Wide:YVu start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr(Front&Below& (saved_nib&Binding&Old)).
rewrite Startup in Binding;injection Binding as<-.
apply(YjQ en last addr ret Ce);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last base nib addr lower ret
D At H Max ltac:(lia)Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(YBS en last hp stop ws item Cache ltac:(lia)Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(Ycpc en last ws hp lo hi Forest WsKeep Keep).
Qed.
End Qbn7.

Module Qbn8.
Import Qar.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qbn7 QNQ Qcd QcL Qm1 Qb1 Qsm QiL Qcw Qbs Qcl Qai QaM Qah Qax Qfz QQ QG QaV QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae Qa5 Qas Qaq Qan Qac QU QaWu QCr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Lemma Yh0Q {F}(s:state 64 F)hp ceiling ws item:
YbU s hp ws item ->
(forall b len,YZ item b len ->w2n b+len<=w2n ceiling) ->
YbU s ceiling ws item.
Proof.
intros(Ws&Slot&Size&Older&Base&Key&Wide&Half&Ak&An&Ao&End&Shape)Bound.
pose proof(Bound(array_order(table_arrays_at item)) ((YcZ(table_arrays_at item)+1)*8)
(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))as NewEnd.
exact(conj Ws(conj Slot(conj Size(conj Older(conj Base(conj Key(conj Wide
(conj Half(conj Ak(conj An(conj Ao(conj NewEnd Shape)))))))))))).
Qed.

Lemma Yh0R {F}(s t:state 64 F)hp ws item:
Yl t=Yl s ->YbU s hp ws item ->YbU t hp ws item.
Proof.
intros Eq Own;apply(Yduj s t hp ws item);[| | | |exact Own].
- exact(f_equal(@memaddrs _ _)Eq).
- exact(f_equal(@be _ _)Eq).
- exact(f_equal(@memory _ _)Eq).
- exact(f_equal(@globals _ _)Eq).
Qed.

Local Example block_mark_keeps_cache_pointer:
keeps_key(strlit "ws")Ynj(Yh guestFn_record_pre_state_read)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yh0S {F}(s t:state 64 F)ws hp lo hi:
Yl t=Yl s ->YFv s ws hp lo hi ->YFv t ws hp lo hi.
Proof.
intros Data Forest;unfold YFv in*.
rewrite(f_equal(@memory _ _)Data:memory t=memory s),(f_equal(@globals _ _)Data:globals t=globals s).
exact Forest.
Qed.

Theorem Yh0T input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
YaZ st bs pl rows n bo arr tx log builder ->
Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
Ya9 start ws ->YbU st bs ws item ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YbU last bs ws item/\
(forall lo hi,YFv st ws bs lo hi ->YFv last ws bs lo hi) /\
YVu start st last bs.
Proof.
intros D start Sys Visit Prior Saved Group Addr Low High Workspace Cache Older Run Cut.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit))as Ms.
destruct(Yph block_lookup_tail st st last target rv(reached_root _ _) (proj1 Ms)Addr Run)
as[Frame|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtWitness&Read&Exit)].
- split;[exact(Yh0R st last bs ws item Frame Cache)|].
split;[|exact(Yd8z start st last bs Frame)].
intros lo hi Forest;exact(Yh0S st last ws bs lo hi Frame Forest).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd5B en fin bs pl rows n bo arr tx log builder target v Me Ge Low High Key Mark)
as(Active&Keep).
pose proof(Yh0R st en bs ws item Entry Cache)as Input.
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (Yh guestFn_record_pre_state_read,en)
(proj1 Me)block_mark_keeps_cache_pointer _ _ Mark)as WsKeep.
assert(OlderWords:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory fin a=memory en a).
{ intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold Ybq;right;right;right;right;right;auto.
- unfold YB;change(w2n(n2w 88:word 64))with 88.
lia. }
assert(Words:forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory fin a=memory en a).
{ intros a A B;apply OlderWords;[|exact B].
pose proof(proj1 Workspace);assert(88<=w2n YG)by(vm_compute;discriminate);lia. }
pose proof(YBS en fin bs bs ws item Input(N.le_refl _)Dom Byte WsKeep Words)as Cached.
assert(Cbefore:YbU before bs ws item)by(exact(Yh0R fin before bs ws item Next Cached)).
destruct Active as(hp&old&fresh&H&_&Max&BsFit&TxFit&_).
assert(Hp:Yo before hp)by(change(Yo(Yl before)hp);rewrite Next;exact H).
pose proof(YaO _ _ _ _ AtWitness)as Time;rewrite Run,Read in Time;cbn[snd]in Time.
destruct(Yh0P input ctxt s0 k sys before done_ lower bs hp ws item rv
D Sys(Yn _ _ _ _ _ _ Visit AtWitness)Prior Saved Hp ltac:(lia)Workspace Cbefore Read ltac:(lia))as(stop&_&_&Post&Preserve&Decoded).
split.
+exact(Yh0R done_ last bs ws item Exit(Yh0Q done_ stop bs ws item Post Older)).
+split.
*intros lo hi Forest.
apply(Yh0S done_ last ws bs lo hi Exit),Preserve.
apply(Yh0S fin before ws bs lo hi Next).
refine(Ycpc en fin ws bs lo hi _ WsKeep Words).
exact(Yh0S st en ws bs lo hi Entry Forest).
*refine(Yd8y start st en last bs(Yd8z start st en bs Entry)_).
refine(Yd8y start en fin last bs(Yd90 start en fin bs Dom Byte OlderWords)_).
refine(Yd8y start fin before last bs(Yd8z start fin before bs Next)_).
exact(Yd8y start before done_ last bs Decoded
(Yd8z start done_ last bs Exit)).
Qed.
End Qbn8.

Module Qbn9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qar Qbn8 Q5V Qv2 Q5O QNQ Qcd QcL Qm1 Qb1 QiL Qcw QjY Qbs Qcl Qai QaM Qah Qax Qfz QQ QG QaV QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae Qa5 Qas Qaq Qan Qac QU Qek Qaz Qans Qabq Qlr Qdw Qdq Qb5 QbA QaWv QaWu QCr QuS Qann.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Example system_keeps_cache_pointer:
keeps_key(strlit "ws")Ynj(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yh0U input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
YFt sys bs pl rows n bo arr ->
Ya9 start ws ->YbU sys bs ws item ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs) ->
exists st last rv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\
lower<=clock last/\ Ya st(strlit "addr")target/\
w2n(YE bs)+64<=w2n tx/\ 96<=w2n target/\ w2n target+24<=w2n bs/\
YaZ st bs pl rows n bo arr tx log builder/\
YbU st bs ws item/\ YaZ last bs pl rows n bo arr tx log builder/\
YbU last bs ws item/\
(exists result,Yl result=Yl last/\ Yd7X sys result fin target ret) /\
(forall lo hi,YFv sys ws bs lo hi ->
YFv st ws bs lo hi/\YFv last ws bs lo hi) /\
YVu start sys st bs/\YVu start sys last bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Workspace Cache Older.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(Yd7Z input ctxt s0 k sys fin lower bs pl rows n bo arr ret
D Sys Prior Saved Cut Run Base Bs Init)as(st&last&rv&target&tx&log&builder&
Visit&Read&Enough&Addr&KeyEnd&Low&High&Active& (origin&Origin&Words) &Continuation).
pose proof Init as(hp&hlog&Ypi&buf&items&H&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in H,Origin;rewrite Origin in H;injection H as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as(_&_&Fits).
destruct(Words ltac:(unfold sourceBase in Base;lia))as(_&Dom&Byte&Keep).
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(YP _ _ C _ _ Sys)system_keeps_cache_pointer Visit))as WsKeep.
assert(Lo:88<=w2n ws)by(pose proof(proj1 Workspace);assert(88<=w2n YG)by(vm_compute;discriminate);lia).
assert(Cached:YbU st bs ws item).
{ refine(YBS sys st bs bs ws item Cache(N.le_refl _)Dom Byte WsKeep _).
intros a A B;apply Keep;lia. }
pose proof(Yh0T input ctxt s0 k sys st last lower bs pl rows n bo arr
tx log builder target rv ws item D Sys Visit Prior Saved Active Addr Low ltac:(lia)
Workspace Cached Older Read Enough)as(After&Preserve&OlderAfter).
assert(Sponge:w2n YG<=w2n bs).
{ pose proof Cache as(_&_&_&OlderRecord&_).
pose proof(Older(Yx item)88(or_introl(conj eq_refl eq_refl)))as Bound.
pose proof(proj1 Workspace);lia. }
assert(Time:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))
by(rewrite Run;exact Cut).
pose proof(Yd7d input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv
D Sys Visit Prior Saved Active Sponge Addr Low ltac:(lia)Read Time)as Final.
exists st,last,rv,target,tx,log,builder;split;[exact Visit|split;[exact Read|split;[exact Enough|]]].
split;[exact Addr|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Active|]]]]].
split;[exact Cached|split;[exact Final|split;[exact After|split;[exact Continuation|]]]].
split.
- intros lo hi Forest.
assert(In:YFv st ws bs lo hi).
{ refine(Ycpc sys st ws bs lo hi Forest WsKeep _).
intros a A B;apply Keep;lia. }
exact(conj In(Preserve lo hi In)).
- assert(Frame:YVu start sys st bs).
{ apply(Yd90 start sys st bs Dom Byte).
intros a Minimum Old;apply Keep;lia. }
exact(conj Frame(Yd8y start sys st last bs Frame OlderAfter)).
Qed.

Theorem Yh0V input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists b first bs pl rows n bo arr ws item,reached QG.entry_call start YaV b/\
reached YaV b(Yh guestFn_process_unchecked_system_transaction)first/\Yl first=Yl b/\
(first=sys \/Y2l YkN b YoU first sys) /\
sourceBase<=w2n bs/\ FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) /\
YFt first bs pl rows n bo arr/\
w2n bs+80<=w2n(YE bs) /\Ya9 start ws/\ YbU first bs ws item/\
(forall p len,YZ item p len ->w2n p+len<=w2n bs) /\
(exists lo hi,Y7i lo hi/\YsR first ws bs lo hi/\You start first ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(Yd7u input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(b&first&bo&arr&pl&rows&n&bs&Visit&At&Frame&Branch&_&Inputs&KeyOrder&Tables).
destruct(Yduv input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(c&hp&ws&owner&output&item&Other&_&_&_&Bs&Older&Workspace&Cache&_&_&lo&hi&SourceLow&Forest&Registry).
pose proof(YfG start c b C Other Visit)as Same;subst c.
pose proof(f_equal(@globals _ _)Frame:globals first=globals b)as Global.
assert(Bslot:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs)).
{ rewrite Global;exact(proj1(proj2 Inputs)). }
rewrite Global,Bs in Bslot;injection Bslot as<-.
pose proof Cache as(_&_&_&_&Ready&_).
pose proof(Older(Yx item)88(or_introl(conj eq_refl eq_refl)))as Bound.
exists b,first,owner,pl,rows,n,bo,arr,ws,item;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Branch|]]]].
split;[lia|split;[now rewrite Global|split;[exact Tables|split;[exact KeyOrder|split;[exact Workspace|]]]]].
split.
- exact(Yh0R b first owner ws item Frame(Yh0Q b hp owner ws item Cache Older)).
- split;[exact Older|].
exists lo,hi;split;[exact SourceLow|split].
+pose proof(f_equal(@memory _ _)Frame:memory first=memory b)as Mem.
unfold YsR,YFv in*;rewrite Mem,Global;exact Forest.
+refine(YLK start b first ws lo hi Registry
(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)_ _).
*exact(f_equal(fun x=>memory x ws)Frame).
*intros a _ _;exact(f_equal(fun x=>memory x a)Frame).
Qed.
End Qbn9.

Module QbnA.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbn9 Qbn8 Qv2 QiB QAI QgK Qx1 QNQ Qcd QcL Qm1 Qb1 Qbs Qca Qaz Qc8 Qai QaM QaS Qah Qax Qfz QQ QG QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae Qas Qan Qac QU QaWu QCr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example returning_get_code_keeps_cache_pointer:
keeps_key(strlit "ws")Ynj(Yh guestFn_get_code)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yh0W input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
YFt sys bs pl rows n bo arr ->
w2n bs+80<=w2n(YE bs) ->
Ya9 start ws ->YbU sys bs ws item ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs) ->
exists ready last tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys Yla ready/\
evaluate(Yla,ready)=(Some(panSem.Return ret),last) /\
Yl fin=Yl last/\ clock fin=clock last/\
YaZ ready bs pl rows n bo arr tx log builder/\
YbU ready bs ws item/\
(forall lo hi,YFv sys ws bs lo hi ->YFv ready ws bs lo hi) /\
YVu start sys ready bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(Yh0U input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item
D Sys Prior Saved Cut Run Base Bs Init Workspace Cache Older)
as(st&done_&rv&target&tx&log&builder&_&_&_&_&End&_&_&_&_&Group&After&
(result&Frame&lookup&codefin&cv&AtCode&Code&Key&
(ready&last&Ready&CodeFrame&Ext&Exit&Time) &Memory) &Preserve&_&OlderLookup).
assert(G:YaZ result bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl result)bs pl rows n bo arr tx log builder);rewrite Frame;exact Group).
pose proof(Yh0R done_ result bs ws item Frame After)as Cached.
pose proof G as(hp&old&fresh&Ptr&Al&Max&BsFit&TxFit&B&_).
destruct(Memory hp Ptr Max)as(next&Hn&Span&Ts&Dom&Byte&Keep).
pose proof(Yn _ _ _ _ _ _ Sys AtCode)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ml.
pose proof(YXY start lookup next M(Yae _ _ _ D)Root Hn)as Aln.
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yak _ _(proj1 block_pointer_after_init)
(Yh guestFn_process_unchecked_system_transaction)sys _ _(proj1 Ms)eq_refl AtCode)). }
assert(Act:YaZ lookup bs pl rows n bo arr tx log builder).
{ apply(Yd4p result lookup bs pl rows n bo arr tx log builder hp next);try assumption.
intros a _ Bound;exact(Keep a Bound). }
assert(WsKeep:FLOOKUP(globals lookup)(strlit "ws")=FLOOKUP(globals result)(strlit "ws")).
{ pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(proj1 Ms)system_keeps_cache_pointer AtCode))as W.
exact(eq_trans W(eq_trans(proj1 Cache)(eq_sym(proj1 Cached)))). }
assert(CacheLookup:YbU lookup bs ws item).
{ refine(YBS result lookup bs bs ws item Cached(N.le_refl _)Dom Byte WsKeep _).
intros a A Bound;apply Keep;lia. }
destruct(Ymz input ctxt s0 k sys _ lookup D Sys AtCode)as(owner&Owner&Buf).
pose proof Act as(h&o&f&_&_&_&_&_&Bslot&_).
rewrite Bslot in Owner;injection Owner as<-.
destruct(Yd7m lookup codefin bs pl rows n bo arr tx log builder cv
Ml Act Buf Lo End Code)as(Final&KeepOlder).
destruct(evaluate_invariants _ _ _ _ Code)as(Domain&_&Endian&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (Yh guestFn_get_code,lookup)
(proj1 Ml)returning_get_code_keeps_cache_pointer _ _ Code)as WsFinal.
assert(CachedFinal:YbU codefin bs ws item).
{ refine(YBS lookup codefin bs bs ws item CacheLookup(N.le_refl _)Domain Endian WsFinal _).
intros a A Bound;apply KeepOlder;[pose proof(proj1 Workspace);assert(88<=w2n YG)by(vm_compute;discriminate);lia|exact Bound]. }
exists ready,last,tx,log,builder;split;[exact Ready|split;[exact Ext|split;[exact Exit|split;[exact Time|]]]].
split.
- change(YaZ(Yl ready)bs pl rows n bo arr tx log builder);rewrite CodeFrame;exact Final.
- split;[exact(Yh0R codefin ready bs ws item CodeFrame CachedFinal)|].
split.
+intros lo hi Forest.
apply(Yh0S codefin ready ws bs lo hi CodeFrame).
refine(Ycpc lookup codefin ws bs lo hi _ WsFinal _).
2:{ intros a Low Bound;apply KeepOlder;[pose proof(proj1 Workspace);assert(88<=w2n YG)by(vm_compute;discriminate);lia|exact Bound]. }
refine(Ycpc result lookup ws bs lo hi _ WsKeep _).
2:{ intros a Low Bound;apply Keep;lia. }
exact(Yh0S done_ result ws bs lo hi Frame(proj2(Preserve lo hi Forest))).
+refine(Yd8y start sys done_ ready bs OlderLookup _).
refine(Yd8y start done_ result ready bs(Yd8z start done_ result bs Frame)_).
assert(OlderPrefix:YVu start result lookup bs).
{ apply(Yd90 start result lookup bs Dom Byte).
intros a _ Bound;apply Keep;lia. }
refine(Yd8y start result lookup ready bs OlderPrefix _).
exact(Yd8y start lookup codefin ready bs
(Yd90 start lookup codefin bs Domain Endian KeepOlder)
(Yd8z start codefin ready bs CodeFrame)).
Qed.
End QbnA.

Module QbnB.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbnA Qbn9 Qbn8 QQd QgB QOf Qxz Qdn QiB Qbv Qe0 QNQ Qcd QcL Qm1 Qb1 Qbs Qaz QbC Qai QaM QaS Qah Qax Qfz QQ QG QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae Qas Qac Qbh Qam QaWu QCr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example constructor_keeps_cache_pointer:
keeps_key(strlit "ws")Ynj Yla=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yh0X input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
YFt sys bs pl rows n bo arr ->
w2n bs+80<=w2n(YE bs) ->
Ya9 start ws ->YbU sys bs ws item ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs) ->
exists caller entry returned val,reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe caller/\
YbU caller bs ws item/\
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybf entry/\
evaluate(Ybf,entry)=(Some(panSem.Return val),returned) /\ YbU entry bs ws item/\
(forall lo hi,YFv sys ws bs lo hi ->
YFv caller ws bs lo hi/\YFv entry ws bs lo hi) /\
YVu start sys caller bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(Yh0W input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item
D Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older)
as(ready&last&tx&log&builder&Ready&Ext&Exit&Time&Active&Cached&Preserve&OlderCode).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd7g YF9 Yla Yhe ready last ret returning_system_constructor_path Ext)
as(wrapper&end_&Route&Wrap&Frames&Times).
pose proof(YdO _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as At.
pose proof(path_mapped _ _ _ _ Ms At)as Mw.
destruct Active as(hp&old&fresh&Ptr&_&Max&BsFit&TxFit&_).
destruct(Y0T sys ready wrapper hp Ms Mr Ptr Max Ready Route)
as(msg&_&_&_&Keep).
assert(Dom:memaddrs wrapper=memaddrs ready)by(now rewrite(proj2 Mw),(proj2 Mr)).
pose proof(reached_byte_order _ _ _ _ From)as Byte.
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(proj1 Mr)constructor_keeps_cache_pointer From))as WsKeep.
assert(CacheWrap:YbU wrapper bs ws item).
{ refine(YBS ready wrapper bs bs ws item Cached(N.le_refl _)Dom Byte WsKeep _).
intros a A Bound;apply Keep;lia. }
pose proof At as Caller.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in At,Wrap.
destruct(YJS _ _ _ _ _ _ _ _ _ _ At Wrap)
as(vs&pc&ls&rt&val&returned&post&Args&Look&Visit&Call&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mw)output_wrapper_decl Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
exists wrapper,entry,returned,val;split;[exact Caller|split;[exact CacheWrap|split;[exact Visit|split;[exact Call|]]]].
split;[exact(Yh0R wrapper entry bs ws item eq_refl CacheWrap)|].
split.
- intros lo hi Forest.
assert(Carry:YFv wrapper ws bs lo hi).
{ refine(Ycpc ready wrapper ws bs lo hi(Preserve lo hi Forest)WsKeep _).
intros a Low Bound;apply Keep;lia. }
exact(conj Carry(Yh0S wrapper entry ws bs lo hi eq_refl Carry)).
- refine(Yd8y start sys ready wrapper bs OlderCode _).
apply(Yd90 start ready wrapper bs Dom Byte).
intros a _ Bound;apply Keep;lia.
Qed.
End QbnB.

Module QbnC.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbnB Qac0 Qbn8 Q6U QVA Q0f QJU QJb Qdi Qdn Qbv QbE QaL Qaz QNQ Qcd QcL Qm1 Qb1 Qbs Qbp Qai QaM QaS Qah Qax Qfz QQ QG QaV QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae Qas Qac Qan QU QdQ Qe3 Qbk Qfc Qmb QaA QBA Qks Qa8 Qak QY QaWu QCr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Definition Yh0Y:=outside_names(strlit "process_unchecked_system_transaction"::YCh).

Local Example wrapper_unique_checked:
List.forallb(YaG YLS Yh0Y)(functions guestAst)=true/\
List.forallb(YaG(fun q=>negb(separated YLS Yh0Y q))
(outside_names YCh))(functions guestAst)=true/\
excludes_site(fun q=>negb(separated YLS Yh0Y q))
(outside_names YCh)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma Yh0Z {F}(sys s t:state 64 F):
code sys=Yi ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe s ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe t ->s=t.
Proof.
destruct wrapper_unique_checked as(Closed&Inv&Body).
exact(YdhH Yh0Y YLS Yhe sys s t Closed Inv Body eq_refl).
Qed.

Lemma Yh0a {F}(s t:state 64 F)hp stop limit ws item:
table_heap_frame s t hp stop ->w2n limit<=w2n hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
YbU s limit ws item ->YbU t limit ws item.
Proof.
intros Fr Fit Name Cache.
refine(YBS s t limit limit ws item Cache(N.le_refl _)
(table_memory_domain _ _ _ _ Fr)(table_byte_order _ _ _ _ Fr)Name _).
intros addr _ Room;exact(table_older_words _ _ _ _ Fr addr ltac:(lia)).
Qed.

Local Example wrapper_keeps_cache_pointer:keeps_key(strlit "ws")Ynj Ybf=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynj Ych=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yh0b input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
YFt sys bs pl rows n bo arr ->
w2n bs+80<=w2n(YE bs) ->
Ya9 start ws ->YbU sys bs ws item ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs) ->
exists en after last frame msg te tx log builder,
reached(Yh guestFn_process_unchecked_system_transaction)sys Ych en/\
reached Ych en Yax after/\
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
(Ya after(strlit "child")frame/\ Ya after(strlit "msg")msg) /\
opened_child_layout after frame/\YlX after frame/\
Yj after frame 112=panSem.Word msg/\ YgX after msg te/\
YaZ after bs pl rows n bo arr tx log builder/\
YbU after bs ws item/\
(Yaj bs tx/\ w2n YG<=w2n bs) /\
(exists fence first,YcV after bs pl rows n bo arr tx log builder msg fence first/\
YfV after msg bs/\ Ydc after frame msg) /\
(forall lo hi,YFv sys ws bs lo hi ->YFv after ws bs lo hi) /\
YVu start sys after bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YP _ _ C _ _ Sys)as Cs.
assert(Floor:w2n YG<=w2n bs).
{ pose proof Cache as(_&_&_&Above&_).
pose proof(Older(Yx item)88(or_introl(conj eq_refl eq_refl)))as End.
pose proof(proj1 Workspace);lia. }
destruct(Yd8P input ctxt s0 k sys fin lower bs pl rows n bo arr ret
D Sys Prior Saved Cut Run Base Bs Init Floor Lo)
as(en&mid&frame&msg&te&before&returned&out&tx&log&builder&
Visit&Body&Name&Empty&Order&Active& (fence&first&Warm) &Inputs&_&_&_&
wrapper&entry&hp&stop&Wrapper&EntryFrame&Entry&In&_&ActEntry&Prefix).
destruct(Yh0X input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item
D Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older)
as(caller&wrap&fin' &val&Caller&Cached&_&_&_&Preserve&OlderWrap).
assert(Same:caller=wrapper)by(exact(Yh0Z sys caller wrapper Cs Caller Wrapper));subst caller.
pose proof(Yh0R wrapper entry bs ws item EntryFrame Cached)as CacheEntry.
assert(Fit:w2n bs<=w2n hp).
{ destruct ActEntry as(h&old&fresh&Ptr&_&_&Before&After&_).
unfold Yo in Ptr;rewrite(table_heap_before _ _ _ _ Prefix)in Ptr;injection Ptr as<-;lia. }
pose proof(YP _ _ Cs _ _ Entry)as Ce.
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _ Ce wrapper_keeps_cache_pointer In))as WsKeep.
pose proof(Yh0a entry en hp stop bs ws item Prefix Fit WsKeep CacheEntry)as CacheEn.
assert(U:YD QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(Yd8S input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder
D U P(Yn _ _ _ _ _ _ Sys Visit)Name Empty Active Body ltac:(lia))
as(after&last&At&Ret&Names&Layout&Packet&Link&EmptyAfter&G&h&Fr&Handle).
assert(Fit':w2n bs<=w2n h).
{ destruct Active as(h0&old&fresh&Ptr&_&_&Before&After&_).
unfold Yo in Ptr;rewrite(table_heap_before _ _ _ _ Fr)in Ptr;injection Ptr as<-;lia. }
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(YP _ _ Cs _ _ Visit)open_process_keeps_cache_pointer At))as WsAfter.
pose proof(Yh0a en after h h bs ws item Fr Fit' WsAfter CacheEn)as CacheAfter.
exists en,after,last,frame,msg,te,tx,log,builder;split;[exact Visit|split;[exact At|split;[exact Ret|]]].
split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact EmptyAfter|]]]]].
split;[exact G|split;[exact CacheAfter|split;[exact Order|]]].
split.
- exists fence,first;split.
+exact(YBY en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr).
+split;[|exact(Handle fence first Warm)].
exact(Y0h en after msg bs h h Inputs Fr
(YOx en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)).
- split.
+intros lo hi Forest.
refine(Ycpc en after ws bs lo hi _ WsAfter _).
2:{ intros a Low Bound;exact(table_older_words _ _ _ _ Fr a ltac:(lia)). }
refine(Ycpc entry en ws bs lo hi _ WsKeep _).
2:{ intros a Low Bound;exact(table_older_words _ _ _ _ Prefix a ltac:(lia)). }
exact(Yh0S wrapper entry ws bs lo hi EntryFrame(proj1(Preserve lo hi Forest))).
+refine(Yd8y start sys wrapper after bs OlderWrap _).
refine(Yd8y start wrapper entry after bs
(Yd8z start wrapper entry bs EntryFrame)_).
assert(OlderEntry:YVu start entry en bs).
{ apply(Yd90 start entry en bs(table_memory_domain _ _ _ _ Prefix)(table_byte_order _ _ _ _ Prefix)).
intros a _ Bound;exact(table_older_words _ _ _ _ Prefix a ltac:(lia)). }
refine(Yd8y start entry en after bs OlderEntry _).
apply(Yd90 start en after bs(table_memory_domain _ _ _ _ Fr)(table_byte_order _ _ _ _ Fr)).
intros a _ Bound;exact(table_older_words _ _ _ _ Fr a ltac:(lia)).
Qed.
End QbnC.

Module QbnD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import QaA QhF Qdw QL1 Qbn3 Qb5 QaWv QBA QY QT Qks QU Qdq Qan Qann QaL Qa8 Qe3 Qmb Qai Qbs QJ Qcd Qac QaS Qbn8 QbnC Qbn9 Qfc Qaa QN QG QdQ Qlr QCr QcL.
Open Scope N_scope.

Lemma Yh0c {F}(start s t:state 64 F)ws bs item:
Ya9 start ws ->YbU s bs ws item ->
Ycd s ws bs ->YVu start s t bs ->Ycd t ws bs.
Proof.
intros(Sponge&_&_&nib&K&Floor)Cache Placed(_&_&Keep).
apply(placed_cache_frame s t bs ws bs item Cache Placed).
intros a L U;apply Keep;split;[lia|split;[exact U|exists nib;split;[exact K|lia]]].
Qed.

Theorem Yh0d input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists beacon first ws bs lo hi,
reached QG.entry_call start YaV beacon/\
reached YaV beacon(Yh guestFn_process_unchecked_system_transaction)first/\Yl first=Yl beacon/\
(first=sys \/Y2l YkN beacon YoU first sys) /\
Y7i lo hi/\Ya9 start ws/\
forall selected,reached YaV beacon(Yh guestFn_process_unchecked_system_transaction)selected ->
Yl selected=Yl beacon ->
forall fin ret,lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->
exists en after last frame msg te tx log builder pl rows n bo arr item fence head,
reached(Yh guestFn_process_unchecked_system_transaction)selected Ych en/\
reached Ych en Yax after/\
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\
opened_child_layout after frame/\YlX after frame/\
Yj after frame 112=panSem.Word msg/\YgX after msg te/\
YcV after bs pl rows n bo arr tx log builder msg fence head/\
YfV after msg bs/\Ydc after frame msg/\
Yaj bs tx/\w2n YG<=w2n bs/\
YbU after bs ws item/\YsR after ws bs lo hi/\
Ycd after ws bs.
Proof.
intros D start Site Cut Prior Saved.
destruct(Yh0V input ctxt s0 k sys lower D Site Cut Prior Saved)
as(beacon&first&bs&pl&rows&n&bo&arr&ws&item&Beacon&First&Frame&Choice&
Base&Bs&Tables&KeyOrder&Workspace&Cache&Older&lo&hi&SourceLow&Forest&Registry).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspace|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(Yn _ _ _ _ _ _ Beacon Selected)as Reach.
assert(SelectedFrame:Yl selected=Yl first)by(now rewrite Same,Frame).
assert(BsSelected:FLOOKUP(globals selected)(strlit "bs")=Some(ValWord bs))
by(rewrite(f_equal(@globals _ _)SelectedFrame:globals selected=globals first);exact Bs).
assert(SelectedTables:YFt selected bs pl rows n bo arr)
by(change(YFt(Yl selected)bs pl rows n bo arr);rewrite SelectedFrame;exact Tables).
pose proof(Yh0R first selected bs ws item SelectedFrame Cache)as SelectedCache.
pose proof(Yh0S first selected ws bs lo hi SelectedFrame(proj1(proj2(proj2 Forest))))as SelectedForest.
destruct(Yh0b input ctxt s0 k selected fin lower bs pl rows n bo arr ret ws item
D Reach Prior Saved Enough Run Base BsSelected SelectedTables KeyOrder Workspace SelectedCache Older)
as(en&after&last&frame&msg&te&tx&log&builder&Entry&At&Ret& (Child&Message) &
Open&Packet&Link&Empty&Group&Cached& (Order&Floor) & (fence&head&Active&Inputs&Warm) &Preserve&OlderOpen).
destruct Group as(hp&old&new&Ptr&_&Limit&BsBefore&TxBefore&BsKeep&_).
assert(Alloc:YaJ(w2n bs)(globals after))by(exists hp;split;[exact Ptr|lia]).
assert(Protected:YsR after ws bs lo hi)
by(exact(conj BsKeep(conj Alloc(conj(Preserve lo hi SelectedForest)
(proj2(proj2(proj2 Forest))))))).
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D Site Cut Prior Saved)
as(b&h&w&block&output&q&Other&_&_&_&Name&_&_&W&_&_&Placed&_).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YfG start b beacon C Other Beacon)as ->.
assert(G:globals first=globals beacon)by exact(f_equal(@globals _ _)Frame).
rewrite<-G,Bs in Name;injection Name as<-.
pose proof(proj1 W)as PtrW;rewrite<-G,(proj1 Cache)in PtrW;injection PtrW as<-.
assert(AtFirst:Ycd first ws bs).
{ change(Ycd(Yl first)ws bs);rewrite Frame;exact Placed. }
pose proof(Yh0c start first after ws bs item Workspace Cache AtFirst
(Yd8y start first selected after bs
(Yd8z start first selected bs SelectedFrame)OlderOpen))as PlacedAfter.
exists en,after,last,frame,msg,te,tx,log,builder,pl,rows,n,bo,arr,item,fence,head.
repeat first[assumption|split].
Qed.
End QbnD.

Module QbnE.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QVa QgN QgH Qdk Qg7 Qch QaN Qbr QaL QaB Qfc QNQ QcL QZ Qag Qbh Qai QaM QQ QG QJ Qaf QN QT Qab Qaa Qaj Qau Qad Qav Qae QwM Qbi Qb7 QSH QaWu QCr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Theorem Yh0e input ctxt s0 k lower s u bs ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared s ->lower<=clock s ->
caller_path(Ykz "frame_start")Ycg u prepared s ->
w2n bs<=scratchStart ->YbU s bs ws item ->
YbU u bs ws item/\
(forall lo hi,YFv s ws bs lo hi ->YFv u ws bs lo hi) /\
YVu start s u bs.
Proof.
intros D start Prior Saved Site Time Path Fence Cache.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(YbdY start s C Site)
as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)
by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd9o input ctxt s0 k lower en D Prior Saved At ltac:(lia))
as(rec&Cur&Floor&Room).
pose proof(YMw en s(YP _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(YfH _ _ _ _ _ Path)as(last&Run&Data).
destruct(YTO s last rec(YP _ _ C _ _ Site)Key Run)as(G&Keep).
pose proof(f_equal fst Data:memory last=memory u)as Mem.
pose proof(f_equal snd Data:globals last=globals u)as Globals.
pose proof(YR6 _ _ _ _ _ Path _ _(reached_root prepared s))as Visit.
assert(Ws:FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(now rewrite<-Globals,G).
assert(Words:forall a,w2n a+8<=w2n bs ->memory u a=memory s a).
{ intros a Bound;rewrite<-Mem;apply Keep.
intro Eq;subst a;rewrite Yq in Bound by lia;lia. }
split.
- exact(YBS s u bs bs ws item Cache(N.le_refl _)
(YbD _ _ _ _ Visit)(reached_byte_order _ _ _ _ Visit)Ws(fun a _=>Words a)).
- split.
+intros lo hi Forest;exact(Ycpc s u ws bs lo hi Forest Ws(fun a _=>Words a)).
+exact(Yd90 start s u bs
(YbD _ _ _ _ Visit)(reached_byte_order _ _ _ _ Visit)(fun a _=>Words a)).
Qed.
End QbnE.

Module QbnF.
Import Qar.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCr Qaca QacF Qac9 Qac8 Qabz QacC Qks Qabw QacU Qf8 Qjs QaA QcW QacS Qbt QbA Qas Qcl Qbs QbQ QaQ QKg Qdz Qa5 Qaq Qa8 QbZ Qap Qbn QaH QY Qai QaM QaS QQ QG QaV QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae Qac QU Qan QZ QtT QZX Qac4 QVW QbG Qbc.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Lemma warm_address_table_above_prefix {F}(s:state 64 F)bs tx msg fence first owns tab:
YaU s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->112<=w2n bs ->
Yj s msg 152=panSem.Word tab ->w2n bs+80<=w2n tab.
Proof.
intros(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&_&Rows&Group&_)Prefix Low Slot.
set(row:=Build_record_table 152 20 24 4).
assert(Member:List.In row message_access_rows)by(now left).
destruct(Ybl _ _ _ _ _ Rows Member)as(pre&item&post&Where& ((_&Word) &_)).
change(Yj s msg 152=panSem.Word(Yx item))in Word.
rewrite Slot in Word;injection Word as E;subst tab.
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Where;apply in_elt).
destruct(proj1 Group item In)as(Ready&Apart).
pose proof(proj1 Ready)as Base.
pose proof(Apart(n2w 88)(w2n bs+80-88)(Yx item)88 Prefix(or_introl(conj eq_refl eq_refl)))as Sep.
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.

Theorem Yh0f input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
reached YaI en Yfh gate ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->
Yj en child 112=panSem.Word msg ->
YcV gate bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->
Ydc gate child msg ->
evaluate(Yfh,gate)=(Some(panSem.Return rv),ended) ->
forall a,YNC start bs a ->memory ended a=memory gate a.
Proof.
intros D start Sys Visit At Prior Saved Time Ev Cells Fr Link Group Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Visit At))as C.
rewrite Run in C;cbn[snd]in C;lia. }
pose proof Group as(h&old&fresh&warm&H&_&Max&BsFit&TxFit&Fence&Message&Header&_).
assert(Lo:112<=w2n bs)by(assert(112<=w2n YG)by(vm_compute;discriminate);lia).
assert(Room:forall a,YNC start bs a ->w2n a<scratchStart).
{ intros a A;pose proof(proj1(proj2 A));change(w2n h<=scratchStart)in Max;lia. }
assert(AwayMsg:forall a i,YNC start bs a ->i<176 ->a<>(msg+n2w i)%w).
{ intros a i A Small Eq;pose proof(proj1(proj2 A));apply(f_equal w2n)in Eq.
rewrite Yq in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(AwayFrame:forall a i,YNC start bs a ->i<=192 ->a<>(child+n2w i)%w).
{ intros a i A Small Eq;pose proof(Room a A);apply(f_equal w2n)in Eq.
rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Finish:forall u,reached YaI en Yfz u ->
evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
forall a,YNC start bs a ->memory ended a=memory u a).
{ intros u Site Ret a A.
exact(YRH start en u ended lower child msg rv a
M(Yae _ _ _ D)Prior Saved Root Ev Cells Fr Link Site(Room a A)
(AwayMsg a 112 A ltac:(lia))(AwayMsg a 120 A ltac:(lia))Ret Tm). }
destruct(YG8 gate ended false rv bs tx msg fence first base Mg Group Run)
as[(_&Site&Ret)|(arm&key&stop&copied&last&Where&Rest&Frame&Key&
(Al&Gap&Copy) &Gc&Next&Ret)].
- exact(Finish gate(Yn _ _ _ _ _ _ At Site)Ret).
- set(owns:=Yah base key stop).
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKv gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)
as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)
by(split;[exact(Ycf copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybq;right;right;right;right;right;auto. }
assert(WarmAfter:w2n bs+80<=w2n tab)
by(exact(warm_address_table_above_prefix copied bs tx msg fence first owns tab Gc(or_introl Prefix)Lo Field)).
set(observe:=fun(b:word 64)len=>b=n2w 88/\len=w2n bs+80-88).
assert(Ranges:forall b len,observe b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tab/\w2n b+len<=scratchStart).
{ intros b len(-> & ->);change(w2n(n2w 88:word 64))with 88.
change(w2n h<=scratchStart)in Max;repeat split;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
destruct(Yd8c copied last child tab key bs tx msg fence first owns observe
Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)
(or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Ranges Rest)
as(warmed&fin&Warm&Tail&Eq&Kw&Gw&WarmKeep).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd9k input ctxt s0 k sys en warmed fin key stop lower
bs pl rows n bo arr tx log builder msg fence first D Sys Visit Site Prior Saved Time Gw Order Floor Kw Al Gap Tail)
as(post&z&Stores&Done&Back&_&_&CodeKeep).
pose proof(Yn _ _ _ _ _ _ Site Stores)as Post.
intros a A;rewrite(Finish arm(Yn _ _ _ _ _ _ At Next)Ret a A).
change(memory(Yl arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(StoresKeep:memory z a=memory post a).
{ refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Link _ _ post _ z Post eq_refl Done Logic.I).
- intros i I;apply(AwayMsg a i A);cbn[List.In]in I;lia.
- intros i I;apply(AwayFrame a i A I). }
assert(Cell:YB(n2w 88)(w2n bs+80-88)a).
{ unfold YB;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd8w _ _ _ A);pose proof(proj1(proj2 A));lia. }
rewrite StoresKeep,(CodeKeep a A),(WarmKeep _ _ a(conj eq_refl eq_refl)Cell).
destruct Copy as(Before&_&Keep).
unfold Yo in Before,H;rewrite H in Before;injection Before as<-.
apply Keep;left;pose proof(proj1(proj2 A));lia.
Qed.
End QbnF.

Module QbnG.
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
Import QCr QbnF QYN QSJ Q5X QL8 QBA QKg Qnk Qf8 Qjs QiW Qks QaA QY QaH QbZ Qap Qa8 Qbs Qbt Qaq Qa5 Qai QaM QaS Qah Qfz QQ QG QaV QJ Qaf QN QT Qbl Qab Qaa Qaj Qau Qad Qav Qae Qas Qac Qan QU Qbo Qn4 QAN Qce QZ Qdz Qb2.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Theorem Yh0g input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdS child ->YH child ->Yan en child 112 msg ->
Ydc en child msg ->YfV en msg bs ->
YcV en bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->
Ygb en(child+n2w 168)%w ->
evaluate(YaI,en)=(Ydt false rv,ended) ->
forall a,YNC start bs a ->memory ended a=memory en a.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs Group Order Floor Ord Run.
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
assert(Gx:YcV ex bs pl rows n bo arr tx log builder msg fence first)
by(change(YcV(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact Group).
pose proof Group as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycy ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned.
destruct(Yxr bs pl rows n log bo arr builder tx ptr 20
ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell).
exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd9P input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr
tx log builder msg fence first base(fun _ _ O=>O)D Sys Visit AtEx Prior Saved Time Gx Order Floor Arg ltac:(lia)Q Call)
as(Ge&Word&Earlier).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YJy _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail)
as(gate&z&Gate&_&Gp&R&Z).
assert(Gg:YcV gate bs pl rows n bo arr tx log builder msg fence first)
by(change(YcV(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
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
pose proof(Yh0f input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr
tx log builder msg fence first D Sys Visit Gate Prior Saved Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as Keep.
intros a Old;change(memory(Yl ended)a=memory en a);rewrite Final,Exit,Z.
change(memory z a=memory en a);rewrite(Keep a Old).
change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Earlier a Old).
change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq.
Qed.
End QbnG.

Module QbnH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbn8 Qcd QcL QNQ QDQ QvT QyC QaL Qag Qdk QL8 Qf8 Qe3 Qmb Qks QBA QaA Qbp Qfc QdQ Qac Qbh Qfz QQ QG QJ Qaf QN QT QU Qaa Qab Qaj Qad Qav Qae QZ Qak Qap QY Qbn QaH Qjs.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem Yh0h {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log builder fence first ws item:
mapped s ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->
YgX s msg te ->YfV s msg bs ->Ydc s child msg ->
YcV s bs pl rows n bo arr tx log builder msg fence first ->
YbU s bs ws item ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
YBD false s s t(ValWord child) \/
exists raised dispatch ended finish rv,
reached Yax s YaI dispatch/\
evaluate(YaI,dispatch)=(Ydt raised rv,ended) /\
(YBD raised s finish t(ValWord child) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t))) /\
Yl finish=Yl ended/\
YbU dispatch bs ws item/\
YcV dispatch bs pl rows n bo arr tx log builder msg fence first/\
YfV dispatch msg bs/\Ydc dispatch child msg/\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\
Yan dispatch child 112 msg/\
exists depth,reached Yax s preparation s/\
reached preparation s YaY depth/\Yy depth=Yy s/\
reached YaY depth YaI dispatch/\
Yy dispatch=Yy s.
Proof.
intros M Layout Link Empty Inputs Handle Group Cache Run.
destruct(Yd9S s t(ValWord child)(proj1 M)Run)
as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Outcome)].
{ left;exact Skip. }
right.
pose proof(Yn _ _ _ _ _ _ Prep Visit)as ToDepth.
pose proof(path_mapped _ _ _ _ M ToDepth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
destruct Layout as(Record&Active&_).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yj depth child 112=panSem.Word msg)by(unfold Yj;now rewrite Mem).
assert(Env:YgX depth msg te)by(unfold YgX,Yj in*;now rewrite Mem).
destruct Env as(_&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(Ycf depth child 112 Md Record);[lia|reflexivity]).
destruct(YPf raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)
as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(Yn _ _ _ _ _ _ ToDepth At)as Route.
pose proof(path_mapped _ _ _ _ M Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Data:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 M)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
assert(Ready:YbU dispatch bs ws item)
by(exact(Yduj s dispatch bs ws item D Byte Data G Cache)).
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yo;rewrite G;exact Ptr.
- intros;now rewrite Data. }
exists raised,dispatch,ended,finish,val;split;[exact Route|split;[exact Eval|split;[exact(conj Exit Outcome)|split;[exact End|]]]].
split;[exact Ready|split;[exact(YBY s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)|]].
split;[unfold YfV,Yj in*;now rewrite Data|split].
- unfold Ydc,Yj in*;now rewrite G,Data.
- split;[now rewrite G|].
split.
+change(Yan(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K).
+exists depth;split;[exact Prep|split;[exact Visit|split;[exact Eq|split;[exact At|]]]].
unfold Yy;now rewrite Data,G.
Qed.
End QbnH.

Module QbnI.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbnG QCr QbnH Qbn8 QNQ Qcd QcL Qm1 QDQ QWn Qyh QaL Qf8 Qjs Qdk QiW Qe3 Qmb Qks QBA QaA Qah Qax Qa8 Qai QaM Qfc QdQ Qag Qac Qbh Qfz QQ QG QJ Qaf QN QT QU Qaa Qaj Qau Qad Qav Qae QZ Qak Qap QY Qbn QaH Qab QbZ Qan.
Open Scope N_scope.
Import QaWu Qbn8.
Local Opaque evaluate.
Local Transparent Yi.

Local Example preparation_dispatch_keeps_ws:
keeps_key(strlit "ws")Ynj YaI=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yh0i input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log builder msg te fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
lower<=clock t ->
opened_child_layout s child ->Yj s child 112=panSem.Word msg ->YgX s msg te ->
YfV s msg bs ->Ydc s child msg ->
YcV s bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->
Ya9 start ws ->YbU s bs ws item ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
(evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\
exists finish,YBD true s finish t(ValWord child)) \/
exists post,reached Yax s prepared post/\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\ YbU post bs ws item/\
(forall lo hi,YFv s ws bs lo hi ->YFv post ws bs lo hi) /\
YVu start s post bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm Group Order Floor Workspace Cache Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Ready:forall finish,memaddrs finish=memaddrs s ->be finish=be s ->
YbU finish bs ws item ->
(forall lo hi,YFv s ws bs lo hi ->YFv finish ws bs lo hi) ->
YVu start s finish bs ->
Yd85 false s finish t(ValWord child) ->
exists post,reached Yax s prepared post/\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\YbU post bs ws item/\
(forall lo hi,YFv s ws bs lo hi ->YFv post ws bs lo hi) /\
YVu start s post bs).
{ intros finish Domain Byte Own Preserve Older(post&At&Eq&Ret).
exists post;split;[exact At|split;[exact Ret|split]].
- apply(Yduj finish post bs ws item);[| |exact(f_equal fst Eq)|exact(f_equal snd Eq)|exact Own].
+rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms);reflexivity.
+rewrite(reached_byte_order _ _ _ _ At),Byte;reflexivity.
- split.
+intros lo hi Forest.
apply(Ycpc finish post ws bs lo hi(Preserve lo hi Forest)).
*rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
*intros a Low High;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity.
+refine(Yd8y start s finish post bs Older _).
apply(Yd90 start finish post bs).
*rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms);reflexivity.
*rewrite(reached_byte_order _ _ _ _ At),Byte;reflexivity.
*intros a _ _;exact(f_equal(fun x=>fst x a)Eq). }
destruct(Yh0h s t child msg te bs pl rows n bo arr tx log builder fence first ws item
Ms Layout Link Empty Input Warm Group Cache Run)as[Skip|(raised&dispatch&ended&finish&rv&Path&Eval& (Exit&Outcome) &
Data&Cached&Active&Args&Handle&Ev&Slot&depth&Prep&ToDepth&Prefix&At&DispatchData)].
- right;exact(Ready s eq_refl eq_refl Cache(fun _ _ F=>F)
(Yd8z start s s bs eq_refl)Skip).
- destruct raised.
{ left;split;[exact(Outcome eq_refl)|exists finish;exact Exit]. }
right.
pose proof(Yn _ _ _ _ _ _ Visit Path)as Site.
pose proof(path_mapped _ _ _ _ Ms Path)as Md.
pose proof(proj1 Layout)as Record.
assert(Cells:YdS child).
{ apply YkJ;rewrite<-(proj2 Md);apply(Ycf dispatch child _ Md Record);
[lia|reflexivity|lia|reflexivity]. }
assert(U:YD QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Ord:Ygb dispatch(child+n2w 168)%w).
{ apply(Yt4 start s depth dispatch lower child _ M
(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Root Prep)
ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Layout ToDepth Prefix At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Yh0g input ctxt s0 k sys dispatch ended rv lower child bs pl rows n bo arr
tx log builder msg fence first D Sys Site Prior Saved Time Cells Record Slot Handle Args Active Order Floor Ord Eval)as Keep.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (YaI,dispatch)
(proj1 Md)preparation_dispatch_keeps_ws _ _ Eval)as Name.
assert(Words:forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory ended a=memory dispatch a).
{ intros a A Bound;apply Keep.
destruct Workspace as(Sponge&_&_& (nib&Startup&Room)).
split;[lia|split;[exact Bound|exists nib;split;[exact Startup|lia]]]. }
pose proof(YBS dispatch ended bs bs ws item Cached(N.le_refl _)Dom Byte Name Words)as End.
apply(Ready finish).
+exact(eq_trans(f_equal(@memaddrs _ _)Data)
(eq_trans Dom(eq_trans(proj2 Md)(eq_sym(proj2 Ms))))).
+exact(eq_trans(f_equal(@be _ _)Data)(eq_trans Byte(reached_byte_order _ _ _ _ Path))).
+exact(Yh0R ended finish bs ws item Data End).
+intros lo hi Forest.
apply(Yh0S ended finish ws bs lo hi Data).
refine(Ycpc dispatch ended ws bs lo hi _ Name Words).
apply(Ycpc s dispatch ws bs lo hi Forest).
*rewrite(f_equal snd DispatchData:globals dispatch=globals s);reflexivity.
*intros a Low High;rewrite(f_equal fst DispatchData:memory dispatch=memory s);reflexivity.
+assert(PrefixFrame:YVu start s dispatch bs).
{ split;[rewrite(proj2 Md),(proj2 Ms);reflexivity|split;[exact(reached_byte_order _ _ _ _ Path)|]].
intros a _;exact(f_equal(fun x=>fst x a)DispatchData). }
refine(Yd8y start s dispatch finish bs PrefixFrame _).
refine(Yd8y start dispatch ended finish bs _
(Yd8z start ended finish bs Data)).
exact(conj Dom(conj Byte Keep)).
+exact Exit.
Qed.
End QbnI.

Module QbnJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import ffi.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import QhF QbnD Qdw Qb5 QT Qah Qdq Qa9 Qann QDQ QaN QaL Qai QbnE QbnI QaWu Qaf QJ QaV Qcd Qac Qb7 Qfc Qaa QN QG QrW QCr QcL.
Open Scope N_scope.
Local Opaque evaluate.

Local Example child_tail_keeps_bs:
keeps_key(strlit "bs")Ydj Yax=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yh0j input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
exists beacon first ws bs lo hi,
reached QG.entry_call start YaV beacon/\
reached YaV beacon(Yh guestFn_process_unchecked_system_transaction)first/\Yl first=Yl beacon/\
(first=sys \/Y2l YkN beacon YoU first sys) /\
Y7i lo hi/\Ya9 start ws/\
forall selected,reached YaV beacon(Yh guestFn_process_unchecked_system_transaction)selected ->
Yl selected=Yl beacon ->
forall fin ret,lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->
exists after last child,
reached(Yh guestFn_process_unchecked_system_transaction)selected Yax after/\
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),last) /\
((evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),last) /\
exists finish,YBD true after finish last(ValWord child)) \/
exists launch launched item,reached Yax after Ycg launch/\
evaluate(Ycg,launch)=(Some(panSem.Return(ValWord child)),launched) /\
hi<=w2n ws/\w2n bs<=scratchStart/\lower<=clock launch/\
FLOOKUP(globals launch)(strlit "bs")=Some(ValWord bs) /\
YbU launch bs ws item/\YFv launch ws bs lo hi/\
Ycd launch ws bs).
Proof.
intros D start Site Cut Prior Saved.
destruct(Yh0d input ctxt s0 k sys lower D Site Cut Prior Saved)
as(beacon&first&ws&bs&lo&hi&Beacon&First&Frame&Choice&SourceLow&Workspaces&Opens).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspaces|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(Yn _ _ _ _ _ _ Beacon Selected)as Reach.
destruct(Opens selected Selected Same fin ret Enough Run)
as(en&after&last&child&msg&te&tx&log&builder&pl&rows&n&bo&arr&item&fence&head&
Entry&At&Ret&Child&Msg&Layout&Packet&Link&Empty&Group&Inputs&Warm&Order&Floor&Cache&Forest&Placed).
pose proof(Yn _ _ _ _ _ _ Entry At)as Tail.
pose proof(YaO _ _ _ _ Tail)as Time;rewrite Run,Ret in Time;cbn[snd]in Time.
assert(Last:lower<=clock last)by(lia).
assert(PriorPlus:YD QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
exists after,last,child;split;[exact Tail|split;[exact Ret|]].
destruct(Yh0i input ctxt s0 k selected after last lower child bs pl rows n bo arr tx log builder msg te fence head ws item
D Reach Tail Prior Saved ltac:(rewrite Run;exact Enough)Last Layout Link Empty Inputs Warm Group Order Floor Workspaces Cache Ret)
as[Fail|(post&Prepared&Finishes&Cached&Protect&OlderPrep)].
- now left.
- right.
destruct(YgF _ _ _ _ root_frame_launch_path _ _ _ _ _ Prepared Finishes)
as(launch&launched&Path&Launch&_&RunLaunch).
assert(ReachPost:reached QG.entry_call start prepared post)
by(exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Reach Tail)Prepared)).
assert(PostTime:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finishes);lia).
assert(Fence:w2n bs<=scratchStart).
{ destruct(proj1(proj2 Forest))as(hp&Heap&Fit&Limit).
change(w2n hp<=scratchStart)in Limit;lia. }
destruct(Yh0e input ctxt s0 k lower post launch bs ws item
D PriorPlus SavedPlus ReachPost PostTime Path Fence Cached)as(LaunchCache&Keeps&OlderLaunch).
assert(TimeLaunch:lower<=clock launch).
{ pose proof(YaO _ _ _ _ Launch)as AfterLaunch.
rewrite Ret,RunLaunch in AfterLaunch;cbn[snd]in AfterLaunch.
pose proof(evaluate_clock _ _ _ _ RunLaunch);lia. }
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _
(YP _ _ C _ _(Yn _ _ _ _ _ _ Reach Tail))child_tail_keeps_bs Launch))as Bs.
exists launch,launched,item;split;[exact Launch|split;[exact RunLaunch|]].
split;[exact(proj2(proj2(proj2 Forest)))|split;[exact Fence|split;[exact TimeLaunch|split;[rewrite Bs;exact(proj1 Forest)|split;[exact LaunchCache|]]]]].
split;[exact(Keeps lo hi(Protect lo hi(proj1(proj2(proj2 Forest)))))|].
exact(Yh0c start after launch ws bs item Workspaces Cache Placed
(Yd8y start after post launch bs OlderPrep OlderLaunch)).
Qed.
End QbnJ.

Module QbnK.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgy Qeh Qd3 Qdh QZ Qap Qe3 QaA Qa3 QaF QbI QbF Qf4 QYo Qiy QbnE QNQ QcL QQ QG Qb7 QaN Qaa Qag Qai QaM QaL QaB QN QT Qab Qaf QJ Qac Qaj QaWu Qbn8 QCr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example exception_keeps_ws:
forallb(fun k=>call_global_check k(preserves_key k 5)Ymy)[strlit "ws"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yh0k {F}(s t:state 64 F)child rec ret bs ws item:
mapped s ->Ybh s ->YF s child ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
YjL s child ->w2n bs<=scratchStart ->
YbU s bs ws item ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YbU t bs ws item/\
(forall lo hi,YFv s ws bs lo hi ->YFv t ws bs lo hi) /\
(forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros Map Empty Active Cur Frame Floor Gap Quiet Bound Cache Run.
destruct(YdAA s t child rec ret[strlit "ws"]exception_keeps_ws Map
Empty Active Cur Frame Gap Quiet Run)as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Words:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Older;apply Keep.
pose proof Frame as(_&Top&_);change(w2n child+280<=2965299200)in Top.
split.
- intros i In Eq.
assert(i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Older by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Older by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- exact(YBS s t bs bs ws item Cache(N.le_refl _)Domain Byte
(Keys _(or_introl eq_refl)) (fun a _=>Words a)).
- split;[|exact Words].
intros lo hi Forest;exact(Ycpc s t ws bs lo hi Forest
(Keys _(or_introl eq_refl))(fun a _=>Words a)).
Qed.

Theorem Yh0l input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycg s ->lower<=clock s ->
YF s child ->YcV s bs pl rows n bo arr tx log builder msg fence first ->
YjL s child ->w2n bs<=scratchStart ->
YbU s bs ws item ->
evaluate(Ycg,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached Ycg s(Yh guestFn_frame_start)en/\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached Ycg s driver head/\
evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last/\
YcV head bs pl rows n bo arr tx log builder msg fence first/\
YbU head bs ws item/\
(forall lo hi,YFv s ws bs lo hi ->YFv head ws bs lo hi) /\
YVu start s head bs.
Proof.
intros D start Prior Saved Site Time Active Tables Quiet Bound Cache Run.
destruct(YdAD input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first
D Prior Saved Site Time Active Tables Run)
as(en&mid&rv&head&last&out&Entry&Start&Body&Driver&Head&Drive&End&Live).
destruct(YV6 input ctxt s0 k lower s child D Prior Saved Site Time Active)
as(rec&Frame&Cur&Floor&Gap).
assert(Map:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ _ D)]. }
pose proof(Yn _ _ _ _ _ _ Site Entry)as At.
assert(Empty:Ybh en).
{ exact(YeE input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en
(strlit "evm_empty")D At ltac:(cbn;auto)). }
pose proof(f_equal(@globals _ _)Start:globals en=globals s)as Gl.
assert(Ev:YF en child)by(unfold YF;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:YjL en child)by(change(YjL(Yl en)child);now rewrite Start).
destruct(Yh0k en mid child rec rv bs ws item
(path_mapped _ _ _ _ Map At)Empty Ev Rec Frame Floor Gap Q Bound
(Yh0R s en bs ws item Start Cache)Body)as(Cached&Preserve&Words).
exists en,mid,rv,head,last,out;split;[exact Entry|split;[exact Body|split;[exact Driver|
split;[exact Drive|split;[exact End|split;[exact(Live Quiet)|]]]]]].
split;[exact(Yh0R mid head bs ws item Head Cached)|].
split.
- intros lo hi Forest.
apply(Yh0S mid head ws bs lo hi Head),Preserve.
exact(Yh0S s en ws bs lo hi Start Forest).
- destruct(evaluate_invariants _ _ _ _ Body)as(Domain&_&Byte&_).
refine(Yd8y start s en head bs(Yd8z start s en bs Start)_).
exact(Yd8y start en mid head bs
(Yd90 start en mid bs Domain Byte(fun a _=>Words a))
(Yd8z start mid head bs Head)).
Qed.
End QbnK.

Module QbnL.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0f QJb QVA QcP Qax QbE Qb7 QbnK Qbk QaWu QG QJ Qaf Qaa Qai QaM QaA QY QcL QaL Qac QN QT Qeh QaF QCr.

Open Scope N_scope.

Local Definition Yh0m f:=outside_driver f||bool_decide(f=strlit "run_frames").

Local Example system_launch_site_is_unique:
forallb(YaG Yb61 Yh0m)(functions guestAst)=true/\
forallb(YaG(fun q=>negb(separated Yb61 Yh0m q))
(outside_names YCh))(functions guestAst)=true/\
excludes_site(fun q=>negb(separated Yb61 Yh0m q))
(outside_names YCh)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yh0n {F}(sys s t:state 64 F):
code sys=Yi ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ycg s ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ycg t ->s=t.
Proof.
destruct system_launch_site_is_unique as(A&B&C).
exact(YdhH Yh0m Yb61 Ycg sys s t A B C eq_refl).
Qed.

Theorem Yh0o input ctxt s0 k sys original launch launched
lower child bs pl rows n bo arr tx log builder msg fence first ws item lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ycg original ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ycg launch ->
lower<=clock original ->evaluate(Ycg,original)=(Some(panSem.Return(ValWord child)),launched) ->
YbU original bs ws item ->YFv original ws bs lo hi ->
YF launch child ->YcV launch bs pl rows n bo arr tx log builder msg fence first ->
YjL launch child ->w2n bs<=scratchStart ->
exists head last out,
reached Ycg launch driver head/\evaluate(driver,head)=(Some(panSem.Return out),last) /\
Yl launched=Yl last/\
YcV head bs pl rows n bo arr tx log builder msg fence first/\
YbU head bs ws item/\YFv head ws bs lo hi/\
YVu start launch head bs.
Proof.
intros D start Prior Saved Sys Original At Time Run Cache Forest Active Tables Quiet Bound.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ _ _ D). }
pose proof(Yh0n sys original launch(YP _ _ C _ _ Sys)Original At)as Same.
subst original.
pose proof(Yn _ _ _ _ _ _ Sys At)as Visit.
destruct(Yh0l input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log builder msg fence first ws item
D Prior Saved Visit Time Active Tables Quiet Bound Cache Run)
as(en&mid&rv&head&last&out&_&_&Reach&Driver&Frame&Group&Cached&Protect&Older).
exists head,last,out;exact(conj Reach(conj Driver(conj Frame(conj Group(conj Cached(conj(Protect lo hi Forest)Older)))))).
Qed.
End QbnL.

Module QbnM.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import Qfc QJ QbH QN QT QbE QgN Qaf Qaa QVA Qax Qbl QaL.
Lemma Yqm {F}(s:state 64 F):
reached Yax s preparation s.
Proof.
change(reached(Seq Skip(Seq preparation prepared))s preparation s).
eapply reached_child;[|apply seq_left_run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity].
Qed.

Example preparation_excludes_prepared:excludes_site YbMx Y1r preparation=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh0p {F}(en post:state 64 F):
code en=Yi ->reached Yax en prepared post ->exists mid,evaluate(preparation,en)=(None,mid).
Proof.
intros C At;destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(q&u&Step&Rest)];[discriminate Bad|].
change(child_run(Seq panLang.Skip(Seq preparation prepared))en q u)in Step;destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &Skip)].
{ destruct(Ya2 _ _ _ _ Rest)as[(Bad&_)|(q&u&Bad&_)];[discriminate Bad|inversion Bad]. }
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya2 _ _ _ _ Rest)as[(Bad&_)|(q&u&Edge&Fin)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Run)];[|now exists u].
pose proof(YaT YbMx Y1r(proj1 prepared_unique_tables)preparation en prepared post C preparation_excludes_prepared Fin)as Bad;discriminate Bad.
Qed.
End QbnM.

Module QbnN.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import QaA QhF QbnJ QbnD Qb5 QaWv QT QbG QaF Qann QbnL QaL Qai Qeh Q5q Qaf QbnM QJ QaV Qcd Qac QaS QcW Qb7 Qfc Qaa QN QG Qlr Q0f QVA QcL.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Theorem Yh0q input ctxt s0 k lower b first fin rv
after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->
reached YaV b body first ->Yl first=Yl b ->
lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->
reached body first Yax after ->reached Yax after prepared post ->
reached Yax after Ycg launch ->
evaluate(Ycg,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->
reached Ycg launch driver head ->
evaluate(driver,head)=(Some(panSem.Return ret),last) ->
YF launch child ->YjL launch child ->
YaU launch bs tx msg fence tab
(Yah(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->
exists ws lo hi item,
Y7i lo hi/\Ya9 start ws/\
lower<=clock head/\w2n bs<=scratchStart/\
YbU head bs ws item/\YsR head ws bs lo hi/\
Ycd head ws bs.
Proof.
intros D start Prior Saved Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own.
pose proof(Yn _ _ _ _ _ _ Beacon Call)as Sys.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YP _ _ C _ _ Sys)as Cfirst.
assert(Early:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yh0j input ctxt s0 k first lower D Sys Early Prior Saved)
as(beacon&entry&ws&block&lo&hi&Visit&Site&InitFrame&Choice&Base&Workspace&FromEntry).
pose proof(YfG start beacon b C Visit Beacon)as Same;subst beacon.
destruct(FromEntry first Call Frame fin rv Time Run)as(other&tailfin&frame&Other&Tail&Cases).
assert(other=after).
{ apply(YMV first other after Cfirst).
- exact(Yn _ _ _ _ _ _ Other(Yqm other)).
- exact(Yn _ _ _ _ _ _ At(Yqm after)). }
subst other.
destruct Cases as[(Raised&finish&Exit)|(original&launched&item&Orig&Returns&End&Limit&Before&Bs&Cache&Forest&Placed)].
{ destruct(Yh0p after post(YP _ _ Cfirst _ _ At)Prepared)as(mid&Normal).
congruence. }
pose proof(Yn _ _ _ _ _ _ At Orig)as OrigAt.
pose proof(Yn _ _ _ _ _ _ At Launch)as LaunchAt.
pose proof(Yh0n first original launch Cfirst OrigAt LaunchAt)as Same;subst original.
pose proof Own as(hp&old&fresh&warm&Ptr&Align&Fit&BsBefore&TxBefore&Fence&Msg&Arr&Slot&_).
rewrite Bs in Slot;injection Slot as SameBlock;subst block.
assert(Active:YcV launch bs pl rows n bo arr tx log builder msg fence tab).
{ exact(YAL launch bs tx msg fence tab _
(YS bs pl rows n bo arr tx log builder fence tab) (fun _ _ W=>or_introl W)Own). }
assert(PriorPlus:YD QG.entry_call start(lower+1))
by(intros p x f args p0 ls sh C0 S A E B;exact(Prior p x f args p0 ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YC QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
rewrite RunLaunch in Returns;injection Returns as FrameWord ExitState.
subst frame launched.
destruct(Yh0o input ctxt s0 k first launch launch launched_child
lower child bs pl rows n bo arr tx log builder msg fence tab ws item lo hi D PriorPlus SavedPlus Sys LaunchAt LaunchAt
Before RunLaunch Cache Forest Child Active Quiet Limit)
as(driver_entry&final&value&DriverAt&Exec&Same&Tables&Cached&Protected&Older).
assert(driver_entry=head).
{ apply(YWM first driver_entry head Cfirst).
- exact(Yn _ _ _ _ _ _ LaunchAt DriverAt).
- exact(Yn _ _ _ _ _ _ LaunchAt Head). }
subst driver_entry.
assert(HeadTime:lower<=clock head).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ LaunchAt Head))as Order.
rewrite Run,Drive in Order;cbn[snd]in Order.
pose proof(evaluate_clock _ _ _ _ Drive);lia. }
pose proof Tables as(h&ls&fs&ws' &Heap&_&Max&Block&Tx&Gap&Message&Table&Key&_).
assert(Alloc:YaJ(w2n bs)(globals head))by(exists h;split;[exact Heap|lia]).
pose proof(Yh0c start launch head ws bs item Workspace Cache Placed Older)as AtHead.
exists ws,lo,hi,item;exact(conj Base(conj Workspace(conj HeadTime(conj Limit
(conj Cached(conj(conj Key(conj Alloc(conj Protected End)))AtHead)))))).
Qed.
End QbnN.

Module Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qbm Qn6 QaR QN Qad.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import panLang.
Import finite_map alist.
Import extra.
Import asm.
Import Base.
Import panSem.
Import panProps.
Import list.
Import pan_commonProps.
Import lemmas.
Import alignment.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import Permutation.
 
Lemma YPH {F}(t:state 64 F)bs tx msg fence first(owns X Y:word 64->N->Prop):
Y7 t bs tx msg fence first(fun p k=>owns p k \/X p k) ->
Y7 t bs tx msg fence first Y ->
Y7 t bs tx msg fence first(fun p k=>owns p k \/(X p k \/Y p k)).
Proof.
intros(hq&old2&fresh2&warm2&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl2&Tr2&Wa2&G2&ND&Bounds)
(hp&old&fresh&warm&P&_&_&_&_&_&_&_&_&_&BlT&TrT&WaT&GT&_&Fit).
assert(Eo:old2=old).
{ apply(Yhp t hq hp bs _ _ _ Bl2 BlT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(Yhp t hq hp tx _ _ _ Tr2 TrT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(Yhp t hq hp msg _ _ _ Wa2 WaT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.
exists hq,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G2)]|split;[exact ND|]].
- intros r I;destruct(proj1 G2 r I)as(R&Ap);split;[exact R|].
intros b len c k[O|[S|Z]]J.
+exact(Ap b len c k(or_introl O)J).
+exact(Ap b len c k(or_intror S)J).
+exact(proj2(proj1 GT r I)b len c k Z J).
- intros b len[O|[S|Z]];[exact(Bounds b len(or_introl O))|exact(Bounds b len(or_intror S))|].
unfold Yo in H,P;rewrite H in P;injection P as<-;exact(Fit b len Z).
Qed.

Lemma Yej {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
Y7 s bs tx msg fence first X ->
(forall p k,owns p k ->X p k) ->Y7 s bs tx msg fence first owns.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds)Sub.
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(Sub b k O))]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l O P;exact(Ap b k c l(Sub b k O)P)].
Qed.
End Qfn.

Module QbnO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbA Qw7 QbNV QT Q95 QU Qb35 QQ QdA QN Qaq Qas Qato Qad Qa5 Qaxp Qae QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Theorem Yh0r {F}(s t:state 64 F)hp ws item owns key value ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
sourceBase<=w2n ws ->YbU s hp ws item ->Yav owns item ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
Yb5 32(YeOQ ws owns)key ->
Ya s(strlit "t")(Yx item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop arrays,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YbU t stop ws(YdA item arrays) /\Yav owns(YdA item arrays) /\
(YdA item arrays=item \/w2n hp<=w2n(array_keys arrays)) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low C Away Bounds Query T K V Run.
destruct(YeOR s t hp ws item owns key value ret M H A Limit Low C Away Bounds Query T K V Run)
as(stop&arrays&Ptr&Align&Span&Final&Sep&Keep).
exists stop,arrays;refine(conj Ptr(conj Align(conj Span(conj Final(conj Sep(conj _ Keep)))))).
destruct C as(_&_&Width&Older&Ready).
destruct Final as(_&_&_&_&New).
refine(YeBn s t hp stop item(YdA item arrays)(YeOQ ws owns)key value ret
Ready New eq_refl _ _ _ _ H A Limit M T K V Run).
- intros b len c n[(-> & ->)|Own]Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(Yda s hp item _ _ Ready Seg));lia.
- intros b len[(-> & ->)|Own];[|exact(Bounds b len Own)].
pose proof(proj2(Yda s hp item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
unfold sourceBase in Low;lia.
- rewrite Width;exact(proj2 Query).
- rewrite Width;exact(proj1 Query).
Qed.

Lemma Yh0s {F}(s t:state 64 F)hp top pl bs msg(X:word 64->N->Prop)item q:
Yo s hp ->Yo t top ->w2n msg+176<=w2n hp ->
YaB t top q ->Yx q=Yx item ->
(q=item \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
Ykl pl bs msg item ->(forall b len,YdG msg item b len ->X b len) ->
Ykl pl bs msg q/\forall b len,YdG msg q b len ->YgN s t X b len.
Proof.
intros H P M Ready Addr Shift Loc Old.
split.
- intros b len J;destruct(Yeow t hp top item q b len Ready Addr Shift J)as[Was|New];[exact(Loc b len Was)|right;lia].
- intros b len(J&L);destruct(Yeow t hp top item q b len Ready Addr Shift J)as[Was|New].
+left;exact(Old b len(conj Was L)).
+right;destruct Ready as(Base&_&Wide&Live).
destruct(Yha t top _ _ _ _ Live Base Wide b len J)as(A&B&C).
split;[exact A|split;[exact B|split;intros h Ph;unfold Yo in*;[rewrite H in Ph|rewrite P in Ph];now injection Ph as<-]].
Qed.
End QbnO.

Module QbnP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.

Import Classical.

Import alignment.
Import QaB QbnO Qm6 QT QU Qhw FirstDirectRows QQ QdA QFE QaNL QbEY Qag Qan8 QN Qaq Qas Qad Qa5 Qav Qaxl Qaxp Qae QcL QbSj.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem Yh0t {F}(e t:state 64 F)root hp fp sp ws item owns v:
mapped e ->Ya e(strlit "root")root ->YbU e hp ws item ->YaL e hp fp sp ->YbI hp fp sp ->
w2n hp<=w2n Yz ->sourceBase<=w2n ws ->Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
Yb5 32(YeOQ ws owns)root ->
evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
exists top next,Yo t top/\w2n hp<=w2n top<=w2n Yz/\YbU t top ws next/\
Yx next=Yx item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros M Hr Cache P O Lim Ws Ap Bound Key Run.
destruct trie_tables as(Tdec&Tset&Rget).
unfold guestFn_ws_storage_trie in Run;cbn[Yh]in Run.
destruct(YdNO _ _ _ _ e t _ Run ltac:(discriminate))as(val&u&Ev&_&Run1&Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as<-.
set(e1:=set_var(strlit "t")(ValWord(Yx item))e)in*.
destruct(Ydt2 _ _ _ _ _ e1 u v Run1)as(b1&ls1&rt1&mv&mid&last&En1&G1&Edge1&Tail1&Eu).
destruct(FirstDirectRows.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1&Gm1&Dm1&Bm1&Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Mn1:Yy n1=Yy e)by(unfold n1,Yy;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=Yi)by exact Cm1.
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(Yf5(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1&_&Bu1&_).
subst t u;exists hp,item.
assert(G:globals u1=globals e)by exact(f_equal snd(eq_trans Du Mn1)).
split;[unfold Yo;cbn;rewrite G;exact(proj1 P)|split;[lia|split;[|auto]]].
apply(cache_transfer e _ hp ws item);[unfold Yy in*;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Cache].
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _|-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as<-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(Ydt2 _ _ _ _ _ n1 last v Tail1)as(b2&ls2&rt2&nv&mid2&last2&En2&G2&Edge2&Tail2&Elast).
destruct(Ydh n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)
as(o2&Eb2&_&_);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in*.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:YaL e2 hp fp sp)by(unfold YaL in*;rewrite Ge2;exact P).
assert(Cache2:YbU e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(YeOC e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop&Pstop&Span&CacheM).
destruct(YfaA e2 mid2 hp fp sp nv Me2 P2 O G2)as(stop' &Pstop' &Al&_).
assert(Es:stop'=stop)by(unfold Yo in*;rewrite Pstop in Pstop';injection Pstop' as ->;reflexivity).
subst stop'.
pose proof(YQ _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in*end.
assert(Cn2:code n2=Yi)by exact(proj1 Mm2).
pose proof(fun Hf=>YaD _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3&Dc&Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3&ls3&rt3&v3&z3&En3&Run3&Eu3).
destruct(Ydh n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)
as(ot&Eb3&Eot&Hot);subst b3.
destruct(Ydh n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)
as(ok&_&Eok&Hok).
destruct(Ydh n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)
as(ov&_&_&Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(Yx item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
assert(Lr0:FLOOKUP(locals n2)(strlit "root")=Some(ValWord root)).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;exact Hr. }
cbn[eval lookup_kvar]in Eot,Eok;rewrite Lt in Eot;rewrite Lr0 in Eok;injection Eot as<-;injection Eok as<-.
set(e3:=set_locals ls3(dec_clock n2))in*.
assert(Me3:mapped e3)by exact Mm2.
assert(Cache3:YbU e3 stop ws item)by exact(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM).
assert(P3:Yo e3 stop)by exact Pstop.
assert(Bound3:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop)
by(intros b len Ob;destruct(Bound b len Ob)as(X1&X2&X3);repeat split;lia).
destruct(Yh0r e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)
as(stop3&arrays&P3' &Al3&Span3&CacheZ&ApZ&Origin&KeepZ).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(Yf5(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YQ _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1&_&Br1&_).
subst t u last u3.
exists stop3,(YdA item arrays).
assert(G:globals last2=globals z3)by exact(f_equal snd Dr).
split;[unfold Yo;cbn;rewrite G;exact P3'|split;[lia|split]].
+apply(cache_transfer z3 _ stop3 ws(YdA item arrays));[unfold Yy in*;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|exact CacheZ].
+split;[reflexivity|destruct Origin as[E0|L];[now left|right;change(w2n hp<=w2n(array_keys arrays));lia]].
Qed.
End QbnP.

Module QbnQ.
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
Import QbA Qb2 QbSq QbNW QhF QbSv Qw7 QbnO QbnP QbMN QbNV QbSu QbSl QbSp QbSU QbSo QbSk QaWv QT Q95 QU Qau Qan Qaj Qb35 QlK Qcb QQ Qab Qai Qcz QdA QbSi QaWt Q2b QJ Qcd Qac Qan8 Qaa QN Qaq Qas QG Qaqe Qaxr Qb3M QbHX Qad Qa5 Qav Qaxp Qae QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yh0u {F}(e t:state 64 F)root hp fp sp ws item(owns:word 64->N->Prop)v:
mapped e ->Ya e(strlit "root")root ->YbU e hp ws item ->
YaL e hp fp sp ->YbI hp fp sp ->
w2n hp<=w2n Yz ->sourceBase<=w2n ws ->
Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
88<=w2n root ->w2n root+32<=w2n ws ->
evaluate(YvM,e)=(Some(panSem.Return v),t) ->
exists top next,Yo t top/\w2n hp<=w2n top<=w2n Yz/\YbU t top ws next/\
Yx next=Yx item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros M R C A O Lim Low Sep Bounds L U Run.
set(X:=fun(b:word 64)len=>owns b len \/ (b=n2w 88/\len=w2n ws+40-88)).
pose proof C as(_&_&_&Before&Ready).
assert(Apart:Yav X item).
{ intros b len c k[I|(-> & ->)]Sg;[exact(Sep b len c k I Sg)|].
left;pose proof(proj1(Yda e hp item c k Ready Sg));change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[I|(-> & ->)];[exact(Bounds b len I)|].
pose proof(proj2(Yda e hp item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
 
assert(Query:Yb5 32(YeOQ ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a(j&J& ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;right;split;reflexivity|].
unfold YB;rewrite(Yns root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod(w2n root+j)8 ltac:(discriminate));lia. }
exact(Yh0t e t root hp fp sp ws item X v M R C A O Lim Low Apart Valid Query Run).
Qed.

Theorem Yh0v input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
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
evaluate(YxR,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top/\YbU t top ws next/\Yx next=Yx item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgGc s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yo x hp)by(change(Yo(Yl x)hp);rewrite Frame;exact(proj1 A)).
destruct(YeqN input ctxt s0 k sys x z lower hp hp ws item v D Sys
(Yn _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(YwB s x hp ws item Frame WC)Get
(N.le_trans _ _ _ Time(Y8y _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yo(Yl t)h);rewrite Done;exact Hz|exact(conj(YwB z t h ws item Done Cz)(conj eq_refl(or_introl eq_refl)))].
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
destruct Ae as(h0&f&p&Ar&Ord).
assert(h0=h)by(unfold Yo in He;unfold YaL in Ar;rewrite He in Ar;destruct Ar as[P0 _];now injection P0);subst h0.
pose proof(YgI3 s hp ws nib lo hi Ms(proj1 A)
(proj1(proj2 O))Layout Forest(proj1 Work)Nib Room)as Leaf.
destruct(YgI8 s e hp fp sp lo hi ws empty code_hash Ms A O ltac:(lia)
Default Hash Leaf Lo Hi EL EH Into)as(rootKey&R&L&U0).
assert(Low:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
destruct(Yh0u e y rootKey h f p ws item(fun _ _=>False)out(path_mapped _ _ _ _ Ms Into)R
(YwB z e h ws item Entry Cz)Ar Ord(proj1(proj2 Ord))Low
ltac:(intros b len d size I;contradiction)ltac:(intros b len I;contradiction)L U0 Call)
as(top&next&Hy&Grow&Cy&Addr&Shift).
assert(Hu:Yo u top)by(change(Yo(Yl u)top);rewrite Next;exact Hy).
destruct(YgIF input ctxt s0 k sys u last lower top ws next ret D Sys(Yn _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(YwB y u top ws next Next Cy)Body
(N.le_trans _ _ _ Time(Y8y _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yo(Yl t)fin);rewrite Exit;exact Hf|refine(conj(YwB last t fin ws next Exit Cf)(conj Addr _))].
destruct Shift as[Eq|Above];[now left|right;lia].
Qed.

Theorem Yh0w input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->Yo s hp ->YbU s hp ws item ->
YgIH s ws ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top/\YbU t top ws next/\Yx next=Yx item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Run Time.
unfold Yo in H.
assert(Same:h=hp)by(unfold YaL in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(Ykc input ctxt s0 k sys Yco s D Sys At)as Eq.
destruct(Ydt2 _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(YxR,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Yco s YxR e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(Y8y _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y3B e ws lo hi).
{ apply(Ycpb s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(Yh0v input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item v D Sys
(Yn _ _ _ _ _ _ At Path)U P Work(YwB s e hp ws item eq_refl WC)A O Layout Fe
(eq_trans Eq K)Room Default Hash Lo Hi EL EH Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yl t=Yl z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yo(Yl t)top);rewrite Frame;exact Ptr|exact(conj(YwB z t top ws next Frame Ready)Away)].
Qed.

Theorem Yh0x input ctxt s0 k sys s t lower hp ws item ret pl bs msg(X:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->Yo s hp ->YbU s hp ws item ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n hp<=w2n Yz ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->
Ycd s ws bs ->Ykl pl bs msg item ->
(forall b len,YdG msg item b len ->X b len) ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ycd t ws bs/\
exists top next,Yo t top/\YbU t top ws next/\
Ykl pl bs msg next/\cache_carry hp item next/\
forall b len,YdG msg next b len ->YgN s t X b len.
Proof.
intros D start main Sys At U P Work H Ready Bs Limit PW BM Fit Placed Loc Old Run Time.
pose proof Placed as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
assert(Block:QaWv.YsR s ws bs beg last).
{ refine(Yfzy s s ws bs beg last bound kinds live child Graph Bs _(proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
pose proof(YgIQ input ctxt s0 k sys s lower ws bs beg last D Sys At U P Work
(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run))Min Block)as Reader.
split.
- exact(proj1(YgIJ input ctxt s0 k sys s t lower hp ws item(fun _ _=>False)ret pl bs msg D Sys At U P Work
H Ready Limit PW BM Fit Placed Loc Reader ltac:(intros b len d size I;contradiction)ltac:(intros b len I;contradiction)Run Time)).
- destruct(Yh0w input ctxt s0 k sys s t lower hp ws item ret D Sys At U P Work H Ready Reader Run Time)
as(top&next&Ptr&New&Addr&Shift).
pose proof New as(_&_&_&_&Live).
destruct(Yh0s s t hp top pl bs msg X item next H Ptr Fit Live Addr Shift Loc Old)as(L&Keep).
exists top,next;refine(conj Ptr(conj New(conj L(conj _ Keep)))).
intros Y Away Bounds b len c w J Seg.
destruct(Yeow t hp top item next c w Live Addr Shift Seg)as[Was|After].
+exact(Away b len c w J Was).
+left;pose proof(Bounds b len J);lia.
Qed.
End QbnQ.

Module QbnR.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdf Qpq Qbd QbR Qd7 Qem QY QrJ Qpv Qb9 QBh Qjz Qara Qaq Qas Qvo Qx5 Qb73 Qb7F Qb71 Qb72 Qad Qbt Qcj.
Open Scope N_scope.

Import panLang.
 
Definition Yh0y {F}(en:state 64 F)hp(bs:word 64)buf dir packet X r ix item:Prop:=
exists origin registry R ks ns ord half parts records zones,
let kept:=Yezn en hp dir registry R ks ns ord half parts records zones in
Yfd X origin en hp registry R packet/\YkY registry R records zones/\
YcM en hp dir parts records zones/\sourceBase<=w2n dir/\
accounts_at en hp dir(YuZ registry R X)(YFM registry)ks ns ord half/\
(forall b len,YZ ix b len ->Ycw parts records zones b len) /\
Yav kept r/\Yav kept item/\
forall b len,kept b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b/\YU b len buf 64.

Definition Yh0z {F}(en:state 64 F)hp(bs:word 64)buf dir packet X r item:Prop:=
forall ix,FLOOKUP(globals en)(Yag true)=Some(ValWord(Yx ix)) ->
YaB en hp ix ->Yh0y en hp bs buf dir packet X r ix item.

Definition Yh10 {F}(en:state 64 F)(bs:word 64)dir packet X item hp parts records zones:=
Ylu X en dir packet hp parts records zones/\
forall p k,YZ item p k ->
w2n p+k<=w2n bs \/ (X p k/\Ycw parts records zones p k).

Theorem Yh11 {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X r item:
YdN en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yh10 en bs dir packet X item) ->
Ydm en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
88<=w2n bs ->Yo en hp ->Yoj en hp bo bo bs r ->
Yh0z en hp bs buf dir packet X r item.
Proof.
intros(Runtime&h&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& ((origin&registry&R&Group&Accounts&Private) &st&Named&SizeSt&ProtectedSt) &Safe) &IX)
(_&Xbuf&Prefix&Index&_)Bound End BsLow Ptr(_& (_&Field) &_&_&_&Re&_)x Nx Rx.
assert(h=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(st=x)by(apply(Ya7 en hp hp st x(YaQ en hp st(proj1 ProtectedSt))(YaQ en hp x Rx));rewrite Nx in Named;now injection Named);subst st.
destruct Accounts as(_&Addr&AC);destruct(YJO en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl en bs _ _ YaF B Member)as(xs&row&ys&Eq&Slot&W&Str).
assert(Old:List.In row old)by(rewrite Eq;apply in_elt).
assert(InR:List.In row(old++fresh))by(apply in_or_app;auto).
pose proof(Strong row InR(or_introl Old))as RR.
assert(Lo:Yv1 dir records zones(w2n bs)).
{ destruct Floor as(D&Rec&Z);split;[lia|split;[intros ad A;specialize(Rec ad A);lia|intros ad k b size A J;specialize(Z ad k b size A J);lia]]. }
assert(Buf:Ycw parts records zones buf 64)by(exact(proj1(proj2(proj2(proj2 Regions))))).

pose proof(proj2 Slot)as V;change(Yj en bs 72=Word(Yx row))in V.
assert(row=r)by(apply(Ya7 en hp hp row r(YaQ en hp row RR)Re);congruence);subst r.
exists origin,registry,R,ks,ns,ord,half,parts,records,zones.
refine(conj Group(conj Private(conj Dir(conj Addr(conj AT(conj(proj2 ProtectedSt)_)))))).
assert(Low:forall b len,Yezn en hp dir registry R ks ns ord half parts records zones b len ->w2n bs<=w2n b).
{ intros b len Kept;exact(Yf0F X origin en hp dir registry R ks ns ord half parts records zones packet(w2n bs)(w2n arr+128-88)Group AT Dir Lo Prefix ltac:(lia)b len Kept). }
split.
- intros b len p size Kept Piece.
exact(Y4c X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir
(Index hp row H RR(or_introl(proj2 Slot))p size Piece)(Sep row InR p size Piece)b len Kept).
- split.
+intros b len p size Kept Piece;destruct(Safe p size Piece)as[Early|(Xp&Prot)].
*right;specialize(Low b len Kept);lia.
*exact(Y4c X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir Xp Prot b len Kept).
+intros b len Kept;destruct(Yezo X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Kept)as(L&Size&Last).
exact(conj L(conj Size(conj Last(conj(Low b len Kept)(Y4c X origin en hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xbuf Buf b len Kept))))).
Qed.
End QbnR.

Module QbnS.
Import QRc Qd5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K Qvo Qb59 QV4 QSj Qak Qa5 QeG Qkj QcF Qb7s Qara Q95 Qah QAy Qay2 Qb7t Qb7A.
Lemma Yh12 {F}(s:state 64 F)bs tx msg os fs ws ix b len:
List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->List.Forall2(YaR s msg)message_access_rows ws ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
Yf1W s bs tx msg b len ->
(b=bs/\len=80) \/(b=tx/\len=72) \/(b=msg/\len=176) \/(b=Yx ix/\len=88) \/
exists q,List.In q((os++fs)++ws) /\b=Yx q/\len=88/\Yj s bs 72<>Word b.
Proof.
intros B T W Name[Block|[Transaction|[Message|(p& -> & -> &Different& [Bound|Global])]]];try tauto.
- right;right;right;right;destruct Bound as(as0&ts&ms&Ba&Ta&Wa&J).
assert(Origin:exists q,List.In q((os++fs)++ws) /\Yx p=Yx q).
{ apply in_app_or in J as[J|J];[apply in_app_or in J as[J|J]|].
- destruct(Yf0M s s bs _ _ _ B Ba(fun _ _=>eq_refl)p J)as(q&I&E);exists q;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Yf0M s s tx _ _ _ T Ta(fun _ _=>eq_refl)p J)as(q&I&E);exists q;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Yf0M s s msg _ _ _ W Wa(fun _ _=>eq_refl)p J)as(q&I&E);exists q;split;[apply in_or_app;right;exact I|exact E]. }
destruct Origin as(q&I&E);exists q;auto.
- right;right;right;left;rewrite Name in Global;injection Global as<-;auto.
Qed.
End QbnS.

Module QbnT.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Qaqe Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV.
End QbnT.

Module QbnU.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Qaqe Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV QLb QeG QbnT Qb6A Qkj QxP.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
End QbnU.

Module QbnV.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Qaqe Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV QLb QeG QbnT Qb6A Qkj QxP.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QbnU Qb71 Qb6i Qjz QBf Qx5 Qkj QcL Qaxi Qes QuD Qarp Qara Qaro Qay3 Qaxr Qpv QrJ Qpq QPP Qcp.
End QbnV.

Module QbnW.
Import Qf3 Qio QaO.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Qaqe Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV QLb QeG QbnT Qb6A Qkj QxP.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QbnU Qb71 Qb6i Qx5 Qkj QcL Qaxi Qes QuD Qarp Qara Qaro Qay3 Qaxr Qpv QrJ Qpq QPP Qcp Qb7F Qb72 Qb73 QbnV Qd7 Qvo QXz Qjz QBf.
End QbnW.

Module QbnX.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qara Qarb QaI QZ Qas Qaq QaH QY Qa5 Qad Qoh QuD Qib Qah QaYG QjI QpK Qcp QT QQ QU Qae.
Open Scope N_scope.

Import QVm QFp.
Theorem Yh13 {F}(s t:state 64 F)hp bs bo out r key value ret:
Yoj s hp bo out bs r ->YaP s hp r ->
w2n bs+80<=w2n(Yx r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->mapped s ->
YII hp r key ->
Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop q,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx q=Yx r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaP t stop q/\Yoj t stop bo out bs q.
Proof.
intros Row Linked Before Bo Out H Al Limit M Supported T K V Run.
pose proof Row as(Bs& (D&Old) &BL&BH&Lo&Ready&Stride&Outside&Miss&Sep).
destruct(YGk(w2n hp)s t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run Logic.I)as(stop&Ptr&Grow).
destruct(YYn s t _ M(ex_intro _ hp(conj H Al))Run Logic.I)as(h&P&A).
rewrite Ptr in P;injection P as<-.
pose proof(Yap(strlit "bs")_(proj2(proj2 fresh_call_visible)) (Yh guestFn_htab_set,s) (proj1 M)eq_refl _ _ Run)as Name.
assert(Slot:Yan t bs 72(Yx r)).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj;rewrite<-Old;unfold Yj.
apply(Ykj s t hp r key value ret Ready H Limit M T K V Run bs 80).
- exact BL.
- lia.
- exact BH.
- destruct Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots& ((Header&Nodes&Order) &Keys&Ends&_) &_).
unfold YnB,YU;repeat split;left;lia.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(YeKh s t hp r key value ret Linked H Al Limit Supported M T K V Run)
as[Same|(ns&ord&high&End&_&New)].
- pose proof(Yqr t hp stop r(proj1 Grow)Same)as Live.
exists stop,r;split;[exact Ptr|split;[exact A|split;[exact Grow|split;[reflexivity|split;[left;reflexivity|split;[exact Live|]]]]]].
exact(Ye6d s t hp stop bs bo out r r Row(proj1 Live)eq_refl eq_refl(proj1 Grow)Name Slot Bo Out(or_introl eq_refl)).
- unfold Yo in End,Ptr;rewrite Ptr in End;injection End as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact A|split;[exact Grow|split;[reflexivity|split;[right;exact(N.le_refl _)|split;[exact New|]]]]]].
exact(Ye6d s t hp stop bs bo out r _ Row(proj1 New)eq_refl eq_refl(proj1 Grow)Name Slot Bo Out(or_intror(N.le_refl _))).
Qed.

Import Qno Qac Qarr.
Theorem Yh14 {F}(s t:state 64 F)hp bs bo out r key ret:
Yoj s hp bo out bs r ->YaP s hp r ->
w2n bs+80<=w2n(Yx r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->mapped s ->
YII hp r key ->
Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop q,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx q=Yx r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaP t stop q/\Yoj t stop bo out bs q.
Proof.
intros Row Linked Before Bo Out H Al Limit M Supported Key Run.
destruct(YoQ s t bs(Yx r)ret(proj1 M) (proj1 Row) (proj1(proj2 Row))Run)
as(en&fin&val&k&Entry&Exit&Name&T&K&V&SetRun).
unfold Ya in Name,Key;rewrite Key in Name;injection Name as<-.
pose proof(Y50 s en hp bo out bs r Entry Row)as RowEn.
pose proof(Yh3 s en hp r Entry Linked)as LinkEn.
change(Yo(Yl s)hp)in H;change(mapped(Yl s))in M;rewrite<-Entry in H,M.
destruct(Yh13 en fin hp bs bo out r key(n2w 1)val RowEn LinkEn Before Bo Out H Al Limit M Supported T K V SetRun)
as(stop&q&Ptr&A&Grow&Address&Place&New&Retained).
exists stop,q;split;[change(Yo(Yl t)stop);now rewrite Exit|split;[exact A|split;[exact Grow|]]].
split;[exact Address|];split;[exact Place|];split;[exact(Yh3 fin t stop q Exit New)|exact(Y50 fin t stop bo out bs q Exit Retained)].
Qed.
End QbnX.

Module QbnY.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import QCS Q1O Qaw9 QaI Qas Qaq Qa5 Qad QZ QaH Qec QVm Qbj Qae Qfi.
Open Scope N_scope.

Theorem Yh15 {F}(s:state 64 F)hp src dst key:
Ybe s hp src ->YhY s(Yx src)key ->
Yau dst=Yau src ->Yav(YZ src)dst ->
YII hp dst key.
Proof.
destruct src as[tab size lanes[ks ns ord half]].
intros R(i&count&keys&stride&order&leaf& (_&C) &I& (_&K) & (_&S) & (_&O) &Read& ->)Width Apart.
pose proof R as(_&_&_&_&Al&_&_&_&pos&next&live&slots&Lay&_&_&_&Nx&Live&Shape).
destruct Lay as((KR&NR&Fit) &Before&_&_&Small&_& (_&St) & (_&Ks) &_& (_&Pos) & (_&Ord)).
cbn[table_arrays_at array_keys array_order array_nodes Yx table_stride table_lanes Yau array_half YcZ]in*.
rewrite C in Pos;injection Pos as<-;rewrite K in Ks;injection Ks as Ek;subst keys;rewrite S in St;injection St as Es;subst stride;rewrite O in Ord;injection Ord as Eo;subst order.
destruct Shape as[(-> &_)|(_&root&tag&Index&_)].
{ change(w2n i<0)in I;lia. }
destruct Index as(_&_&_&_&_&_&_&_&Rows).
destruct(Rows i I)as(q&Sel&L);rewrite Read in Sel;injection Sel as<-.
pose proof(N.le_trans _ _ _(N.lt_le_incl _ _(proj2(Live leaf L)))(proj2 Nx))as Bound.
set(len:=(2*half+1)*(8*lanes)).
assert(Seg:YZ(Build_table_instance tab size lanes(Build_table_arrays ks ns ord half))ks len)by(right;left;split;reflexivity).
assert(Roof:w2n ks+len<=w2n hp).
{ destruct R as(Base&_&Stride&Contents);exact(proj2(proj2(YcA s hp tab size _ _ Contents Base Stride ks len Seg))). }
assert(Space:w2n leaf*(8*lanes)+8*lanes<=len).
{ unfold len;rewrite<-N.mul_succ_l;apply N.mul_le_mono_r;change(w2n leaf<=2*half)in Bound;lia. }
assert(E:w2n(ks+leaf*n2w(8*lanes))%w=w2n ks+w2n leaf*(8*lanes)).
{ pose proof(w2n_lt hp).
rewrite<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w,Yq;[reflexivity|lia]. }
apply(YeeG hp dst(ks+leaf*n2w(8*lanes))%w lanes).
- apply aligned_iff;change(w2n(ks+leaf*n2w(8*lanes))%w mod 8=0);rewrite E.
apply aligned_iff in Al;change(w2n ks mod 8=0)in Al.
rewrite N.add_mod by discriminate;rewrite Al;replace(w2n leaf*(8*lanes))with((w2n leaf*lanes)*8)by ring;rewrite N.mod_mul by discriminate;reflexivity.
- rewrite Width;exact Small.
- rewrite E;change(w2n leaf<=2*half)in Bound;unfold len in Roof;nia.
- intros b n p width(-> & ->)D;specialize(Apart ks len p width Seg D).
unfold YU in*;rewrite E;change(w2n leaf<=2*half)in Bound;unfold len in Apart;nia.
Qed.

Import QaxV Qb9 Qbb Qbd QaQ QU QaR QaW QY Qae.
Import list.
Import pan_commonProps.

Theorem Yh16 {F}(s:state 64 F)bs tx msg fence first hp owns outer key dst:
Y7 s bs tx msg fence first owns ->Yo s hp ->
Yj s tx 32=Word outer ->YhY s outer key ->
Yan s bs 72(Yx dst) ->Ybe s hp dst ->
YII hp dst key.
Proof.
intros(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)H Field Key(_&Block)Ready.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YDw _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &Size&_)).
destruct(YDw _ _ _ 6%nat YaF Bl eq_refl)as(r&Ar& ((_&R) &Width&_)).
change(Yj s tx 32=Word(Yx src))in Tx;rewrite Tx in Field;injection Field as<-.
change(Yj s bs 72=Word(Yx r))in R.
assert(I:List.In src fresh)by(eapply List.nth_error_In;exact At).
assert(J:List.In r old)by(eapply List.nth_error_In;exact Ar).
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Read:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=dst)by(apply(Ya7 s hp hp r dst(proj1(proj1 Group r Read))Ready);congruence);subst r.
apply(Yh15 s hp src dst key(proj1(proj1 Group src Member))Key).
- change(Yau src=20)in Size;change(Yau dst=20)in Width;congruence.
- apply(proj2 Group dst src Read Member);rewrite !map_app in ND;apply NoDup_app_remove_r in ND as Outer.
intro E;apply(NoDup_app_disj(map Yx old)(map Yx fresh)Outer(Yx src));[rewrite<-E;now apply in_map|now apply in_map].
Qed.

Import string.
Import mlstring.
Import Ast.
Import QbnX Qara Qcp QQ QT QY QaH QpK.
End QbnY.

Module QbnZ.
Import list.
Import pan_commonProps.
Import QRc Qd5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K Qvo Qb59 QV4 QSj Qak Qa5 QeG Qkj QcF Qb7s Qara Q95 Qah QAy Qay2 Qb7t Qbj QbG Qcl Qar QZ QbnS QkX QbnW Qf3 QbnY QaxV Qb7A.
Theorem Yh17 {F}(s:state 64 F)bs pl rows count bo arr tx log buf msg fence first packet stop hp r:
let owns:=Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Y7 s bs tx msg fence first owns ->Yo s hp ->88<=w2n bs ->w2n buf+64<=w2n tx ->
Yan s bs 72(Yx r) ->Ybe s hp r ->
exists outer,Yj s tx 32=Word(Yx outer) /\Yau outer=20/\Ybe s hp outer/\
(forall b len,YZ outer b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\
(forall b len,YZ outer b len ->YU b len buf 64) /\Yav(YZ outer)r.
Proof.
intros owns(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)H Low Buf(_&Block)Ready.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YDw _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &Size&_)).
destruct(YDw _ _ _ 6%nat YaF Bl eq_refl)as(dst&Ar& ((_&Dst) &Width&_)).
change(Yj s tx 32=Word(Yx src))in Tx;change(Yj s bs 72=Word(Yx dst))in Dst.
assert(I:List.In src fresh)by(eapply List.nth_error_In;exact At).
assert(J:List.In dst old)by(eapply List.nth_error_In;exact Ar).
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Read:List.In dst((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=dst)by(apply(Ya7 s hp hp r dst Ready(proj1(proj1 Group dst Read)));congruence);subst dst.
assert(Ne:Yx r<>Yx src).
{ rewrite !map_app in ND;apply NoDup_app_remove_r in ND as Outer.
intro E;apply(NoDup_app_disj(map Yx old)(map Yx fresh)Outer(Yx src));[rewrite<-E;now apply in_map|now apply in_map]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold Ybq;right;right;right;right;right;auto).
assert(Buffer:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(proj1 Group src Member)as(Rs&Apart).
exists src;refine(conj Tx(conj Size(conj Rs(conj _(conj _(proj2 Group r src Read Member Ne)))))).
- destruct Rs as(Base&Width0&Wide&Live);intros b len C.
pose proof(YcA s hp _ _ _ _ Live Base Wide b len C)as B.
pose proof(Apart(n2w 88)_ b len Prefix C)as Order;unfold YU in Order;change(w2n(n2w 88:word 64))with 88 in Order;lia.
- intros b len C;pose proof(Apart buf 64 b len Buffer C);unfold YU in*;lia.
Qed.
End QbnZ.

Module Qbna.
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
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QRp.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qb2 Qgm QiM Qeb QDi.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QarR QJc Ql0 QdA QaE4.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q3R QRp Qcj Qaul QN1 QhV Qaw9 QaI Qaud QCS QTs Qatu Qats QZ Qac QaQ QU QaH.
Local Abbreviation index_body:= (Yh guestFn_idx_start_account).
Import Qec Qbj QaR Qfi Qdj Qa5 QZ QY QaG.
Lemma indexed_row_key_segment_frame {F}(s t:state 64 F)hp r key:
Ybe s hp r ->YhY s(Yx r)key ->
memaddrs t=memaddrs s ->
(forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->
YhY t(Yx r)key.
Proof.
intros Ready(i&count&keys&stride&ord&leaf&C&Lt&K&S&O&Read&E)Dom Keep.
assert(Header:YZ r(Yx r)88)by(left;auto).
destruct Ready as(Base&Width&Wide&Live).
destruct(YcA s hp _ _ _ _ Live Base Wide _ _ Header)as(_&_&HeadEnd).
assert(Field:forall off val,off+8<=88 ->Yan s(Yx r)off val ->Yan t(Yx r)off val).
{ intros off val B(D&V);split;[rewrite Dom;exact D|unfold Yj in*;rewrite(Keep _ _ _ Header);[exact V|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
set(arr:=table_arrays_at r)in*;set(cap:=YcZ arr).
destruct Live as(_&_&_&_&End&pos&next&live&slots& (_&_&_&Pos&_&_&_&_&_&Count&Order) &_).
destruct Count as(_&Count);destruct Order as(_&Order).
pose proof(proj2 C)as C0;pose proof(proj2 O)as O0;rewrite C0 in Count;injection Count as<-;rewrite O0 in Order;injection Order as Eq.
exists i,count,keys,stride,ord,leaf;split;[exact(Field 24 _ ltac:(lia)C)|split;[exact Lt|split;[exact(Field 32 _ ltac:(lia)K)|split;[exact(Field 8 _ ltac:(lia)S)|split;[exact(Field 48 _ ltac:(lia)O)|split;[|exact E]]]]]].
assert(Seg:YZ r ord((cap+1)*8))by(right;right;right;split;[exact Eq|reflexivity]).
rewrite(Keep _ _ _ Seg);[exact Read|].
unfold YB,Yfl;rewrite<-(n2w_w2n i)at 1 2;rewrite !word_mul_n2w,!Yq;unfold cap,arr in*;rewrite<-Eq in End;pose proof(w2n_lt hp);lia.
Qed.
End Qbna.

Module Qbnb.
Import list.
Import pan_commonProps.
Import QRc Qd5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K Qvo Qb59 QV4 QSj Qak Qa5 QeG QcF Qb7s Qara Q95 Qah QAy Qay2 Qb7t Qbj QbG Qcl Qar QZ QbnS QkX QbnW Qf3 QbnY QaxV Qb7A Qkj QlS QCS Qbna.
Definition YOR {F}(s t:state 64 F)tx:=
Yj t tx 32=Yj s tx 32/\
forall hp src,Ybe s hp src ->Yj s tx 32=Word(Yx src) ->Yb8(YZ src)s t.
Lemma Yh18 {F}(s t:state 64 F)bs tx msg fence first owns X:
Y7 s bs tx msg fence first owns ->Yjr s bs tx msg owns X ->
Yb8 X s t ->YOR s t tx.
Proof.
intros(h&os&fs&ws&P&Al&Lim&Block&Tx&Msg&Bound&End&Bs&Ts&Bl&Tr&Wa&G&_)Cov Keep.
specialize(Cov h os fs ws P Bl Tr Wa G).
assert(KeptWord:forall a,Yh9 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cov a C)as(b&n&O&W);exact(Keep b n a O W). }
split.
- unfold Yj;apply KeptWord;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
- intros hp src Rd Slot.
destruct(YDw _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(q&At& ((_&S) &_)).
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
change(Yj s tx 32=Word(Yx q))in S.
assert(src=q)by(apply(Ya7 s hp h src q Rd(proj1(proj1 G q Member)));congruence);subst q.
intros b len a Part W;apply KeptWord;right;right;right;exists src,b,len;auto.
Qed.
Lemma Yh19 {F}(s t:state 64 F)tx hp src:
YOR s t tx ->memaddrs t=memaddrs s ->be t=be s ->
Ybe s hp src ->Yj s tx 32=Word(Yx src) ->Ybe t hp src.
Proof.
intros(_&Keep)Dom Byte Ready Slot;pose proof(Keep hp src Ready Slot)as W.
destruct Ready as(Base&Width&Wide&Contents);refine(conj Base(conj Width(conj Wide _))).
exact(Yly s t hp hp(Yx src)(Yau src)(table_stride src)(table_lanes src)(table_arrays_at src)Contents(N.le_refl _)Width eq_refl Dom Byte W).
Qed.
Lemma Yh1A {F}(s t u:state 64 F)tx:
YOR s t tx ->memaddrs t=memaddrs s ->be t=be s ->YOR t u tx ->
YOR s u tx.
Proof.
intros First Dom Byte(Slot&Later);split;[exact(eq_trans Slot(proj1 First))|].
intros hp src Ready Field b len a Seg W.
exact(eq_trans(Later hp src(Yh19 s t tx hp src First Dom Byte Ready Field)(eq_trans(proj1 First)Field)b len a Seg W)(proj2 First hp src Ready Field b len a Seg W)).
Qed.
End Qbnb.

Module Qbnc.
Import QRc Qd5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K Qvo Qb59 QV4 QSj Qak Qa5 QeG Qkj QcF Qb7s Qara Q95 Qah QAy Qay2 Qb7t Qb7A Qbj QbG Qcl Qar QZ QbnS QkX QbnW Qf3.
Theorem Yh1B {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r:
let owns:=Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
88<=w2n bs ->w2n bs<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Yo s hp ->Yoj s hp bo bo bs r ->
forall b len,Yf1W s bs tx msg b len ->
(88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\YU b len buf 64/\
forall p size,YZ r p size ->YU b len p size.
Proof.
intros owns(Runtime&h&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions&Other)Low Order Buf Tx Hp Row.
assert(h=hp)by(unfold Yo in H,Hp;rewrite Hp in H;now injection H);subst h.
destruct Row as(_&Slot&_&_&_&R&_);pose proof(proj2 Slot)as Field.
destruct(Yzg s bs tx msg fence first hp owns Runtime Hp)as(os&fs&ws&Bl&Tr&Wa&Gr&_).
pose proof Runtime as(ht&os0&fs0&ws0&Ptr&A&Max&BL&TL&MF&Fst&Bound&_).
assert(ht=hp)by(unfold Yo in Ptr,Hp;rewrite Hp in Ptr;now injection Ptr);subst ht.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold Ybq;right;right;right;right;right;auto).
assert(Buffer:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
assert(Find:forall rr,List.Forall2(YaR s bs)(block_rows++[YaF])rr ->(forall q,List.In q rr ->Ybe s hp q) ->List.In r rr).
{ intros rr Bind Get;destruct(Ybl s bs _ _ YaF Bind Member)as(xs&q&ys&Eq& (_&FieldQ) &_).
assert(J:List.In q rr)by(rewrite Eq;apply in_elt);change(Yj s bs 72=Word(Yx q))in FieldQ.
assert(q=r)by(apply(Ya7 s hp hp q r(Get q J)R);congruence);now subst q. }
assert(InOld:List.In r(old++fresh))by(apply in_or_app;left;apply(Find old B);intros q J;apply(proj1(proj1 G q(in_or_app _ _ _(or_introl J))))).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;apply(Find os Bl);intros q J;apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl J))))))).
pose proof(proj2(proj1 Gr r InR))as Apart.
intros b len C;destruct(Yh12 s bs tx msg os fs ws ix b len Bl Tr Wa Name C)as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&J& -> & -> &Diff)]]]].
- split;[lia|split;[unfold YU;lia|intros p k S;exact(Apart bs 80 p k ltac:(left;left;left;left;auto)S)]].
- split;[lia|split;[unfold YU;lia|intros p k S;exact(Apart tx 72 p k ltac:(left;left;right;auto)S)]].
- split;[lia|split;[unfold YU;lia|]];intros p k S.
assert(Own:owns fence(w2n first-w2n fence))by(left;right;auto).
specialize(Apart fence _ p k Own S);unfold YU in*;lia.
- assert(Head:YZ ix(Yx ix)88)by(left;auto).
pose proof(Yda s hp ix _ _ Ready Head)as Bounds;split;[lia|split].
+pose proof(Scratch buf 64 _ _(conj eq_refl eq_refl)Head);unfold YU in*;lia.
+intros p k S;assert(K:YL8 bs tx(old++fresh)p k)by(right;right;exists r;auto).
pose proof(IXapart p k _ _ K Head);unfold YU in*;lia.
- assert(Head:YZ q(Yx q)88)by(left;auto).
destruct(proj1 Gr q J)as((Base&W&Wide&Live) &SepQ).
pose proof(YcA s hp _ _ _ _ Live Base Wide _ _ Head)as Bounds.
pose proof(SepQ(n2w 88)_ _ _ Prefix Head)as After;unfold YU in After;change(w2n(n2w 88:word 64))with 88 in After.
split;[lia|split].
+pose proof(SepQ buf 64 _ _ Buffer Head);unfold YU in*;lia.
+intros p k S;exact(proj2 Gr r q InR J ltac:(congruence)_ _ p k Head S).
Qed.
End Qbnc.

Module Qbnd.
Import list.
Import pan_commonProps.
Import QRc Qd5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K Qvo Qb59 QV4 QSj Qak Qa5 QeG QcF Qb7s Qara Q95 Qah QAy Qay2 Qb7t Qbj QbG Qcl Qar QZ QbnS QkX QbnW Qf3 QbnY QaxV Qb7A QbnZ Qbnb Qbnc Qkj.
Definition Yh1C {F}(s:state 64 F)bs tx msg b len:=
Yf1W s bs tx msg b len \/exists h src,Ybe s h src/\Yj s tx 32=Word(Yx src) /\YZ src b len.
Lemma Yh1D {F}(s t:state 64 F)bs tx msg(fence:word 64):
w2n tx+72<=w2n fence ->Yb8(Yh1C s bs tx msg)s t ->YOR s t tx.
Proof.
intros R Keep;split.
- unfold Yj;apply(Keep tx 72);[left;right;left;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
- intros hp src Ready Slot b len a Seg W;apply(Keep b len a);[right;exists hp,src;auto|exact W].
Qed.
Theorem Yh1E {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r:
let owns:=Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
88<=w2n bs ->w2n bs<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Yo s hp ->Yoj s hp bo bo bs r ->
forall b len,Yh1C s bs tx msg b len ->
(88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\YU b len buf 64/\
forall p size,YZ r p size ->YU b len p size.
Proof.
intros owns Tables Low Order Buf Tx H Row b len[Old|(h&q&Rd&Slot&Seg)].
- exact(Yh1B s bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r Tables Low Order Buf Tx H Row b len Old).
- pose proof Row as(_&SlotR&_&_&_&Ready&_).
destruct(Yh17 s bs pl rows count bo arr tx log buf msg fence first packet stop hp r(proj1 Tables)H Low Tx SlotR Ready)as(src&Field&_&R&Bounds&Away&Both).
assert(q=src)by(apply(Ya7 s h hp q src Rd R);congruence);subst q.
exact(conj(Bounds b len Seg)(conj(Away b len Seg)(fun p size C=>Both b len p size Seg C))).
Qed.
End Qbnd.

Module Qbne.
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
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QRp.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qb2 Qgm QiM Qeb QDi.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QarR QJc Ql0 QdA QaE4.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q3R QRp Qcj Qaul QN1 QhV Qaw9 QaI Qaud QCS QTs Qatu Qats QZ Qac QaQ QU QaH.
Local Abbreviation index_body:= (Yh guestFn_idx_start_account).
Theorem Yh1F {F}(initial x en:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
code initial=Yi ->reached QG.entry_call initial YdC x ->
reached YdC x index_body en ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yam x bs pl rows n bo arr tx log builder msg fence first ->
exists addr tab,Ya en(strlit "addr")addr/\Yj en tx 16=Word tab/\YhY en tab addr.
Proof.
intros C Start At Capture G.
destruct(YeCx YdC initial x en eq_refl eq_refl C Start At)as(caller&addr&Call&In&Arg&Entry).
destruct(YeDC YdC initial x caller addr iteration_index_scope C Start Call In)
as(b&item&finish&aw&i&value&Iter&Aw&T&I&Item&Origin&Exit).
pose proof(YeDI x b(YP _ _ C _ _ Start)Iter)as ->.
assert(Frame:Yl en=Yl x)by congruence.
destruct G as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&Rows&_&Group&_).
set(spec:=Build_record_table 16 20 24 32).
destruct(Ybl x tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs&r&ys&Eq& (_&Field) &Width&_).
change(Yj x tx 16=Word(Yx r))in Field.
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Ready.
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(Yl item)=memaddrs(Yl x));now rewrite Origin).
destruct(YeI6 x hp r Ready item Dom ltac:(intros b len a Seg Cell;change(memory(Yl item)a=memory(Yl x)a);now rewrite Origin))as(cnt&Count&RowsAt).
assert(E:aw=Yx r)by(pose proof(Capture aw Aw);congruence);subst aw.
destruct(Ybkh _ _ _ _ _ _ T I Count Item)as[Bad|(Less&Body)];[discriminate Bad|].
destruct(RowsAt i Less)as(keys&stride&ord&leaf&Keys&Str&Order&Read&_).
destruct(Ybke _ _ _ _ _ _ _ _ _ T I Keys Str Order Read Body)as(v&Id);injection Id as Addr _.
exists addr,(Yx r);split;[exact Arg|split;[change(Yj(Yl en)tx 16=Word(Yx r));rewrite Frame;exact Field|]].
change(YhY(Yl en)(Yx r)addr);rewrite<-Origin in Frame;rewrite Frame;change(YhY item(Yx r)addr).
exists i,cnt,keys,stride,ord,leaf;repeat first[split;[assumption|]|assumption].
Qed.
End Qbne.

Module Qbnf.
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
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QRp.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qb2 Qgm QiM Qeb QDi.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QarR QJc Ql0 QdA QaE4.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q3R QRp Qcj Qaul QN1 QhV Qaw9 QaI Qaud QCS QTs Qatu Qats QZ Qac QaQ QU QaH.
Local Abbreviation index_body:= (Yh guestFn_idx_start_account).
Import Qbna Qbne Qb2z QaR Qbj QaI QaA QY Qxb QeG Q65 Qatt QeH QYf QZ QbG QLb Qbi.
Theorem Yh1G {F}(initial x en u:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop:
let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah base packet stop in
mapped initial ->reached QG.entry_call initial YdC x ->
reached YdC x index_body en ->reached index_body en(Yrq false)u ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Y7 en bs tx msg fence first owns ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
w2n buf+64<=w2n tx ->
exists addr tab,Ya u(strlit "addr")addr/\Yj u tx 16=Word tab/\YhY u tab addr.
Proof.
intros base owns M Root At Miss Capture R Group KB Hi.
destruct(Yh1F initial x en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)Root At Capture R)as(addr&tab&Arg&Slot&Key).
destruct(YeD8 initial en u buf addr(proj1 M)(Yn _ _ _ _ _ _ Root At)Miss KB Arg ltac:(pose proof(w2n_lt tx);lia))as(Au&Write).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(YeoW en u bs tx msg fence first owns buf 64 Group Own ltac:(lia)Hi Write)as(Field&_).
destruct Group as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&Rows&_&G&_).
set(spec:=Build_record_table 16 20 24 32).
destruct(Ybl en tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs&q&ys&Eq& (_&E) &Width&_).
change(Yj en tx 16=Word(Yx q))in E;rewrite E in Slot;injection Slot as<-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 G q InQ)as(Ready&Apart).
exists addr,(Yx q);split;[exact Au|split;[exact(eq_trans Field E)|]].
apply(indexed_row_key_segment_frame en u h q addr Ready Key(YbD _ _ _ _ Miss)).
intros b len a Seg Cell;apply Write;destruct(Apart buf 64 b len Own Seg);unfold YB in Cell;[right|left];lia.
Qed.
End Qbnf.

Module Qbng.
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
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU Qb7L QiL Qcw.
Import SourceSemantics Parameters.
Import Qb3N Qb7M QTt QdE QbV QcB Qan Qaj Qai QaV QbKN QLb Qxb.
Import alignment.
Import QfH Qb66 Qb7D QbKO QbKP Qau.
Theorem Yh1H input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yrq false)s ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yby s msg ->
evaluate(Yrq false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\Yby t msg.
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YP _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yrx u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye7E false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhY g aw addr)by(change(YhY(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaH=Some(ValWord nib));now rewrite En).
pose proof(Yfqs input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
pose proof(Yfqu input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (YnK s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(YnK m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(Yn _ _ _ _ _ _ Full A)as AR.
split.
- exact(Frame z t Exit(Yf0D start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yae _ _ _ D)AR B Low Hi Align Key(Frame m a After Ready)Sa Alloc)).
- exact(YnK z t msg Exit(Yfqt start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yae _ _ _ D)AR B Low Hi Align Key(Frame m a After Ready)Sa Alloc)).
Qed.
End Qbng.

Module Qbnh.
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
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU Qb7L QiL Qcw.
Import SourceSemantics Parameters.
Import Qb3N Qb7M QTt QdE QbV QcB Qan Qaj Qai QaV QbKN QLb Qxb.
Import alignment.
Import QfH Qb66 Qb7D QbKO QbKP Qau QxP Qb7E QbKQ.
Theorem Yh1I input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yrq false)s ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
evaluate(Yrq false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YmK s t tx(YfM owns lo bs arr buf).
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YP _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yrx u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye7E false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhY g aw addr)by(change(YhY(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaH=Some(ValWord nib));now rewrite En).
pose proof(Yfqs input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
destruct(Yfqv input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as(Rd&Rw).
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
destruct(Yf0E start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Frame m a After Ready)Alloc)as(Ad&Aw).
set(wanted:=YfM owns lo bs arr buf).
assert(ReadObs:YmK g m tx wanted).
{ split;[exact Rd|intros w(Lo&_&_&_&b&n0&O&Cell);exact(Rw b n0 w O Cell Lo)]. }
assert(AllocObs:YmK a z tx wanted).
{ split;[exact Ad|intros w(_&Lw&R&Buf&_);apply Aw;[exact Lw|destruct R;auto]]. }
exact(Yvj s g t tx wanted(YGS s g tx wanted En)
(Yvj g m t tx wanted ReadObs(Yvj m a t tx wanted(YGS m a tx wanted After)
(Yvj a z t tx wanted AllocObs(YGS z t tx wanted Exit))))).
Qed.
End Qbnh.

Module Qbni.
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
Import Q6F QcK QfU Qa0 Q5d Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qdd Q65 QaP Qdt Qbu Qacn Qaqi QNZ Qbo Qab Qaqj QeG QdT Q57 Qarw Qarx QLb Quz QaN.
Section BuilderIndex.
Context {F:Type}(start:state 64 F)(buf addr slot:word 64)(P:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body true).
Definition Yh1J p:=forall s t rv,reached index_body start p s ->Ya s(strlit "kb")buf ->Ya s(strlit "addr")addr ->Ya s(strlit "key")slot ->
P(Yl s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->P(Yl t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,YBB p ->reached index_body start p s ->Ya s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s/\P(Yl t).
Hypothesis Miss:Yh1J(Yrq true).




End BuilderIndex.
End Qbni.

Module Qbnj.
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
Import Q6F QcK QfU Qa0 Q5d Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qdd Q65 QaP Qdt Qbu Qacn QNZ Qbo Qab Qaqj QeG QdT Q57 Qxb QLb Qaqi.
Theorem Yh1K {F}root(start s t:state 64 F)addr key buf rv:
code start=Yi ->reached root start(Yrq true)s ->
Ya s(strlit "addr")addr ->Ya s(strlit "key")key ->Ya s(strlit "kb")buf ->
evaluate(Yrq true,s)=(Some(panSem.Return rv),t) ->
exists getter mid pre last val,reached root start(YRo true)getter/\
Yl getter=Yl s/\Ya getter(strlit "addr")addr/\Ya getter(strlit "key")key/\
evaluate(YRo true,getter)=(Some(panSem.Return val),mid) /\
reached root start(YhF true)pre/\Yl pre=Yl mid/\
Ya pre(strlit "kb")buf/\Ya pre(strlit "addr")addr/\Ya pre(strlit "key")key/\evaluate(YhF true,pre)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\clock t=clock last/\clock last<=clock mid.
Proof.
intros C At Addr Key Buf Run;unfold Yrq in At,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
assert(Time:clock last<=clock mid)by(exact(evaluate_clock _ _ _ _ Tail)).
rewrite(YP _ _ C _ _ At)in Look.
cbn[Ye7D]in Look;cbn[extra.OPT_MMAP eval]in Args;rewrite Addr,Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YRo true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
eexists;exists mid;eexists;exists last,val;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|]]]]]]].
repeat split;try assumption;try(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption).
Qed.
End Qbnj.

Module Qbnk.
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
Import Q6F QcK QfU Qa0 Q5d Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qdd Q65 QaP Qdt Qbu Qacn Qaqi QNZ Qbo Qab Qaqj QeG QdT Q57 Qarw Qarx QLb Quz QaN.
Section BuilderIndex.
Context {F:Type}(start:state 64 F)(buf addr slot:word 64)(P Q:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body true).
Definition Yh1L p:=forall s t rv,reached index_body start p s ->Ya s(strlit "kb")buf ->Ya s(strlit "addr")addr ->Ya s(strlit "key")slot ->
P(Yl s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->Q(Yl t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,YBB p ->reached index_body start p s ->Ya s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s/\P(Yl t).
Hypothesis Hit:forall s,P s ->Q s.
Hypothesis Miss:Yh1L(Yrq true).
Lemma Yh1M p q:YBB p ->falls_through p=true ->Yh1L q ->Yh1L(Seq p q).
Proof.
intros Piece Fall Next s t rv At K A S Live Run;destruct(YaD _ _ _ _ _ Fall Run)as(mid&Put&Tail).
destruct(Key p s mid Piece(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K Put Live)as(L&G).
apply(Next mid t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold Ya;rewrite L;exact K|unfold Ya;rewrite L;exact A|unfold Ya;rewrite L;exact S|exact G|exact Tail].
Qed.
Lemma Yh1N retshape args g e:
Yh1L(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yrq true))).
Proof.
intros s t rv At K A S Live Run;destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(YP _ _(proj1 M)_ _ At)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(Yyj _ mid val(YP _ _(proj1 M)_ _ Enter)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yl pre=Yl s)by(exact Frame);rewrite Exit.
destruct(Ye7G _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit&Body)].
- rewrite H,Fr;exact(Hit _ Live).
- apply(Miss pre last rv Visit);[unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A|unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.

Theorem Yh1O {F}(start:state 64 F)(buf addr slot:word 64)(P Q:state 64 F->Prop):
mapped start ->
(forall p s t,YBB p ->reached(builder_index_body true)start p s ->Ya s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s/\P(Yl t)) ->
(forall s,P s ->Q s) ->Yh1L start buf addr slot P Q(Yrq true) ->
forall t rv,FLOOKUP(globals start)YbA=Some(ValWord buf) ->
Ya start(strlit "addr")addr ->Ya start(strlit "key")slot ->P(Yl start) ->evaluate(builder_index_body true,start)=(Some(panSem.Return rv),t) ->Q(Yl t).
Proof.
intros M Key Hit Miss t rv B A S Live Run.
assert(At:reached(builder_index_body true)start(builder_index_body true)start)by(apply reached_root).
cbn[builder_index_body]in At,Run.
all:destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
all:rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
all:change(FLOOKUP(globals start)YbA=Some x)in Read;rewrite B in Read;injection Read as<-.
all:rewrite Final;change(Q(Yl last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>
lazymatch type of Miss with Yh1L _ _ _ _ _ _ _=>
assert(Prefix:Yh1L start buf addr slot P Q q);
[|exact(Prefix en last rv Visit(YaS _ _ _) (Yat start(strlit "kb") (ValWord buf) (strlit "addr")addr ltac:(discriminate)A) (Yat start(strlit "kb") (ValWord buf) (strlit "key")slot ltac:(discriminate)S)Live Tail)]end end.
all:repeat first[solve[eapply Yh1N;[exact M|exact Hit|exact Miss]]|
eapply Yh1M;[exact Key|unfold YBB;auto 6|reflexivity|]].
Qed.
End Qbnk.

Module Qbnl.
Import Base.
Import words.
Import list.
Import panSem.
Import QaI QaR Qas QCS Qbna QaxV QaW Qbb QaH QZ QU Qaq Qad Qae QaQ QY Qac.
Open Scope N_scope.

Definition Yni {F}(s:state 64 F)tx addr:=
exists tab,Yj s tx 32=Word tab/\YhY s tab addr.

Lemma Yh1P {F}(s t:state 64 F)tx key:
Yl t=Yl s ->Yni s tx key ->Yni t tx key.
Proof.
intros E;change(Yni(Yl s)tx key ->Yni(Yl t)tx key);now rewrite E.
Qed.

Lemma Yh1Q {F}(s t:state 64 F)bs tx msg fence first owns buf addr:
Y7 s bs tx msg fence first owns ->owns buf 64 ->w2n buf+64<=w2n tx ->
Yni s tx addr ->memaddrs t=memaddrs s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
Yni t tx addr.
Proof.
intros(hp&old&fresh&warm&H&A&M&Bs&Tx&Rest)Own Before(tab&Slot&Key)Dom Keep.
destruct Rest as(_&_&_&_&_&_&Tr&_&Group&_).
destruct(YDw _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&V) &_)).
change(Yj s tx 32=Word(Yx src))in V;rewrite Slot in V;injection V as Eq;subst tab.
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
destruct(proj1 Group src Member)as(Ready&Apart).
exists(Yx src);split.
- unfold Yj in*;rewrite Keep;[exact Slot|right;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
- apply(indexed_row_key_segment_frame s t hp src addr Ready Key Dom).
intros b len a Seg Cell;pose proof(Apart buf 64 b len Own Seg)as Away;apply Keep;unfold YB in Cell;unfold YU in Away;lia.
Qed.
End Qbnl.

Module Qbnm.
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
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU Qb7L QiL Qcw.
Import SourceSemantics Parameters.
Import Qb3N Qb7M QTt QdE QbV QcB Qan Qaj Qai QaV QbKN QLb Qxb Qbnf Qb7G Qaue Q65 QeG QhV.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import alignment.
Import QfH Qb66 Qb7H Qbng QxP Qbnh Qbni Qbnj Qbnk Qbnl.
Theorem Yh1R {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot ret(wanted:word 64->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
let Inv:=fun u=>(Tables u/\Yby u msg) /\YmK en u tx wanted in
mapped en ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ya en(strlit "key")slot ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
Tables en ->Yby en msg ->Yni en tx addr ->
(forall s z v,reached index_body en(YRo true)s ->Ya s(strlit "addr")addr ->Ya s(strlit "key")slot ->
Inv s ->Yni s tx addr ->evaluate(YRo true,s)=(Some(panSem.Return v),z) ->Inv z) ->
(forall s z v,reached index_body en(YhF true)s ->Ya s(strlit "kb")buf ->
Ya s(strlit "addr")addr ->Ya s(strlit "key")slot ->Inv s ->evaluate(YhF true,s)=(Some(panSem.Return v),z) ->Inv z) ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->Inv t.
Proof.
intros owns Tables Inv M KB Ad K Low Hi Away Init Stable Origin Get Alloc Run.
assert(Transfer:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E((T&Sep) &O);split;[split;[exact(Yrx u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E T)|exact(YnK u v msg E Sep)]|].
exact(Yvj en u v tx wanted O(YGS u v tx wanted E)). }
assert(Id:forall a:state 64 F,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(Transfer(Yl t)t(eq_sym(Id t))).
set(P:=fun u=>Inv u/\Yni u tx addr).
assert(Pframe:forall u v,Yl v=Yl u ->P u ->P v).
{ intros u v E(T&O);exact(conj(Transfer u v E T)(Yh1P u v tx addr E O)). }
refine(Yh1O en buf addr slot P Inv M _ _ _ t ret KB Ad K(Pframe en _(Id en)(conj(conj(conj Init Stable)(YGS en en tx wanted eq_refl))Origin))Run).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ M Reach)as Ma.
split;[exact(proj1(YLk a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Pframe b _(Id b));destruct(Pframe(Yl a)a(eq_sym(Id a))Ta)as(((T&S) &O) &Ix).
destruct(Yf0G a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi T Ev)as(Tb&Fd&Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
split;[|exact(Yh1Q a b bs tx msg fence first owns buf addr(proj1 T)Buf Hi Ix(proj1(evaluate_invariants _ _ _ _ Ev))Words)].
split;[exact(conj Tb(Yf0H a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi T S Ev))|].
apply(Yvj en a b tx wanted O);split;[exact Fd|intros w X;exact(Words w(Away w X))].
- intros u(I&_);exact I.
- intros a b v Reach Key A S Ta Ev.
destruct(Yh1K index_body en a b addr slot buf v(proj1 M)Reach A S Key Ev)
as(g&mid&pre&last&val&G&Fg&Ag&Kg&Rg&Site&Fp&Bp&Ap&Sp&Rp&Fb&_).
apply(Transfer b _(Id b));apply(Transfer last b Fb).
refine(Alloc pre last v Site Bp Ap Sp _ Rp);apply(Transfer mid pre Fp).
destruct(Pframe(Yl a)g(eq_trans Fg(eq_sym(Id a)))Ta)as(Tg&Ig);exact(Get g mid val G Ag Kg Tg Ig Rg).
Qed.
End Qbnm.

Module Qbnn.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Qaqe Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV QLb QeG QbnT Qb6A Qkj QxP.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import Qbnm Qbnl.
End Qbnn.

Module Qbno.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qc8 Qara QeP Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL QfW Qarr QuD.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YD2;eassumption]]. Qed.
Import Qa5 QbnX QVm.
Theorem Yh1S input ctxt s0 k sys s t lower bs bo out hp r key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_pre_tx_storage)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yoj s hp bo out bs r ->YaP s hp r ->
w2n bs+80<=w2n(Yx r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->
YII hp r key ->
(forall before mid q,reached(Yh guestFn_get_pre_tx_storage)s Yco before ->Yoj before mid bo out bs q ->Yx q=Yx r ->YEr before(YET bs q)) ->
Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop q,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx q=Yx r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaP t stop q/\Yoj t stop bo out bs q.
Proof.
intros D start Sys At U P Row Link Before Bo Out H Al Hi Floor Key Cache A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(Ye1W(Yh guestFn_get_pre_tx_storage)s s t key rv(reached_root _ _) (proj1 Ms)A Run)
as[Frame|(en&fin&before&last&val&Visit&Entry&Addr&Mark&Back&_&Reach&Read&Exit)].
- exists hp,r;split;[change(Yo(Yl t)hp);now rewrite Frame|split;[exact Al|split;[lia|split;[reflexivity|]]]].
split;[now left|];split;[exact(Yh3 s t hp r Frame Link)|exact(Y50 s t hp bo out bs r Frame Row)].
- pose proof(Y50 s en hp bo out bs r Entry Row)as RowEn.
pose proof(Yh3 s en hp r Entry Link)as LinkEn.
change(Yo(Yl s)hp)in H;change(mapped(Yl s))in Ms;rewrite<-Entry in H,Ms.
destruct(Yh14 en fin hp bs bo out r key val RowEn LinkEn Before Bo Out H Al Hi Ms Key Addr Mark)
as(mid&q&Ptr&Am&Span&Address&Loc&New&Kept).
pose proof(Y50 fin before mid bo out bs q Back Kept)as Ready.
pose proof(Yh3 fin before mid q Back New)as Linked.
change(Yo(Yl fin)mid)in Ptr;rewrite<-Back in Ptr.
pose proof(Yn _ _ _ _ _ _ At Reach)as Site.
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate((Yh guestFn_get_pre_tx_storage),s)))<=clock(snd(evaluate(Yco,before)))).
{ exact(reached_return_clock _ _ _ _ Reach). }
change(evaluate((Yh guestFn_get_pre_tx_storage),s)=(Some(panSem.Return rv),t))in Run;rewrite Run,Read in C;cbn in C;lia. }
destruct(Ye7A input ctxt s0 k sys before last lower bs bo out mid q rv D
Sys Site U P Ready Linked Ptr Am(proj2 Span)Floor ltac:(now rewrite Address) (Cache before mid q Reach Ready Address)Read End)
as(stop&HP&Align&Bound&L&R).
exists stop,q;split;[change(Yo(Yl t)stop);now rewrite Exit|split;[exact Align|split;[lia|split;[exact Address|]]]].
split;[exact Loc|];split;[exact(Yh3 last t stop q Exit L)|exact(Y50 last t stop bo out bs q Exit R)].
Qed.
End Qbno.

Module Qbnp.
Import Qaxq.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO.
Import Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk.
Import Qf2 QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qcl QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QcW Qbj QaI Qara QeP Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL QfW Qarr QuD Qaru Qarh Qarg Qarl Qarm Qaqe Qarn QaeI Qeu QdT Qih Qoh Qg1 QbD QaO QlC QbI Qva QaD QcD QaP QbJ QaG QgT Qfl Qdd Qbf QaK Qbi Qlf QgV QgS Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p Qlb QaY0 QkH QlA QaZ Qhq QaY1 QaY2 QfV QaCE QarS QMJ Qyw QbR QkX Qfi QlS Qatp Qau8 Qc5 Qgv QqY Qbc QbL Q6F QcK QfU Qa0 Q5d Qoe QdY QsC Qaqg Qll Qsx Qf0 Qbo Q4i Qfd Q65 Qdt Qbu Qacn Qaqi QNZ Qaqj QeG Q57 Qars Qxb Qasq Qck QzS Qau6 QFJ Qau7 Qasr Qarv QLb Quz QKg Qarw QaYG QpK QZe QeS QnF Qim QbK Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip QeJ QdU Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD Qap QpE Qp9 QfI QcX Qn3 Ql8 Qjm Qa6 Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY QfM Qsh QbX Qqh Qor QqD QMm Ql3 Qq2 Qft QzJ QDm QEd QDC QmA Qhm QTv Qit QaE QjK QLF Qo0 QPL QUK QU1 QyP QSQ Qtv QFT QvF QRL QUq QT2 QR6 QVq Qsk QU5 Qiw QKJ Q8i QrC Qa0a Qa0L Q4Z Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q7v Q3M Qwl Qo9 Qa11 Qe5 Qa0W QfG QzH QaHk QfF QaE1 QOI Qvy QaE2 Q3f QaE3 QWv QaER QgM QF2 Qqu Q8z QaES Qn8 QaCL QXl QaET QBI Qgj Qqr QpF Qlt QvH Qno Qve Qfk QiB QzI Qdn Q7D Q8B QHj Q73 QkZ Q4K Q8C QaNj QjD Qb9 Qcj Qkj QwI Qnv QeX QbS Qmk QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 QoT QyD QO0 QKT Quy QR4 QRt QSd QSe Qys QLq Qsp QPj QRX QxG QSI QsT QSf QTf QlP QJn QTb QgD QQc QIX QKe QTq QTi QTc QSV QyE QB7 Qkk QHQ QVG QVH QCJ QTE QV2 QWm QWb QoX QDq QW9 QV3 QW0 QabT QRZ QXI Q3h QUT QabZ Qabd Qaba QoK Qn4 Qeg QPF Qt6 QP3 QRI QHD Qa4 QsB QQB QaAr QaAz QaJS QaJb QMS QaJZ QaJc QaJd QaJe QaJg QaAx QaJf QaAu QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QaZP QaZQ QaZR QX4 QaJm QaJp QaZT QaZS QaZU QaBs Q5C Qaar Qaat Qaau QWa QaZn QaZi QaZb QaZe Qaav QaJT Qaaw Qaax Qab0 Qgx Qcz Qky QjW QaXF Qiq QSL QmY QDh QIU QaXx Qah4 QqU Qaxi Qaxk Qaxm Qaxo QcL Qaxl Qaxp QaNI QAK Qvg Qph Qpe QLa QK5 QpJ Qxp QLT QLN Q8x Qcx Qann Qcd QaXV Qbh Qm1 Q7I QaWv QuS QNQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation get_body:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).

Local Lemma cache_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YD2;eassumption]]. Qed.

 
Import Qaxr QVm QbnX Qbno.








 
End Qbnp.

Module Qbnq.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Qaqe Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV QLb QeG QbnT Qb6A Qkj QxP.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QbnU Qb71 Qb6i Qjz QBf Qx5 Qkj QcL Qaxi Qes QuD Qarp Qara Qaro Qay3 Qaxr Qpv QrJ Qpq QPP Qcp Qb7F Qb72 Qb73 QbnV Qd7.
End Qbnq.

Module Qbnr.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdf QaA Qpq QbR Qxb Qes QeG Qar Qcv QY QT Qah Q95 QU QdV QrJ Qau QbG Qan QbNL Qaj QfH QxP QCS Qbnm Qbnl QfQ QQ Qaro QcB Qab Qai Qpv Q2b Qao QJ QaV QLv Qb67 QeH Qjz QBf Qb6A QVm Qara Qcq Qaa QGO Qaq Qas QG Qb69 Qaqe Qx5 Qaxr Qkj Qaxi Qb71 Qb9B Qarp Qad Qcp Qae QcL.
Open Scope N_scope.

Local Abbreviation YgP:=(YhF true).
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
 
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ye1X.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Yco)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh1T input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X(wanted:word 64->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->
(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) ->
YEr s X ->Tables s ->Yby s msg ->Yjr s bs tx msg owns X ->
YwN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->forall b n,YZ ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n/\YB b n a) ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Tables t/\Yby t msg) /\YmK s t tx wanted.
Proof.
intros owns Tables Decl start Sys At U Pair H Al Low Limit Nib Bounds Cache Ts Stable Cover Dc Ic Wc Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YR guestAst _ s0 Decl)).
pose proof(Yae _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yho Yco s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:Ygd s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(Yco,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yo in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Yco,s)(proj1 Ms)AtKey _ _ Run). }
assert(Words:forall b n a,X b n ->YB b n a ->memory t a=memory s a).
{ intros b len a Part W;destruct(Bounds b len Part)as(B&Size&End&Sponge&Nibbles);pose proof W as(L&E).
apply(Yf5Q input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
split;[split|split].
- apply(Yei t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h p r z=>forall b k,Yeo t h dir p r z b k ->X b k)).
exact(Yeyc s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X Ms Dc H P Al' Span Cover Ic Names D Byte Words).
- exact(Yeye s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yag false)ltac:(cbn;tauto))D Byte Cover Ic Words).
- exact(Yeyd s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.

Theorem Yh1U {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp ret X(wanted:word 64->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YgP s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall b n,X b n ->YU b n buf 64) ->YDR s hp buf X ->
Tables s ->Yby s msg ->Yjr s bs tx msg owns X ->
YwN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->forall b n,YZ ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n/\YB b n a) ->
evaluate(YgP,s)=(Some(panSem.Return ret),t) ->
(Tables t/\Yby t msg) /\YmK s t tx wanted.
Proof.
intros owns Tables M Base Root H Al Limit Low Buf End Align K Bounds Away Live Ts Stable Cover Dc Ic Wc Run.
destruct(Yeyg initial s t hp buf ret bs tx msg fence first owns X M Base Root H Al Limit Low Buf End Align K Bounds Away Live(proj1 Ts)Cover Run)as((top&P&Al' &Span&Ix) &Runtime&Words).
pose proof(path_mapped _ _ _ _ M Root)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof(storage_allocation_frame_keys)as All;apply List.forallb_forall with(x:=k)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&At);exact(Yap _ _ Closed(YgP,s)(proj1 Ms)At _ _ Run). }
split;[split|split].
- apply(Yei t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h p r z=>forall b k,Yeo t h dir p r z b k ->X b k)).
exact(Yeyc s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X Ms Dc H P Al' Span Cover Ic Names D Byte Words).
- exact(Yeye s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yag false)ltac:(cbn;tauto))D Byte Cover Ic Words).
- exact(Yeyd s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.

Theorem Yh1V input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower ret(wanted:word 64->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_pre_tx_storage)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
sourceBase<=w2n bs ->Tables s ->Yby s msg ->Ya s(strlit "addr")addr ->Yj s tx 32=Word outer ->YhY s outer addr ->
(forall a,wanted a ->exists b n,owns b n/\YB b n a) ->
(forall u hp,reached(Yh guestFn_get_pre_tx_storage)s Yco u ->Tables u ->Yo u hp ->
exists nib X,FLOOKUP(globals u)YaH=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\
YEr u X/\Yjr u bs tx msg owns X/\
YwN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
(forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yx ix)) ->
YaB u hp ix ->forall b n,YZ ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n/\YB b n a)) ->
evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Tables t/\Yby t msg) /\YmK s t tx wanted.
Proof.
intros owns Tables D start Sys At U Pair Low Initial Sep Arg Slot Row Owned Cache Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
refine(Yfzh s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer ret wanted Ms Initial Sep Arg Slot Row Owned _ Run).
intros u v Reach Local Tu Su Tail.
pose proof(proj1 Tu)as(hp&os&fs&ws&H&Al&Limit&Before&Tx&Fence&After&Bound&_).
destruct(Cache u hp Reach Tu H)as(nib&X&Nib&Bounds&Sites&Cover&Dc&Ic&Wc).
pose proof(YaO _ _ _ _ Reach)as Time;rewrite Run,Tail in Time;cbn[snd]in Time.
exact(Yh1T input ctxt s0 k sys u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X wanted D Sys(Yn _ _ _ _ _ _ At Reach)U Pair H Al ltac:(lia)Limit Nib Bounds Sites Tu Su Cover Dc Ic Wc Tail ltac:(lia)).
Qed.

Theorem Yh1W input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret(wanted:word 64->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
FLOOKUP(globals en)YbA=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ya en(strlit "key")slot ->
Tables en ->Yby en msg ->
(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n/\YB b n a) ->
Yni en tx addr ->
(forall u hp,reached index_body en Yco u ->Tables u ->Yo u hp ->
exists nib X,FLOOKUP(globals u)YaH=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\
YEr u X/\Yjr u bs tx msg owns X/\
YwN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
(forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yx ix)) ->
YaB u hp ix ->forall b n,YZ ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n/\YB b n a)) ->
(forall u hp,reached index_body en(YhF true)u ->Tables u ->Yo u hp ->
exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\
(forall b n,X b n ->YU b n buf 64) /\YDR u hp buf X/\Yjr u bs tx msg owns X/\
YwN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
(forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yx ix)) ->YaB u hp ix ->forall b n,YZ ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n/\YB b n a)) ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Tables t/\Yby t msg) /\YmK en t tx wanted.
Proof.
intros owns Tables D start Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(Yh1R en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot ret wanted(path_mapped _ _ _ _ M Root)KB A K BsHi BufHi Away Init Sep Source _ _ Run).
- intros g z v G Arg Key((Tg&Sg) &Og) (outer&Slot&Row)Get.
pose proof(YaO _ _ _ _ G)as Time;rewrite Run,Get in Time;cbn[snd]in Time.
destruct(Yh1V input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(Yn _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg Slot Row Owned
(fun u hp Path=>Cache u hp(Yn _ _ _ _ _ _ G Path))Get ltac:(lia))as(Post&O).
exact(conj Post(Yvj en g z tx wanted Og O)).
- intros u z v Site Key Arg Slot((Tu&Su) &Ou)Alloc.
pose proof(proj1 Tu)as(hp&os&fs&ws&H&Pal&Limit&Before&Tx&Fence&After&Bound&_).
destruct(Fresh u hp Site Tu H)as(X&Bounds&Aside&Live&Cover&Dc&Ic&Wc).
destruct(Yh1U start u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp v X wanted M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Root Site)H Pal Limit ltac:(lia)ltac:(unfold sourceBase in Low;lia)ltac:(lia)Al Key Bounds Aside Live Tu Su Cover Dc Ic Wc Alloc)as(Post&O).
exact(conj Post(Yvj en u z tx wanted Ou O)).
Qed.
End Qbnr.

Module Qbns.
Import Qbnq.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Qaqe Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV QLb QeG QbnT Qb6A Qkj QxP.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QbnU Qb71 Qb6i Qjz QBf Qx5 Qkj QcL Qaxi Qes QuD Qarp Qara Qaro Qay3 Qaxr Qpv QrJ Qpq QPP Qcp Qb7F Qb72 QbnV Qd7 Qvo QbnW Qb73 Qb6s.
End Qbns.

Module Qbnt.
Import Qf3 Qio QaO.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Qaqe Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV QLb QeG QbnT Qb6A Qkj QxP.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QbnU Qb71 Qb6i Qx5 Qkj QcL Qaxi Qes QuD Qarp Qaro Qay3 Qaxr Qpv QrJ Qpq QPP Qcp Qb7F Qb72 Qb73 QbnV Qd7 Qvo QXz Qjz QBf Qara.
Lemma Yh1X {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp r:
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yoj en hp bo bo bs r ->
forall b len,YZ r b len ->w2n bs+80<=w2n b.
Proof.
intros(_&top&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&_) (_&Slot&Low&Cap&_&Ready&_)b len Piece.
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl en bs _ _ YaF B Member)as(xs&q&ys&Eq&Bind&_).
assert(InR:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 G q InR)as(Rq&Aq).
assert(E:Yx r=Yx q)by(pose proof(proj2 Slot)as S;pose proof(proj2 Bind)as V;change(Yj en bs 72=Word(Yx q))in V;congruence).
assert(r=q)by(exact(Ya7 en hp top r q Ready Rq E));subst q.
set(regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Pref:regular(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;right;right;right;right;right;auto).
pose proof(Aq _ _ b len Pref Piece)as Dis;unfold YU in Dis;change(w2n(n2w 88:word 64))with 88 in Dis.
destruct Ready as(Base&Width&Wide&Content);pose proof(YcA en hp _ _ _ _ Content Base Wide b len Piece)as Range;lia.
Qed.
End Qbnt.

Module Qbnu.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qc8 Qara QeP Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL QfW Qarr QuD.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YD2;eassumption]]. Qed.
Import Qa5.
End Qbnu.

Module Qbnv.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Example storage_allocation_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k YNa)(functions guestAst) &&keeps_key k YNa YgP)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QjI QeP QRc Qd5 QV4 Qcp Qara Qaro QlS.
Theorem Yh1Y {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X bo out r:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YgP s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall b n,X b n ->YU b n buf 64) ->YDR s hp buf X ->
Y7 s bs tx msg fence first region ->Yjr s bs tx msg region X ->
Yoj s hp bo out bs r ->YaP s hp r ->
evaluate(YgP,s)=(Some(panSem.Return ret),t) ->
exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\YaP t top r/\Yoj t top bo out bs r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Row Link Run.
destruct(Yeyg initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)
as((top&Pt&AlT&Span&Ix) &Runtime&Words).
destruct(Yzg s bs tx msg fence first hp region Tables H)as(os&fs&ws&B&T&W&Group&_).
assert(Keep:forall a,Yh9 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H B T W Group a C)as(p&len&R&Cell);exact(Words p len a R Cell). }
destruct Row as(Bs& (D&Old) &BL&BH&Lo&R&Str&Outside&Miss&Sep).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF B Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yj s bs 72=Word(Yx q))in Field.
assert(q=r)by(apply(Ya7 s hp hp q r(proj1(proj1 Group q J))R);congruence);subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(L:YaP t top r).
{ apply(Yqr t hp top r(proj1 Span));apply(Yep s t hp r Link Dom Byte).
intros b len a Seg Cell;apply Keep;right;right;right;exists r,b,len;auto. }
exists top;refine(conj Pt(conj AlT(conj Span(conj L _)))).
pose proof Runtime as(h&oo&ff&ww&Ptr&A&Max&BLt&Tx&Fence&After&Bound&BsT&_).
refine(conj BsT(conj(conj _ _) (conj BL(conj _(conj Lo(conj(proj1 L)(conj Str(conj Outside(conj Miss Sep))))))))).
- rewrite Dom;exact D.
- unfold Yj in Old|-*;rewrite Keep;[exact Old|left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- lia.
Qed.
End Qbnv.

Module Qbnw.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qc8 Qara QeP Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL QfW Qarr QuD QLb Qart Qaru Qxb QbR Qarw QeG.
Definition builder_index_body(storage:bool):=Yh(if storage then guestFn_idx_start_storage else guestFn_idx_start_account).
Import Qbnu Qbnv QaR QGO Qkj.
End Qbnw.

Module Qbnx.
Import Qbnn Qbnl Qbnp QVm QbnY QCS.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Qaqe Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV QLb QeG QbnT Qb6A Qkj QxP.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QbnU Qb71 Qb6i Qjz QBf Qx5 Qkj QcL Qaxi Qes QuD Qarp Qara Qaro Qay3 Qaxr Qpv QrJ Qpq QPP Qcp Q95.
End Qbnx.

Module Qbny.
Import Qbnn Qbnl Qbnp QVm QbnY QCS.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Qaqe Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV QLb QeG QbnT Qb6A Qkj QxP.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QbnU Qb71 Qb6i Qjz QBf Qx5 Qkj QcL Qaxi Qes QuD Qarp Qara Qaro Qay3 Qpv QrJ Qpq QPP Qcp Q95 Qvo Qb7s Qb7t Qbnw Qbnx Qaxr Qau.
End Qbny.

Module Qbnz.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QbR Qes Qcv QT Qah QU Qaxq Qno Qau Qan Qaj Qdy QfQ QQ Qab Qai Qc8 Q2b QfW Qao QJ Qac Qara Qarr Qcq QlS Qoh Qaa QaI QN Qaq Qas QG Qaqe Qaxr Qkj Qaxi Qarp Qad Qa5 Qaxp Qae QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation get_body:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).

Local Lemma cache_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YD2;eassumption]]. Qed.

 
Theorem Yh1Z input ctxt s0 k sys u v lower bs bo out hp r key rv(P:word 64->N->Prop)ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys get_body u ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yoj u hp bo out bs r ->
Yo u hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->
(forall b n,P b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n bs<=w2n b) ->Yav P r ->
sourceBase<=w2n ws ->YbU u hp ws item ->Yav P item ->
(forall b n,YW4 ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yav(YW4 ws item)r ->
(forall before cache h,reached get_body u Yco before ->Yo before h ->w2n h<=w2n Yz ->
lower<=clock(snd(evaluate(Yco,before))) ->YbU before h ws item ->
reached Yco before YvM cache ->exists h',Yo cache h' /\YbU cache h' ws item) ->
Ya u(strlit "addr")key ->evaluate(get_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
(exists stop,Yo v stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz) /\
forall b n a,P b n ->YB b n a ->memory v a=memory u a.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Bounds Apart
WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Mu.
split.
{ destruct(Yho get_body u v(w2n hp)rv(proj1 Mu)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Span).
pose proof(Qau.Yae _ _ _ D)as Base.
assert(Range:Ygd u).
{ exists hp;split;[exact H|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);pose proof(proj1(proj2(proj2(proj2 Row))));split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(get_body,u)(Yn _ _ _ _ _ _ Sys At)eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Pt&_&_&Align).
unfold Yo in Ptr;rewrite Ptr in Pt;injection Pt as<-.
exists stop;auto. }
intros b n a Pb Cell.
destruct(Ye1W get_body u u v key rv(reached_root _ _)(proj1 Mu)A Run)
as[Frame|(en&fin&before&last&rv' &Visit&Entry&Addr&Mark&Back&_&Reach&Read&Exit)].
- exact(f_equal(fun x=>memory x a)Frame).
- pose proof(Y50 u en hp bo out bs r Entry Row)as RowEn.
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
pose proof RowEn as(Bs&Slot&_&_&_&Ready&_).
destruct(YoQ en fin bs(Yx r)rv'(proj1 Men)Bs Slot Mark)as(en2&fin2&val&k2&E2&X2&_&T&K&V&SetRun).
assert(Ready2:Ybe en2 hp r).
{ destruct Ready as(L&W&Wd&C);split;[exact L|split;[exact W|split;[exact Wd|]]].
apply(Yly en en2 hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl).
- change(memaddrs(Yl en2)=memaddrs(Yl en));rewrite E2;reflexivity.
- change(be(Yl en2)=be(Yl en));rewrite E2;reflexivity.
- intros b0 n0 c0 _ _;change(memory(Yl en2)c0=memory(Yl en)c0);rewrite E2;reflexivity. }
assert(H2:Yo en2 hp)by(change(Yo(Yl en2)hp);rewrite E2;exact Hen).
assert(M2:mapped en2)by(change(mapped(Yl en2));rewrite E2;exact Men).
assert(SetKeep:forall(Q:word 64->N->Prop),(forall b n,Q b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yav Q r ->
forall b n a,Q b n ->YB b n a ->memory fin a=memory en a).
{ intros Q QB QA b0 n0 a0 Qb Ca;destruct(QB b0 n0 Qb)as(Q1&Q2&Q3).
change(memory(Yl fin)a0=memory(Yl en)a0);rewrite X2,<-E2;change(memory fin2 a0=memory en2 a0).
exact(Ykj en2 fin2 hp r k2(n2w 1)val Ready2 H2 Hi M2 T K V SetRun b0 n0 a0 Q1 Q2 Q3
(proj1(Yfg Q r)QA b0 n0 Qb)Ca). }
assert(Rec:memory fin a=memory en a).
{ refine(SetKeep P _ Apart b n a Pb Cell);intros b0 n0 Q;destruct(Bounds b0 n0 Q)as(Q1&Q2&Q3&_);lia. }
destruct(Yho(Yh guestFn_record_pre_state_read)en fin(w2n hp)rv' (proj1 Men)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hen(conj(N.le_refl _)Hi)))Mark)as(mid&Ptr&Span).
assert(BeforeBs:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl before))(strlit "bs")=Some(ValWord bs));rewrite Back.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yap _ _(proj1 Qc8.block_pointer_after_init)(Yh guestFn_record_pre_state_read,en)(proj1 Men)eq_refl _ _ Mark);exact Bs. }
change(Yo(Yl fin)mid)in Ptr;rewrite<-Back in Ptr.
pose proof(Yn _ _ _ _ _ _ At Reach)as Site.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Mb.
assert(WsG:FLOOKUP(globals fin)(strlit "ws")=FLOOKUP(globals en)(strlit "ws")).
{ change(FLOOKUP(globals(Yl fin))(strlit "ws")=FLOOKUP(globals(Yl en))(strlit "ws"));rewrite X2,<-E2.
exact(Yap _ _(proj1 cache_setter_retains_ws)(Yh guestFn_htab_set,en2)(proj1 M2)(proj2 cache_setter_retains_ws)_ _ SetRun). }
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Byte&_).
assert(WB:YbU before mid ws item).
{ apply(YwB fin before mid ws item Back).
apply(YeOU en fin hp mid ws item(YwB u en hp ws item Entry WC)(proj1 Span)Dom Byte WsG).
exact(SetKeep _ CacheBounds CacheApart). }
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate(get_body,u)))<=clock(snd(evaluate(Yco,before))))by exact(cache_return_clock _ _ _ _ Reach).
rewrite Run,Read in C;cbn in C;lia. }
assert(EndB:lower<=clock(snd(evaluate(Yco,before))))by(rewrite Read;exact End).
assert(Sites:YEr before P).
{ apply(YeOT start before P lower M(Qau.Yae _ _ _ D)U Pr(Yn _ _ _ _ _ _ Sys Site)EndB Mb).
intros cache AtC;destruct(Entries before cache mid Reach Ptr(proj2 Span)EndB WB AtC)as(h' &Hc&Wc).
exists ws,(Yx item);split;[exact WsLow|exists h',item;exact(conj Hc(conj eq_refl(conj Wc CacheSep)))]. }
destruct(Bounds b n Pb)as(B88&B24&Bhp&Bbs).
assert(Suffix:memory last a=memory before a).
{ refine(storage_suffix_word input ctxt s0 k sys before last rv bs mid a lower P D Sys Site U Pr Ptr(proj2 Span)BeforeBs Floor _ _ Sites Read End).
- unfold YB in Cell;lia.
- exists b,n;split;[exact Pb|split;[exact Cell|split;[exact B88|split;[exact B24|lia]]]]. }
rewrite(f_equal(fun x=>memory x a)Exit:memory v a=memory last a),Suffix.
rewrite(f_equal(fun x=>memory x a)Back:memory before a=memory fin a),Rec.
exact(f_equal(fun x=>memory x a)Entry).
Qed.
End Qbnz.

Module Qbo0.
Import QdT.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QaB Qbnz QbR Q65 Qes Qarw QeG QY QT Qah QU Qau Qan QZ Qaj Quz QaN QQ QLb Qaro Qab Qai ProtectedGlobal Q2b QJ Qac Qara Qarr Qfd QlS Qaa QaI QN QaZ Qaq Qas QG Qaqe Qb4N Qaxr Qkj Qaxi Qaxk Qad Qa5 QcK Qae QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation get_body:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).

Theorem Yh1a {F}(s t:state 64 F)p buf hp bs bo out r:
YBB p ->mapped s ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
Yoj s hp bo out bs r ->Yo s hp ->
(forall b n,YET bs r b n ->YU b n buf 64) ->
evaluate(p,s)=(None,t) ->
locals t=locals s/\Yo t hp/\Yoj t hp bo out bs r.
Proof.
intros Piece M K Fit Row H Apart Run.
destruct(YLk s t buf p Piece(proj1 M)K Fit Run)as(Loc&Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(YvW k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall b n a,YET bs r b n ->YB b n a ->memory t a=memory s a).
{ intros b n a Region[Low End];specialize(Apart b n Region);unfold YU in Apart;apply Around;lia. }
assert(Linked:Ybe t hp r).
{ pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Row))))))as(L&W&Wide&C).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yly s t hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl Dom Byte).
intros b n a Seg Cell;exact(Keep b n a(or_intror Seg)Cell). }
split;[exact Loc|split;[unfold Yo;now rewrite Same| ]].
destruct Row as(Bs& (D&Old) &BL&BH&Lo&Ready&Stride&Outside&Miss&Dis).
split;[now rewrite Same|split;[split;[now rewrite Dom|unfold Yj in*;rewrite(Keep bs 80 _(or_introl(conj eq_refl eq_refl)));[exact Old|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[exact Linked|auto]]]].
Qed.

Definition Yh1b {F} hp bs bo out r(s:state 64 F):=Yo s hp/\Yoj s hp bo out bs r.
Lemma Yh1c {F} hp bs bo out r(s t:state 64 F):Yl t=Yl s ->Yh1b hp bs bo out r s ->Yh1b hp bs bo out r t.
Proof.
intros Frame(H&R);split;[change(Yo(Yl t)hp);now rewrite Frame|exact(Y50 s t hp bo out bs r Frame R)].
Qed.
Section Cached.
Context {F:Type}(initial:state 64 F)(en:state 64 F)(h0 buf addr hp bs bo out ws:word 64)(r ix item:table_instance)(owns:word 64->N->Prop)(lower:N).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached QG.entry_call initial index_body en.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->YU b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Apart:forall b n,YET bs r b n ->YU b n buf 64.
Hypothesis CacheBuf:forall b n,YW4 ws item b n ->YU b n buf 64.
Hypothesis Al:aligned 3 hp.
Hypothesis Range:w2n h0<=w2n hp<=w2n Yz.
Hypothesis Width:Yau ix=60.
Hypothesis Sep:Yav(Yum owns buf)ix.
Hypothesis Getter:forall getter(mid:state 64 F)val,reached index_body en get_body getter ->
Yh1b hp bs bo out r getter ->Ya getter(strlit "addr")addr ->
FLOOKUP(globals getter)(Yag true)=Some(ValWord(Yx ix)) ->YaB getter hp ix ->
YbU getter hp ws item ->
evaluate(get_body,getter)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
Yeth ix h0 buf owns mid/\Yb8 owns getter mid.

Definition Yh1d(s:state 64 F):=Yh1b hp bs bo out r s/\Ya s(strlit "addr")addr/\Ya s(strlit "kb")buf/\
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) /\YaB s hp ix/\YbU s hp ws item.
Definition Yh1e p:=forall(s t:state 64 F)rv,reached index_body en p s ->Yh1d s ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yeth ix h0 buf owns t/\Yb8 owns s t.

Lemma Yh1f s:Yh1d s ->Yeth ix h0 buf owns s.
Proof.
intros((H&_) &_&_&G&Ready&_);exists hp,ix;exact(conj H(conj Al(conj Range(conj G(conj Width(conj Ready(conj Sep(conj eq_refl(or_introl eq_refl))))))))).
Qed.
Lemma Yh1g:w2n buf+64<=dimword 64.
Proof. pose proof(w2n_lt h0);lia. Qed.
Lemma Yh1h p s:reached index_body en p s ->mapped s.
Proof. intro At;exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At)). Qed.

Lemma Yh1i p q:YBB p ->falls_through p=true ->Yh1e q ->Yh1e(Seq p q).
Proof.
intros Piece Fall Next s t rv At(Idx&A&K&G&Ready&WC)Run Time.
pose proof(Yh1h _ _ At)as Ms.
destruct(YaD _ _ _ _ _ Fall Run)as(u&Put&Tail).
destruct Idx as(H&Row).
destruct(Yh1a s u p buf hp bs bo out r Piece Ms K Yh1g Row H Apart Put)as(Loc&Hu&Ru).
destruct(YLk s u buf p Piece(proj1 Ms)K Yh1g Put)as(_&Around).
assert(Same:forall k,FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(YvW k 5)p _ s u _(proj1 Ms)Put).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Put)as(Dom&_&Byte&_).
assert(ReadyU:YaB u hp ix).
{ destruct Ready as(L&W&Wide&C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfF s u hp hp _ _ _(table_lanes ix)_ C(N.le_refl _)W eq_refl Dom Byte).
intros b n cell Seg Cell;apply Around.
pose proof(Sep buf 64 b n(or_intror(conj eq_refl eq_refl))Seg)as Ap2;unfold YU,YB in*;lia. }
assert(WU:YbU u hp ws item).
{ apply(YeOU s u hp hp ws item WC(N.le_refl _)Dom Byte(Same _)).
intros b n a Cc Cell;apply Around;pose proof(CacheBuf b n Cc)as Ap2;unfold YU,YB in*;lia. }
assert(Fu:Yh1d u).
{ split;[exact(conj Hu Ru)|split;[unfold Ya;rewrite Loc;exact A|split;[unfold Ya;rewrite Loc;exact K|split;[rewrite Same;exact G|split;[exact ReadyU|exact WU]]]]]. }
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))Fu Tail Time)as(Fin&Kept).
split;[exact Fin|intros b len a O Cell;rewrite(Kept b len a O Cell);apply Around].
pose proof(Away b len O)as Ap2;unfold YU,YB in*;lia.
Qed.

Lemma Yh1j:Yh1e(Yrq true).
Proof.
intros s t rv At(Idx&A&K&G&Ready&WC)Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Men.
destruct(Ye7E true index_body en s t addr buf rv(proj1 Men)At A K Run)
as(getter&mid&pre&last&val&GetAt&Entry&Arg&Get&PreAt&Back&Buffer&Tail&Exit&Cl&Lower).
destruct(Getter getter mid val GetAt(Yh1c hp bs bo out r s getter Entry Idx)Arg
ltac:(change(FLOOKUP(globals(Yl getter))(Yag true)=Some(ValWord(Yx ix)));rewrite Entry;exact G)
(ready_frame s getter hp ix Entry Ready)(YwB s getter hp ws item Entry WC)Get ltac:(lia))as(LiveMid&K1).
pose proof(Yetj initial index_body en h0 buf owns M Base Root Owned Away BufLow BufHigh BufAl Low ix)as LA.
destruct(LA pre last rv PreAt Buffer(Yeti ix h0 buf owns mid pre Back LiveMid)Tail)as(Fin&K2).
split;[exact(Yeti ix h0 buf owns last t Exit Fin)|].
intros b len a O Cell.
rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a),(K2 b len a O Cell).
rewrite(f_equal(fun x=>memory x a)Back:memory pre a=memory mid a),(K1 b len a O Cell).
exact(f_equal(fun x=>memory x a)Entry).
Qed.

Lemma Yh1k retshape args g e:
Yh1e(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yrq true))).
Proof.
intros s t rv At Fs Run Time.
pose proof(Yh1h _ _ At)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(Yyj(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yl pre=Yl s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(Ye7G _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit&Body)].
- split;[exact(Yeti ix h0 buf owns s t(eq_trans Exit(eq_trans Hit Fr))(Yh1f s Fs))|].
intros b len a _ _;rewrite(f_equal(fun x=>memory x a)(eq_trans Exit Hit):memory t a=memory pre a);exact(Same a).
- destruct Fs as(Idx&A&K&G&Ready&WC).
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Fp:Yh1d pre).
{ split;[exact(Yh1c hp bs bo out r s pre Fr Idx)|split;[unfold Ya;rewrite Loc by discriminate;exact A|split;[unfold Ya;rewrite Loc by discriminate;exact K|split]]].
- change(FLOOKUP(globals(Yl pre))(Yag true)=Some(ValWord(Yx ix)));rewrite Fr;exact G.
- split;[exact(ready_frame s pre hp ix Fr Ready)|exact(YwB s pre hp ws item Fr WC)]. }
destruct(Yh1j pre last rv Visit Fp Body ltac:(lia))as(Fin&Kept).
split;[exact(Yeti ix h0 buf owns last t Exit Fin)|].
intros b len a O Cell;rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a),(Kept b len a O Cell);exact(Same a).
Qed.

Theorem Yh1l t rv:
Yh1d(set_var(strlit "kb")(ValWord buf)en) ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yeth ix h0 buf owns t/\Yb8 owns en t.
Proof.
intros Fx Key Run Time.
pose proof(reached_root index_body en)as At.
destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
change(FLOOKUP(globals en)YbA=Some x)in Read;rewrite Key in Read;injection Read as<-.
assert(Ex:Yl t=Yl last)by(rewrite Final;reflexivity).
assert(Tl:lower<=clock last).
{ assert(Cl:clock t=clock last)by(rewrite Final;reflexivity);lia. }
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:Yh1e q);
[|destruct(P st last rv Visit Fx Tail Tl)as(Fin&Kept)]end.
- repeat first[solve[apply Yh1k]|apply Yh1i;[unfold YBB;auto 6|reflexivity|]].
- split;[exact(Yeti ix h0 buf owns last t Ex Fin)|].
intros b len a O Cell;rewrite(f_equal(fun s=>memory s a)Ex:memory t a=memory last a),(Kept b len a O Cell);reflexivity.
Qed.
End Cached.

Theorem Yh1m input ctxt s0 k sys u v lower bs bo out hp r key rv h0 buf owns ix ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys get_body u ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yoj u hp bo out bs r ->
Yo u hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->

w2n h0<=w2n hp ->FLOOKUP(globals u)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->
YaB u hp ix ->Yav(Yum owns buf)ix ->
(forall b n,YeO9 owns buf ix b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n bs<=w2n b) ->
Yav(YeO9 owns buf ix)r ->
sourceBase<=w2n ws ->YbU u hp ws item ->Yav(YeO9 owns buf ix)item ->
(forall b n,YW4 ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yav(YW4 ws item)r ->
(forall before cache h,reached get_body u Yco before ->Yo before h ->w2n h<=w2n Yz ->
lower<=clock(snd(evaluate(Yco,before))) ->YbU before h ws item ->
reached Yco before YvM cache ->exists h',Yo cache h' /\YbU cache h' ws item) ->
Ya u(strlit "addr")key ->evaluate(get_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
Yeth ix h0 buf owns v/\Yb8 owns u v.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Low Name Width Ready Sep Bounds Apart
WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
destruct(Yh1Z input ctxt s0 k sys u v lower bs bo out hp r key rv _ ws item D Sys At U Pr Row H Al Hi Floor
Bounds Apart WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut)
as((stop&Ptr&Ast&Span) &Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exists stop,ix;split;[exact Ptr|split;[exact Ast|split;[lia|]]].
split;[rewrite(Yap _ _(proj1 storage_index_global_closed)(get_body,u)(proj1 Mu)(proj2 storage_index_global_closed)_ _ Run);exact Name|].
split;[exact Width|split;[|exact(conj Sep(conj eq_refl(or_introl eq_refl)))]].
destruct Ready as(L&W&Wide&C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfF u v hp stop _ _ _(table_lanes ix)_ C(proj1 Span)W eq_refl Dom Byte).
intros b n cell Seg Cell;exact(Keep b n cell(or_intror Seg)Cell).
- intros b n a O Cell;exact(Keep b n a(or_introl(or_introl O))Cell).
Qed.

 
Theorem Yh1n input ctxt s0 k sys en t lower bs bo out hp r addr buf rv h0 owns ix ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yoj en hp bo out bs r ->
Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->

Ya en(strlit "addr")addr ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
(forall b n,YET bs r b n ->YU b n buf 64) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0/\w2n bs<=w2n b) ->(forall b len,owns b len ->YU b len buf 64) ->
88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n h0 ->aligned 3 buf ->sourceBase<=w2n h0 ->w2n h0<=w2n hp ->
FLOOKUP(globals en)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->
YaB en hp ix ->Yav(Yum owns buf)ix ->w2n bs<=w2n(Yx ix) ->
Yav owns r ->Yav(YZ ix)r ->
sourceBase<=w2n ws ->YbU en hp ws item ->Yav(YeO9 owns buf ix)item ->
(forall b n,YW4 ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yav(YW4 ws item)r ->
(forall b n,YW4 ws item b n ->YU b n buf 64) ->
(forall before cache h,reached index_body en Yco before ->Yo before h ->w2n h<=w2n Yz ->
lower<=clock(snd(evaluate(Yco,before))) ->YbU before h ws item ->
reached Yco before YvM cache ->exists h',Yo cache h' /\YbU cache h' ws item) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yeth ix h0 buf owns t/\Yb8 owns en t.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Addr Key Apart Owned Away BufLow BufBs BufHigh BufAl Low H0
Name Width Ready Sep IxBs ApOwns ApIx WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Qau.Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
assert(Own':forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0)by(intros b len O;specialize(Owned b len O);lia).
assert(Rng:w2n h0<=w2n hp<=w2n Yz)by lia.
eapply(Yh1l start en h0 buf addr hp bs bo out ws r ix item owns lower);try eassumption;
[|split;[exact(Yh1c hp bs bo out r en(set_var(strlit "kb")(ValWord buf)en)eq_refl(conj H Row))|split;[|split;[|split;[|split]]]]].
- intros getter mid val GetAt(Hg&Rg)Arg NameG ReadyG WG Get Lower.
apply(Yh1m input ctxt s0 k sys getter mid lower bs bo out hp r addr val h0 buf owns ix ws item D Sys(Yn _ _ _ _ _ _ At GetAt)
U Pr Rg Hg Al Hi Floor);
[exact H0|exact NameG|exact Width|exact ReadyG|exact Sep| | |
exact WsLow|exact WG|exact CacheSep|exact CacheBounds|exact CacheApart|
intros before cache h Seen;exact(Entries before cache h(Yn _ _ _ _ _ _ GetAt Seen))|
exact Arg|exact Get|exact Lower].
+intros b n[[O|(-> & ->)]|Seg].
*specialize(Owned b n O);lia.
*lia.
*pose proof ReadyG as(L&_&Wide&C).
destruct(Yha getter hp _ _ _ _ C L Wide b n Seg)as(B1&B2&B3).
pose proof(YQV getter hp ix ReadyG b n Seg);lia.
+intros b n c len[[O|(-> & ->)]|Seg]SegR.
*exact(ApOwns b n c len O SegR).
*pose proof(Apart c len(or_intror SegR))as Ap2;unfold YU in*;lia.
*exact(ApIx b n c len Seg SegR).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity].
- exact Name.
- exact(ready_frame en _ hp ix eq_refl Ready).
- exact(YwB en _ hp ws item eq_refl WC).
Qed.
End Qbo0.

Module Qbo1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY QT Qah QU Qno QeT QZ QaH QQ Qac Qgb QVm Qara Qarr Qoh QN Qaq Qas Qib Qg0 Qaxk QaQ QaYG Qad Qa5 QfL Qcj Qarb Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import alignment.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
 
Theorem Yh1o {F}(s t:state 64 F)hp bs bo out r key value ret:
Yoj s hp bo out bs r ->YaB s hp r ->
w2n bs+80<=w2n(Yx r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->mapped s ->
YII hp r key ->
Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop q,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx q=Yx r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Yoj t stop bo out bs q.
Proof.
intros Row Fresh Before Bo Out H Al Limit M Supported T K V Run.
pose proof Row as(Bs& (D&Old) &BL&BH&Lo&Ready&Stride&Outside&Miss&Sep).
destruct(YGk(w2n hp)s t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run Logic.I)as(stop&Ptr&Grow).
destruct(YYn s t _ M(ex_intro _ hp(conj H Al))Run Logic.I)as(h&P&A).
rewrite Ptr in P;injection P as<-.
pose proof(Yap(strlit "bs")_(proj2(proj2 fresh_call_visible)) (Yh guestFn_htab_set,s) (proj1 M)eq_refl _ _ Run)as Name.
assert(Slot:Yan t bs 72(Yx r)).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj;rewrite<-Old;unfold Yj.
apply(Ykj s t hp r key value ret Ready H Limit M T K V Run bs 80).
- exact BL.
- lia.
- exact BH.
- destruct Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots& ((Header&Nodes&Order) &Keys&Ends&_) &_).
unfold YnB,YU;repeat split;left;lia.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }

destruct Fresh as(Base&W&Wide&Min&Ak&An&Ao&End&Shape).
set(tab:=Yx r)in*;set(a:=table_arrays_at r)in*;set(size:=Yau r)in*;set(stride:=table_stride r)in*.
destruct Shape as[(Lay&Head&Empty)|(pos&next&Ready0&Range&Twice)].
- destruct(YbWh s t tab(n2w 1)size stride(array_keys a)(array_nodes a)(array_order a)(n2w 0)(YcZ a)(Word value)ret M T V Empty Head ltac:(change(1<=2*array_half a);lia)ltac:(change(0<2*array_half a);lia)Lay Run)as(G&Live).
assert(R:YaB t stop r).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact(N.le_trans _ _ _ End(proj1 Grow))|right]]]]].
exists(n2w 1),(n2w 2);split;[eapply YbcU;[change(1<=2*array_half a);lia|exact Live]|change(0<2<=2*array_half a/\2=2*1);lia]. }
exists stop,r;refine(conj Ptr(conj A(conj Grow(conj eq_refl(conj(or_introl eq_refl)_))))).
exact(Ye6d s t hp stop bs bo out r r Row(YaQ t stop r R)eq_refl eq_refl(proj1 Grow)Name Slot Bo Out(or_introl eq_refl)).
- set(P:=fun ks ns ord cap=>(ks=array_keys a/\ns=array_nodes a/\ord=array_order a/\cap=YcZ a) \/ks=hp).
assert(Entry:YGN s hp tab size stride P).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;split;[left;repeat split;reflexivity|].
exact(conj Ready0(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End))))))). }
destruct(Yblb s t tab hp key(Word value)ret size stride(table_lanes r)P Entry
ltac:(intros;right;reflexivity)H Al Limit Base W eq_refl
ltac:(intros ks ns ord cap p nx Rd[(-> & -> & -> & ->)| ->];[exact Supported|];
destruct Supported as(Foot&Fit&_);exact(conj Foot(conj Fit(Ybkz s tab hp ns ord p size stride cap key(proj1(proj1 Rd))Foot Fit))))
M T K V Run)as(top&Pt&Align&Room&ks&ns&ord&half&p&nx&Origin&Rd&Count&Twice' &Min' &Ak' &An' &Ao' &End').
set(new:=Build_table_arrays ks ns ord half).
assert(R:YaB t top(YdA r new)).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min'|split;[exact Ak'|split;[exact An'|split;[exact Ao'|split;[exact End'|right]]]]].
exists p,nx;auto. }
assert(Loc:YdA r new=r \/w2n hp<=w2n(array_keys(table_arrays_at(YdA r new)))).
{ destruct Origin as[(-> & -> & -> &Cap)| ->];[left|right;reflexivity].
assert(E:half=array_half a)by(change(2*half=2*array_half a)in Cap;lia);subst half;unfold new,a;destruct r as[addr bytes lanes arrays];destruct arrays;reflexivity. }
exists top,(YdA r new);refine(conj Pt(conj Align(conj Room(conj eq_refl(conj Loc _))))).
exact(Ye6d s t hp top bs bo out r _ Row(YaQ t top _ R)eq_refl eq_refl(proj1 Room)Name Slot Bo Out Loc).
Qed.
Theorem Yh1p {F}(s t:state 64 F)hp bs bo out r key ret:
Yoj s hp bo out bs r ->YaB s hp r ->
w2n bs+80<=w2n(Yx r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->mapped s ->
YII hp r key ->
Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop q,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx q=Yx r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Yoj t stop bo out bs q.
Proof.
intros Row Fresh Before Bo Out H Al Limit M Supported Key Run.
destruct(YoQ s t bs(Yx r)ret(proj1 M) (proj1 Row) (proj1(proj2 Row))Run)
as(en&fin&val&k&Entry&Exit&Name&T&K&V&SetRun).
unfold Ya in Name,Key;rewrite Key in Name;injection Name as<-.
pose proof(Y50 s en hp bo out bs r Entry Row)as RowEn.
pose proof(Qaxk.ready_frame s en hp r Entry Fresh)as LinkEn.
change(Yo(Yl s)hp)in H;change(mapped(Yl s))in M;rewrite<-Entry in H,M.
destruct(Yh1o en fin hp bs bo out r key(n2w 1)val RowEn LinkEn Before Bo Out H Al Limit M Supported T K V SetRun)
as(stop&q&Ptr&A&Grow&Address&Place&Retained).
exists stop,q;split;[change(Yo(Yl t)stop);now rewrite Exit|split;[exact A|split;[exact Grow|]]].
split;[exact Address|];split;[exact Place|];exact(Y50 fin t stop bo out bs q Exit Retained).
Qed.
End Qbo1.

Module Qbo2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbo1 Qbd Qxb Qcv QY QT Qah QU Qau Qan QZ Qaj Qdy Qa9 QfQ Qd5 QQ Qaro Qab Qai Qc8 Qvp Q2b Qaf QfW Qao QJ Qac Qb9 QVm Qara Qarr Qcq QlS Qaa QGO QRc Qbj QaI QaR QN Qaq Qas QG Qb69 Qkj Qaxk Qarp Qad Qa5 Qbt Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YD2;eassumption]]. Qed.
Theorem Yh1q input ctxt s0 k sys en last lower bs bo out hp r rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yco en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yoj en hp bo out bs r ->
Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
w2n YG<=w2n bs ->w2n bs+80<=w2n(Yx r) ->
YEr en(YET bs r) ->
evaluate(Yco,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
exists next,Yo last next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
Yoj last next bo out bs r.
Proof.
intros D start Sys Here U P Row Hp Al Hi Floor Before Sites Run Time;pose proof(Yn _ _ _ _ _ _ Sys Here)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Row as(Bs& (SlotD&SlotV) &BL&BH&Lo&Ready&Stride&Outside&Miss&Sep).
assert(Old:forall b n a,YET bs r b n ->YB b n a ->w2n bs<=w2n a ->memory last a=memory en a).
{ intros b n a Region Cell Low;apply(storage_suffix_word input ctxt s0 k sys en last rv bs hp a lower(YET bs r)D Sys Here U P Hp Hi Bs Floor Low);[|exact Sites|exact Run|exact Time].
exists b,n;split;[exact Region|split;[exact Cell|]];destruct Region as[(-> & ->)|Seg];[lia|].
destruct Ready as(L&Width&Wide&Content);exact(YcA en hp _ _ _ _ Content L Wide b n Seg). }
destruct(Yho Yco en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygd en).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(Yco,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(New:Ybe last next r).
{ pose proof Ready as(B0&W0&S0&C0).
split;[exact B0|split;[exact W0|split;[exact S0|]]].
apply(Yly en last hp next _ _ _(table_lanes r)_ C0(proj1 Span)W0 eq_refl Dom Byte).
intros b n a Seg[Low End];destruct Ready as(L&Width&Wide&Content).
destruct(YcA en hp _ _ _ _ Content L Wide b n Seg)as(_&_&Fit).
apply(Old b n a(or_intror Seg)(conj Low End)). destruct Content as(_&_&_&_&_&pos&nx&live&slots& ((Header&Nodes&Order) &Keys&Ends&_) &_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
exists next;split;[exact H|split;[exact Align|split;[exact Span|]]].
split;[rewrite(Yap _ _(proj1 Qc8.block_pointer_after_init) (Yco,en)C eq_refl _ _ Run);exact Bs|].
split;[split;[now rewrite Dom|unfold Yj in*;rewrite(Old bs 80 _(or_introl(conj eq_refl eq_refl)));[exact SlotV|unfold YB|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact BL|split;[lia|split;[exact Lo|split;[exact New|auto]]]].
Qed.

Theorem Yh1r input ctxt s0 k sys s t lower bs bo out hp r key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_pre_tx_storage)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yoj s hp bo out bs r ->YaB s hp r ->
w2n bs+80<=w2n(Yx r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->
YII hp r key ->
(forall before mid q,reached(Yh guestFn_get_pre_tx_storage)s Yco before ->Yoj before mid bo out bs q ->Yx q=Yx r ->YEr before(YET bs q)) ->
Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop q,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx q=Yx r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Yoj t stop bo out bs q.
Proof.
intros D start Sys At U P Row Link Before Bo Out H Al Hi Floor Key Cache A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(Ye1W(Yh guestFn_get_pre_tx_storage)s s t key rv(reached_root _ _) (proj1 Ms)A Run)
as[Frame|(en&fin&before&last&val&Visit&Entry&Addr&Mark&Back&_&Reach&Read&Exit)].
- exists hp,r;split;[change(Yo(Yl t)hp);now rewrite Frame|split;[exact Al|split;[lia|split;[reflexivity|]]]].
split;[now left|];exact(Y50 s t hp bo out bs r Frame Row).
- pose proof(Y50 s en hp bo out bs r Entry Row)as RowEn.
pose proof(Qaxk.ready_frame s en hp r Entry Link)as LinkEn.
change(Yo(Yl s)hp)in H;change(mapped(Yl s))in Ms;rewrite<-Entry in H,Ms.
destruct(Yh1p en fin hp bs bo out r key val RowEn LinkEn Before Bo Out H Al Hi Ms Key Addr Mark)
as(mid&q&Ptr&Am&Span&Address&Loc&Kept).
pose proof(Y50 fin before mid bo out bs q Back Kept)as Ready.
change(Yo(Yl fin)mid)in Ptr;rewrite<-Back in Ptr.
pose proof(Yn _ _ _ _ _ _ At Reach)as Site.
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate((Yh guestFn_get_pre_tx_storage),s)))<=clock(snd(evaluate(Yco,before)))).
{ exact(reached_return_clock _ _ _ _ Reach). }
change(evaluate((Yh guestFn_get_pre_tx_storage),s)=(Some(panSem.Return rv),t))in Run;rewrite Run,Read in C;cbn in C;lia. }
destruct(Yh1q input ctxt s0 k sys before last lower bs bo out mid q rv D
Sys Site U P Ready Ptr Am(proj2 Span)Floor ltac:(now rewrite Address) (Cache before mid q Reach Ready Address)Read End)
as(stop&HP&Align&Bound&R).
exists stop,q;split;[change(Yo(Yl t)stop);now rewrite Exit|split;[exact Align|split;[lia|split;[exact Address|]]]].
split;[exact Loc|];exact(Y50 last t stop bo out bs q Exit R).
Qed.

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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import panLang.
Theorem Yh1s {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X bo out r:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YgP s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall b n,X b n ->YU b n buf 64) ->YDR s hp buf X ->
Y7 s bs tx msg fence first region ->Yjr s bs tx msg region X ->
Yoj s hp bo out bs r ->
evaluate(YgP,s)=(Some(panSem.Return ret),t) ->
exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yoj t top bo out bs r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Row Run.
destruct(Yeyg initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)
as((top&Pt&AlT&Span&Ix) &Runtime&Words).
destruct(Yzg s bs tx msg fence first hp region Tables H)as(os&fs&ws&B&T&W&Group&_).
assert(Keep:forall a,Yh9 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H B T W Group a C)as(p&len&R&Cell);exact(Words p len a R Cell). }
destruct Row as(Bs& (D&Old) &BL&BH&Lo&R&Str&Outside&Miss&Sep).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF B Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yj s bs 72=Word(Yx q))in Field.
assert(q=r)by(apply(Ya7 s hp hp q r(proj1(proj1 Group q J))R);congruence);subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(L:Ybe t top r).
{ destruct R as(B0&W0&S0&C0).
split;[exact B0|split;[exact W0|split;[exact S0|]]].
apply(Yly s t hp top _ _ _(table_lanes r)_ C0(proj1 Span)W0 eq_refl Dom Byte).
intros b len a Seg Cell;apply Keep;right;right;right;exists r,b,len;auto. }
exists top;refine(conj Pt(conj AlT(conj Span _))).
pose proof Runtime as(h&oo&ff&ww&Ptr&A&Max&BLt&Tx&Fence&After&Bound&BsT&_).
refine(conj BsT(conj(conj _ _) (conj BL(conj _(conj Lo(conj L(conj Str(conj Outside(conj Miss Sep))))))))).
- rewrite Dom;exact D.
- unfold Yj in Old|-*;rewrite Keep;[exact Old|left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- lia.
Qed.
End Qbo2.

Module Qbo3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qbo2 Qbo0 Qbd Qxb QeG Qar QY QT QU Qau QbG Qan QZ Qaj Qb7G QfH Qb7H Qb66 QbnY Qbnl QQ QLb Qaro Qab Qai Qbs Q2b QJ QaV Qac Qb9 QYf QeH Qara Qarx Qaa QGO QaR QN Qaq Qas QG Qbnj Qbnk Qkj Qb7q Qarp Qad Qa5 Qbt Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yh1t input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first out hp r addr slot rv:
let region:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first region in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(builder_index_body true)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yoj s hp bo out bs r ->
w2n bs+80<=w2n(Yx r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->
Yni s tx addr ->
Ya s(strlit "addr")addr ->FLOOKUP(globals s)YbA=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->(forall b n,YET bs r b n ->YU b n buf 64) ->
(forall before mid q,reached(builder_index_body true)s Yco before ->
Yoj before mid bo out bs q ->Yx q=Yx r ->YEr before(YET bs q)) ->
sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->Yby s msg ->Ya s(strlit "key")slot ->
(forall g z v,reached(builder_index_body true)s(YRo true)g ->Ya g(strlit "addr")addr ->Tables g ->Yby g msg ->Yni g tx addr ->evaluate(YRo true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z) ->
(forall pre mid,reached(builder_index_body true)s(YhF true)pre ->
Tables pre ->Yo pre mid ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n mid) /\(forall b n,X b n ->YU b n buf 64) /\YDR pre mid buf X/\Y7 pre bs tx msg fence first region/\Yjr pre bs tx msg region X) ->
evaluate(builder_index_body true,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop q,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\Yx q=Yx r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Yoj t stop bo out bs q/\(q=r \/Yf1R t q).
Proof.
intros region Tables D start Sys At U Pair Row Before Bo Out H Al Hi Floor KeyS Addr KB Fit Apart Cache HpLow BufLow BufEnd BufAl Low High Ts Sep Slot Getter Fresh Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root;pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun u=>Yh1b hp bs bo out r u/\Tables u/\Yby u msg/\Yni u tx addr).
set(Q:=fun u:state 64 HostMemory.HostMemory=>exists h q,Yo u h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yz/\Yx q=Yx r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Yoj u h bo out bs q/\(q=r \/Yf1R u q)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Pre:forall u v,Yl v=Yl u ->P u ->P v).
{ intros u v E(Ir&Tu&Su&Xu);exact(conj(Yh1c hp bs bo out r u v E Ir)(conj(Yrx u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Tu)(conj(YnK u v msg E Su)(Yh1P u v tx addr E Xu)))). }
assert(Post:forall u v,Yl v=Yl u ->Q u ->Q v).
{ intros u v E(h&q&Ph&Ah&Span&Eq&Loc&R&Choice);destruct(Yh1c h bs bo out q u v E(conj Ph R))as(Hv&Rv);exists h,q;refine(conj Hv(conj Ah(conj Span(conj Eq(conj Loc(conj Rv _))))));destruct Choice as[X|Y];[now left|right;exact(Yf1S u v q E Y)]. }
apply(Post(Yl t)t(eq_sym(Id t))).
refine(Yh1O s buf addr slot P Q Ms _ _ _ t rv KB Addr Slot(Pre s _(Id s)(conj(conj H Row)(conj Ts(conj Sep KeyS))))Run).
- intros p a b Piece Reach K Ev Pa;pose proof(path_mapped _ _ _ _ Ms Reach)as Ma.
destruct(Pre _ a(eq_sym(Id a))Pa)as((Ha&Ra) &Ta&Sa&Xa).
destruct(Yh1a a b p buf hp bs bo out r Piece Ma K Fit Ra Ha Apart Ev)as(Loc&Hb&Rb).
destruct(Yf0G a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Ev)as(Tb&_&Words).
assert(Buf:region buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(Yh1Q a b bs tx msg fence first region buf addr(proj1 Ta)Buf High Xa(proj1(evaluate_invariants _ _ _ _ Ev))Words)as Xb.
split;[exact Loc|apply(Pre b _(Id b));exact(conj(conj Hb Rb)(conj Tb(conj(Yf0H a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Sa Ev)Xb)))].
- intros u((Hu&Ru) &_);exists hp,r;exact(conj Hu(conj Al(conj(conj(N.le_refl _)Hi)(conj eq_refl(conj(or_introl eq_refl)(conj Ru(or_introl eq_refl))))))).
- intros a b v Reach K A Sl Pa Ev.
destruct(Yh1K(builder_index_body true)s a b addr slot buf v(proj1 Ms)Reach A Sl K Ev)as(g&mid&pre&z&val&G&Fg&Ag&Kg&Get&Site&Fp&Bp&Ap&Sp&Alloc&Exit&Cl&Lower).
destruct(Pre(Yl a)g(eq_trans Fg(eq_sym(Id a)))Pa)as((Hg&Rg) &Tg&Sg&Xg).
pose proof(YaO _ _ _ _ Reach)as End;rewrite Run,Ev in End;cbn[snd]in End.
assert(Lg:YaB g hp r).
{ destruct Tg as(_&h0&pts&recs&zs&os&fs&ac&P0&_&Bl&_&Gr&Strong&_).
assert(h0=hp)by(unfold Yo in P0,Hg;rewrite Hg in P0;now injection P0);subst h0.
destruct(Ybl g bs _ _ YaF Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field0) &_).
assert(J:List.In q os)by(rewrite Eq;apply in_elt).
change(Yj g bs 72=Word(Yx q))in Field0.
assert(q=r)by(apply(Ya7 g hp hp q r(proj1(proj1 Gr q(in_or_app _ _ _(or_introl J))))(proj1(proj2(proj2(proj2(proj2(proj2 Rg)))))));pose proof(proj2(proj1(proj2 Rg)));congruence).
subst q;exact(Strong r(in_or_app _ _ _(or_introl J))(or_introl J)). }
pose proof Xg as(outer&Field&Indexed).
pose proof(Yh16 g bs tx msg fence first hp region outer addr r(proj1 Tg)Hg Field Indexed(proj1(proj2 Rg))(proj1(proj2(proj2(proj2(proj2(proj2 Rg)))))))as Resident.
destruct(Yh1r input ctxt s0 k sys g mid lower bs bo out hp r addr val D Sys(Yn _ _ _ _ _ _ At G)U Pair Rg Lg Before Bo Out Hg Al Hi Floor Resident
(fun before h q V=>Cache before h q(Yn _ _ _ _ _ _ G V))Ag Get ltac:(lia))
as(h&q&Hm&Am&Span&Eq&Loc&Rm).
pose proof(Getter g mid val G Ag Tg Sg Xg Get ltac:(lia))as Tm.
pose proof(Yrx mid pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fp Tm)as Tp.
destruct(Yh1c h bs bo out q mid pre Fp(conj Hm Rm))as(Hp&Rp).
destruct(Fresh pre h Site Tp Hp)as(X&Bounds&Aside&Live&Tables0&Cover).
destruct(Yh1s start pre z h buf v bs tx msg fence first region X bo out q M(Qau.Yae _ _ _ D)(Yn _ _ _ _ _ _ Root Site)
Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover Rp Alloc)as(top&Pt&AlT&Grow&Rt).
pose proof(Yf1T start pre z h buf v bs tx msg fence first region X q M(Qau.Yae _ _ _ D)(Yn _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover(proj1(proj2(proj2(proj2(proj2(proj2 Rp))))))(proj2(proj1(proj2 Rp)))Alloc)as NewSep.
apply(Post z(Yl b)(eq_trans(Id b)Exit));exists top,q;refine(conj Pt(conj AlT(conj _(conj Eq(conj Loc(conj Rt(or_intror NewSep)))))));lia.
Qed.
End Qbo3.

Module Qbo4.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qc8 Qara QeP Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL QfW Qarr QuD QLb Qart Qaru Qxb QbR Qarw QeG Qarx Qbnu QaR QGO Qkj QbG QfH Qbnv Qarv Qbnk Qbnj QeH QYf Qb66 Qb7G Qb7H Qjz QBf QiC Qar QaA Qbnl QbnY Qbno QCS Qb7q.
Theorem Yh1u input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first out hp r addr slot rv:
let region:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first region in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(builder_index_body true)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yoj s hp bo out bs r ->YaP s hp r ->
w2n bs+80<=w2n(Yx r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->
Yni s tx addr ->
Ya s(strlit "addr")addr ->FLOOKUP(globals s)YbA=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->(forall b n,YET bs r b n ->YU b n buf 64) ->
(forall before mid q,reached(builder_index_body true)s Yco before ->
Yoj before mid bo out bs q ->Yx q=Yx r ->YEr before(YET bs q)) ->
sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->Yby s msg ->Ya s(strlit "key")slot ->
(forall g z v,reached(builder_index_body true)s(YRo true)g ->Ya g(strlit "addr")addr ->Tables g ->Yby g msg ->Yni g tx addr ->evaluate(YRo true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z) ->
(forall pre mid,reached(builder_index_body true)s(YhF true)pre ->
Tables pre ->Yo pre mid ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n mid) /\(forall b n,X b n ->YU b n buf 64) /\YDR pre mid buf X/\Y7 pre bs tx msg fence first region/\Yjr pre bs tx msg region X) ->
evaluate(builder_index_body true,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop q,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\Yx q=Yx r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaP t stop q/\Yoj t stop bo out bs q/\(q=r \/Yf1R t q).
Proof.
intros region Tables D start Sys At U Pair Row Link Before Bo Out H Al Hi Floor KeyS Addr KB Fit Apart Cache HpLow BufLow BufEnd BufAl Low High Ts Sep Slot Getter Fresh Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root;pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun u=>Ye7H hp bs bo out r u/\Tables u/\Yby u msg/\Yni u tx addr).
set(Q:=fun u:state 64 HostMemory.HostMemory=>exists h q,Yo u h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yz/\Yx q=Yx r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaP u h q/\Yoj u h bo out bs q/\(q=r \/Yf1R u q)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Pre:forall u v,Yl v=Yl u ->P u ->P v).
{ intros u v E(Ir&Tu&Su&Xu);exact(conj(Ye7I hp bs bo out r u v E Ir)(conj(Yrx u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Tu)(conj(YnK u v msg E Su)(Yh1P u v tx addr E Xu)))). }
assert(Post:forall u v,Yl v=Yl u ->Q u ->Q v).
{ intros u v E(h&q&Ph&Ah&Span&Eq&Loc&L&R&Choice);destruct(Ye7I h bs bo out q u v E(conj Ph(conj L R)))as(Hv&Lv&Rv);exists h,q;refine(conj Hv(conj Ah(conj Span(conj Eq(conj Loc(conj Lv(conj Rv _)))))));destruct Choice as[X|Y];[now left|right;exact(Yf1S u v q E Y)]. }
apply(Post(Yl t)t(eq_sym(Id t))).
refine(Yh1O s buf addr slot P Q Ms _ _ _ t rv KB Addr Slot(Pre s _(Id s)(conj(conj H(conj Link Row))(conj Ts(conj Sep KeyS))))Run).
- intros p a b Piece Reach K Ev Pa;pose proof(path_mapped _ _ _ _ Ms Reach)as Ma.
destruct(Pre _ a(eq_sym(Id a))Pa)as((Ha&La&Ra) &Ta&Sa&Xa).
destruct(Ye7F a b p buf hp bs bo out r Piece Ma K Fit Ra La Ha Apart Ev)as(Loc&Hb&Lb&Rb).
destruct(Yf0G a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Ev)as(Tb&_&Words).
assert(Buf:region buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(Yh1Q a b bs tx msg fence first region buf addr(proj1 Ta)Buf High Xa(proj1(evaluate_invariants _ _ _ _ Ev))Words)as Xb.
split;[exact Loc|apply(Pre b _(Id b));exact(conj(conj Hb(conj Lb Rb))(conj Tb(conj(Yf0H a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Sa Ev)Xb)))].
- intros u((Hu&Lu&Ru) &_);exists hp,r;exact(conj Hu(conj Al(conj(conj(N.le_refl _)Hi)(conj eq_refl(conj(or_introl eq_refl)(conj Lu(conj Ru(or_introl eq_refl)))))))).
- intros a b v Reach K A Sl Pa Ev.
destruct(Yh1K(builder_index_body true)s a b addr slot buf v(proj1 Ms)Reach A Sl K Ev)as(g&mid&pre&z&val&G&Fg&Ag&Kg&Get&Site&Fp&Bp&Ap&Sp&Alloc&Exit&Cl&Lower).
destruct(Pre(Yl a)g(eq_trans Fg(eq_sym(Id a)))Pa)as((Hg&Lg&Rg) &Tg&Sg&Xg).
pose proof(YaO _ _ _ _ Reach)as End;rewrite Run,Ev in End;cbn[snd]in End.
pose proof Xg as(outer&Field&Indexed).
pose proof(Yh16 g bs tx msg fence first hp region outer addr r(proj1 Tg)Hg Field Indexed(proj1(proj2 Rg))(proj1 Lg))as Resident.
destruct(Yh1S input ctxt s0 k sys g mid lower bs bo out hp r addr val D Sys(Yn _ _ _ _ _ _ At G)U Pair Rg Lg Before Bo Out Hg Al Hi Floor Resident
(fun before h q V=>Cache before h q(Yn _ _ _ _ _ _ G V))Ag Get ltac:(lia))
as(h&q&Hm&Am&Span&Eq&Loc&Lm&Rm).
pose proof(Getter g mid val G Ag Tg Sg Xg Get ltac:(lia))as Tm.
pose proof(Yrx mid pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fp Tm)as Tp.
destruct(Ye7I h bs bo out q mid pre Fp(conj Hm(conj Lm Rm)))as(Hp&Lp&Rp).
destruct(Fresh pre h Site Tp Hp)as(X&Bounds&Aside&Live&Tables0&Cover).
destruct(Yh1Y start pre z h buf v bs tx msg fence first region X bo out q M(Qau.Yae _ _ _ D)(Yn _ _ _ _ _ _ Root Site)
Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover Rp Lp Alloc)as(top&Pt&AlT&Grow&Lt&Rt).
pose proof(Yf1T start pre z h buf v bs tx msg fence first region X q M(Qau.Yae _ _ _ D)(Yn _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover(proj1 Lp)(proj2(proj1(proj2 Rp)))Alloc)as NewSep.
apply(Post z(Yl b)(eq_trans(Id b)Exit));exists top,q;refine(conj Pt(conj AlT(conj _(conj Eq(conj Loc(conj Lt(conj Rt(or_intror NewSep))))))));lia.
Qed.
End Qbo4.

Module Qbo5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qje QdV Qdf Qem QFm Qac QQ Qas Qa5 Q95 QA2 Qad Qaq QqK Qb2 QyQ.
Open Scope N_scope.

Theorem Yh1v {F}(s t:state 64 F)hp top dir parts records zones ix next:
YcM s hp dir parts records zones ->Yrt s hp parts records zones ix ->
mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b len,Yeo s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->
YaB t top next ->Yx next=Yx ix ->
(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->
exists more,YcM t top dir more records zones/\Yrt t top more records zones next.
Proof.
intros D(Ri&Protect)M Dom Byte H Grow Name Keep Rn Addr Rel.
pose proof D as(Ptr&_&_&Bounds&_&Lists).
pose proof(Yezv s t hp top(YZ ix)ix next Ptr H Rn Addr Rel(fun _ _ S=>S))as Pieces.
set(more:=if N.leb(w2n hp+24)(w2n top)then Ypf parts hp top else parts).
assert(Shape:more=parts \/(more=Ypf parts hp top/\w2n hp+24<=w2n top)).
{ unfold more;destruct(N.leb_spec(w2n hp+24)(w2n top));auto. }
exists more;split;[exact(Ypj s t hp top dir parts more records zones D M Dom Byte H Grow Shape Name Keep)|split;[exact Rn|]].
intros b len Seg;destruct(Pieces b len Seg)as[Old|(Min&Wide&Start&End)].
- destruct(Protect b len Old)as((p&width&InP&L&U) &Away);split;[exists p,width;split;[unfold more;destruct(_<=? _);[now left|exact InP]|auto]|exact Away].
- specialize(Start hp Ptr);specialize(End top H).
assert(B:w2n hp+24<=w2n top)by lia;apply N.leb_le in B.
split;[exists hp,(w2n top-w2n hp);split;[unfold more;rewrite B;right;auto|lia]|].
split;[intros ad A;left;destruct(catalog_records _ _ _ _ _ Lists ad A)as(q&k&J&L&U);pose proof(Bounds q k J);lia|].
intros ad k q width A Z;left;pose proof(catalog_limit _ _ _ _ _ Lists ad k q width A Z);lia.
Qed.
End Qbo5.

Module Qbo6.
Import Base.
Import words.
Import panSem.
Import QaI Qas Qaq Qad QaO Qfi Qa5 Qgf Qdj.
Open Scope N_scope.

Lemma Yh1w {F}(s:state 64 F)(hp:word 64)top r q(X:word 64->N->Prop):
Ybe s top q ->Yx q=Yx r ->
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
(forall b len,X b len ->w2n b+len<=w2n hp) ->Yav X r ->Yav X q.
Proof.
intros R Address[->|Low]Below Old;[exact Old|].
destruct R as(_&_&_&_&_&_&_&_&pos&next&ls&free&Lay&_).
destruct Lay as((_&Nodes&Ord) &Keys&Ends&_).
intros b len c k Own Seg;specialize(Below b len Own).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- rewrite Address;apply(Old b len _ _ Own);left;auto.
- left;lia.
- left;lia.
- left;lia.
Qed.
End Qbo6.

Module QA0.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qara QaI QaO Qb9 Qbo6 Qa5 Qad QbR Qcj QY Qae QaH Qas Qaq.
Open Scope N_scope.

Definition YlL {F}(s:state 64 F)bs bo buf(extra:word 64->N->Prop) :=
forall hp r ix,Yo s hp ->Yoj s hp bo bo bs r ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->YaB s hp ix ->
(forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\
(forall b len,extra b len ->YU b len buf 64) /\Yav extra r/\Yav extra ix.

Lemma Yh1x {F}(t:state 64 F)bs bo buf(X:word 64->N->Prop) (hp top:word 64)r q ix next:
(forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) ->
(forall b len,X b len ->YU b len buf 64) ->Yav X r ->Yav X ix ->
Yo t top ->w2n hp<=w2n top ->Yoj t top bo bo bs q ->
FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx next)) ->YaB t top next ->
Yx q=Yx r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
Yx next=Yx ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->
YlL t bs bo buf X.
Proof.
intros Bound Buf ReadApart IndexApart Top Rise ReadQ Next ReadyNext QAddr QMove IAddr IMove.
assert(Below:forall b n,X b n ->w2n b+n<=w2n hp)by(intros b n K;exact(proj1(proj2(proj2(Bound b n K))))).
pose proof ReadQ as(_&Field&_&_&_&Rq&_).
intros h a b Ph Ra Nb Sb Rb.
assert(a=q).
{ destruct Ra as(_&Fa&_&_&_&A&_).
apply(Ya7 t h top a q A Rq);pose proof(proj2 Fa);pose proof(proj2 Field);congruence. }
subst a.
assert(b=next)by(apply(Ya7 t h top b next(YaQ t h b Rb)(YaQ t top next ReadyNext));rewrite Next in Nb;now injection Nb);subst b.
unfold Yo in Ph,Top;rewrite Top in Ph;injection Ph as<-.
split;[intros b len K;specialize(Bound b len K);lia|split;[exact Buf|split]].
- exact(Yh1w t hp top r q X Rq QAddr QMove Below ReadApart).
- exact(Yh1w t hp top ix next X(YaQ t top next ReadyNext)IAddr IMove Below IndexApart).
Qed.




Lemma Yh1y {F}(s:state 64 F)bs bo buf(X Y:word 64->N->Prop):
YlL s bs bo buf X ->(forall b len,Y b len ->X b len) ->YlL s bs bo buf Y.
Proof.
intros Facts Sub h r ix H Ret Name W Ready;destruct(Facts h r ix H Ret Name W Ready)as(Bd&Buf&R&I).
split;[intros b len P;exact(Bd b len(Sub b len P))|split;[intros b len P;exact(Buf b len(Sub b len P))|split]].
- intros b len p k P Sg;exact(R b len p k(Sub b len P)Sg).
- intros b len p k P Sg;exact(I b len p k(Sub b len P)Sg).
Qed.
End QA0.

Module Qbo7.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qb7q Qb7u QO3 QEJ Qb7g Qb7h Q2o Qbz QaI Qb9 Qcj Qas QY Qad QbR Qae Qa5 Qaq.

 
Definition Yh1z {F}(en t:state 64 F)(buf:word 64):=
(forall h0 h,Yo en h0 ->Yo t h ->w2n h0<=w2n h) /\
forall h ix,Yo t h ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx ix)) ->YaB t h ix ->
exists h0 ref,Yo en h0/\FLOOKUP(globals en)(Yag true)=Some(ValWord(Yx ref)) /\YaB en h0 ref/\
Yx ix=Yx ref/\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))) /\Yav(fun b len=>b=buf/\len=64)ix.

 
Definition Yh20 {F}(t:state 64 F)bs:=
forall h st r,Yo t h ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st)) ->YaB t h st ->
Ybe t h r ->Yx r=Yaa(memory t)bs 72 ->builder_indices_apart r st.

Theorem Yh21 {F}(s t:state 64 F)bs hp top ix next old q:
Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s hp ix ->
Yj s bs 72=Word(Yx old) ->YaB s hp old ->
FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx next)) ->YaB t top next ->
Yx next=Yx ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->
Yj t bs 72=Word(Yx q) ->Ybe t top q ->
(q=old \/Yf1R t q) ->Ysh s bs ->
Yh20 t bs.
Proof.
intros P Nx Rx Read Rold Nt Rnext Loc Move Field Rq Class(Pair&Block).
assert(Identify:forall h st,FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st)) ->YaB t h st ->st=next).
{ intros h st N R;apply(Ya7 t h top st next(YaQ t h st R)(YaQ t top next Rnext));rewrite Nt in N;now injection N. }
intros h st r H N Rs Rr Eq;rewrite(Identify h st N Rs).
change(Yx r=theWord(Yj t bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(r=q)by(exact(Ya7 t h top r q Rr Rq Eq));subst r.
destruct Class as[->|Apart];[|rewrite<-(Identify h st N Rs);exact(Apart h st H N Rs)].
apply Yf0z;apply(Yf10 s t hp top ix old next Rold Rnext Loc Move).
apply Yf0z;apply(Block hp ix old P Nx Rx Rold);change(Yx old=theWord(Yj s bs 72));now rewrite Read.
Qed.
End Qbo7.

Module Qbo8.
Import Qbo0 Qbo3 Qb74 Q95 Qbnd Qbnb Qy4 Qbnn Qbnl Qbnp QVm QbnY QCS.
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
Import Qaz Qcc Qcr QeQ QY Qan QLv Qbnr.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Qaqe Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV QLb QeG QbnT Qb6A Qkj QxP.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QbnU Qb71 Qb6i Qjz QBf Qx5 Qkj QcL Qaxi Qes QuD Qarp Qara Qaro Qay3 Qpv QrJ Qpq QPP Qcp Q95 Qvo Qb7s Qb7t Qbnw Qbnx Qaxr Qau.

Import Qbo4 Qb7u Qb7v QO3 Qah.
Local Example storage_keeps_account_index_binding:
forallb(Qah.entry_ok(Yag false)Yhh)(functions guestAst)=true/\keeps_key(Yag false)Yhh index_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qbo5 Qb4N Qb7f QBh QCn QFm QA0 Qbo7.
Theorem Yh22 input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r readout(wanted:word 64->Prop):
let kept:=Yezn en hp dir registry R ks ns ord half parts records zones in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
FLOOKUP(globals en)YbA=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ya en(strlit "key")slot ->
Tables en ->Yby en msg ->
(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n/\YB b n a) ->
Yni en tx addr ->
(forall u hp,reached index_body en Yco u ->Tables u ->Yo u hp ->
exists nib X,FLOOKUP(globals u)YaH=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\
YEr u X/\Yjr u bs tx msg owns X/\
YwN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
(forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yx ix)) ->
YaB u hp ix ->forall b n,YZ ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n/\YB b n a)) ->
(forall u hp,reached index_body en(YhF true)u ->Tables u ->Yo u hp ->
exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\
(forall b n,X b n ->YU b n buf 64) /\YDR u hp buf X/\Yjr u bs tx msg owns X/\
YwN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
(forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yx ix)) ->YaB u hp ix ->forall b n,YZ ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n/\YB b n a)) ->
Yfd X origin en hp registry R packet ->YkY registry R records zones ->
YcM en hp dir parts records zones ->sourceBase<=w2n dir ->
accounts_at en hp dir(YuZ registry R X)(YFM registry)ks ns ord half ->
Yoj en hp bo readout bs r ->
w2n bs+80<=w2n(Yx r) ->w2n bo+72<=w2n hp ->w2n readout+48<=w2n hp ->
Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->
(forall b n,YET bs r b n ->YU b n buf 64) ->
(forall before mid q,reached index_body en Yco before ->Yoj before mid bo readout bs q ->
Yx q=Yx r ->YEr before(YET bs q)) ->
(forall b len,kept b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) ->(forall b len,kept b len ->YU b len buf 64) ->
88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->sourceBase<=w2n hp ->
FLOOKUP(globals en)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->
YaB en hp ix ->Yav(Yum kept buf)ix ->w2n bs<=w2n(Yx ix) ->
Yav kept r ->Yav(YZ ix)r ->
sourceBase<=w2n ws ->YbU en hp ws item ->Yav(YeO9 kept buf ix)item ->
(forall b n,YW4 ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yav(YW4 ws item)r ->
(forall b n,YW4 ws item b n ->YU b n buf 64) ->
(forall before cache h,reached index_body en Yco before ->Yo before h ->w2n h<=w2n Yz ->
lower<=clock(snd(evaluate(Yco,before))) ->YbU before h ws item ->
reached Yco before YvM cache ->exists h',Yo cache h' /\YbU cache h' ws item) ->

Ydm en bs tx buf arr msg owns X ->
forall peers:word 64->N->Prop,
(forall b len,Yh1C en bs tx msg b len ->peers b len) ->
(forall b len,peers b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) ->
(forall b len,peers b len ->YU b len buf 64) ->
Yav(Yum peers buf)ix ->Yav peers r ->Yav(YeO9 peers buf ix)item ->
Ysh en bs ->YaB en hp r ->Yrt en hp parts records zones ix ->(forall b len,YZ ix b len ->X b len) ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Ydm t bs tx buf arr msg owns(YgN en t X) /\
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu(YgN en t X)t dir packet) /\named_storage_index_covered t(YgN en t X) /\ Ysh t bs/\Y4b t bs) /\Yby t msg/\(YmK en t tx wanted/\YOR en t tx/\Yb8 peers en t/\YlL t bs bo buf peers/\Yh1z en t buf/\Yh20 t bs).
Proof.
intros kept owns Tables D start Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Group Private Dir Db AT Row Before Bo Out H Pal Hi Floor Apart CacheRows Sizes Diff BufLow BufBs BufEnd BufAl HpLow Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Work peers Includes Bounds Buffer IxPeer RowPeer CachePeer Sep0 ReadyRow CI CoverIx Run Cut.
destruct(Yh1W input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret wanted D Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Run Cut)as((Ts&Stable) &Obs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Men.
destruct(Yh1n input ctxt s0 k sys en t lower bs bo readout hp r addr buf ret hp kept ix ws item D Sys At U Pair Row H Pal Hi Floor A KB Apart Sizes Diff BufLow BufBs BufEnd BufAl HpLow(N.le_refl _)Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Cut)as((top2&next&Ptr2&Al2&Grow2&Name2&Width2&Ready2&Apart2&Addr2&Origin2) &Keep2).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts")).
{ destruct Ts as(_&h&ps&rs&zs&os&fs&idx&P&Dt&_);rewrite(proj1(proj2 Dt)),(proj1(proj2 Dir));reflexivity. }
pose proof(Yezr X(YgN en t X)origin en t hp registry R packet dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet(w2n stop-w2n packet)msg fence first owns Group Private Dir Db Men AT(ex_intro _ top2(conj Ptr2(conj Al2 Grow2)))Keep2 Dom Byte Names Ts(fun h Ht=>Yezu en t hp h X H Ht))as Reg.
destruct(Yh1v en t hp top2 dir parts records zones ix next Dir CI Men Dom Byte Ptr2(proj1 Grow2)Names(fun b len Dp a C=>Keep2 b len a(or_intror Dp)C)Ready2 Addr2 Origin2)as(more&EndDir&CN).
assert(NextReg:=Yf0y t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YgN en t X)top2 more records zones next Reg EndDir Name2 Width2 CN).
assert(NextCover:named_storage_index_covered t(YgN en t X)).
{ intros h other PH Ng Rg;assert(other=next)by(apply(Ya7 t h top2 other next(YaQ t h other Rg)(YaQ t top2 next Ready2));rewrite Name2 in Ng;now injection Ng).
subst other;exact(Yezv en t hp top2 X ix next H Ptr2 Ready2 Addr2 Origin2 CoverIx). }
pose proof(proj2(Yh1n input ctxt s0 k sys en t lower bs bo readout hp r addr buf ret hp peers ix ws item D Sys At U Pair Row H Pal Hi Floor A KB Apart Bounds Buffer BufLow BufBs BufEnd BufAl HpLow(N.le_refl _)Id Width Ready IxPeer IxBs RowPeer Both WsLow WC CachePeer CacheBounds CacheApart CacheBuf Entries Run Cut))as AllPeerWords.
assert(PeerWords:Yb8(Yf1W en bs tx msg)en t)by(intros b len a Part W;exact(AllPeerWords b len a(Includes b len(or_introl Part))W)).
assert(OuterWords:YOR en t tx).
{ destruct(proj1 Init)as(_&_&_&_&_&_&_&_&Tx&_);exact(Yh1D en t bs tx msg fence Tx(fun b len a Part W=>AllPeerWords b len a(Includes b len Part)W)). }
assert(Getter:forall g z v,reached index_body en(YRo true)g ->Ya g(strlit "addr")addr ->Tables g ->Yby g msg ->Yni g tx addr ->evaluate(YRo true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer&SlotField&Indexed)Get Time.
exact(proj1(proj1(Yh1V input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(Yn _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Cache u h(Yn _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(YhF true)pre ->Tables pre ->Yo pre h ->exists Z,(forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h) /\(forall b n,Z b n ->YU b n buf 64) /\YDR pre h buf Z/\Y7 pre bs tx msg fence first owns/\Yjr pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Fresh pre h Site Tb Ph)as(Z&B&Diff0&Live&C&Rest);exists Z;exact(conj B(conj Diff0(conj Live(conj(proj1 Tb)C)))). }
destruct(Yh1t input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first readout hp r addr slot ret D Sys At U Pair Row Before Bo Out H Pal Hi Floor Source A KB ltac:(pose proof(w2n_lt hp);lia)Apart CacheRows HpLow BufLow BufEnd BufAl BsHi BufHi Init Sep K Getter FreshRow Run Cut)
as(h&q&P&_&_&Eq&Loc&Ret&Choice).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))as ReadyQ.
assert(TopEq:h=top2)by(unfold Yo in P,Ptr2;rewrite Ptr2 in P;now injection P);subst h.
destruct storage_keeps_account_index_binding as(Closed&AtKey).
assert(Orig:=Yf1Y en t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Init(Yap _ _ Closed(_,en)(proj1 Men)AtKey _ _ Run)PeerWords).
pose proof(Yf1Z en t bs hp top2 ix next r q H Id Ready(proj2(proj1(proj2 Row)))ReadyRow Name2 Ready2 Addr2 Origin2(proj2(proj1(proj2 Ret)))ReadyQ Choice Orig Sep0)as SepT.
assert(Bound:Y4b t bs).
{ intros h' other P' N' R';assert(other=next)by(apply(Ya7 t h' top2 other next(YaQ t h' other R')(YaQ t top2 next Ready2));rewrite Name2 in N';now injection N').
subst other;rewrite Addr2;exact IxBs. }
assert(NextPeers:YlL t bs bo buf peers).
{ intros h a other Ph Ra N S G.
assert(h=top2)by(unfold Yo in Ph,Ptr2;rewrite Ptr2 in Ph;now injection Ph);subst h.
assert(a=q).
{ apply(Ya7 t top2 top2 a q(proj1(proj2(proj2(proj2(proj2(proj2 Ra))))))ReadyQ).
pose proof(proj2(proj1(proj2 Ra)));pose proof(proj2(proj1(proj2 Ret)));congruence. }
subst a;exact((Yh1x t bs bo buf peers hp top2 r q ix next Bounds Buffer RowPeer(fun b len p w C Sg=>IxPeer b len p w(or_introl C)Sg)Ptr2(proj1 Grow2)Ra Name2 Ready2 Eq Loc Addr2 Origin2)top2 q other Ptr2 Ra N S G). }
assert(Moved:Yh1z en t buf).
{ split.
{ intros h0 h P0 P';unfold Yo in P0,P',H,Ptr2;rewrite H in P0;rewrite Ptr2 in P';injection P0 as<-;injection P' as<-;exact(proj1 Grow2). }
intros h other P' N' R';assert(other=next)by(apply(Ya7 t h top2 other next(YaQ t h other R')(YaQ t top2 next Ready2));rewrite Name2 in N';now injection N').
subst other;exists hp,ix;refine(conj H(conj Id(conj Ready(conj Addr2(conj Origin2 _))))).
intros b len p w Bf Sg;exact(Apart2 b len p w(or_intror Bf)Sg). }
pose proof(Yh21 en t bs hp top2 ix next r q H Id Ready(proj2(proj1(proj2 Row)))ReadyRow Name2 Ready2 Addr2 Origin2(proj2(proj1(proj2 Ret)))ReadyQ Choice Sep0)as Row72.
refine(conj(conj _(conj NextReg(conj NextCover(conj SepT Bound))))(conj Stable(conj Obs(conj OuterWords(conj AllPeerWords(conj NextPeers(conj Moved Row72))))))).
apply(Yf1X en t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp r readout ret Men Run Init
(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)Work PeerWords H Row);exists top2,q;auto.
Qed.
End Qbo8.

Module Qbo9.
Import Qf3 Qio QaO.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Qaqe Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV QLb QeG QbnT Qb6A Qkj QxP.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QbnU Qb71 Qb6i Qx5 Qkj QcL Qaxi Qes QuD Qarp Qara Qaro Qay3 Qaxr Qpv QrJ Qpq QPP Qcp Qb7F Qb72 Qb73 QbnV Qd7 Qvo QXz Qjz QBf QBh QFm Qem.
Theorem YUE {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
YdN en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X en dir packet) ->
Ydm en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
exists origin registry R ks ns ord half parts records zones hp row st,
let kept:=Yezn en hp dir registry R ks ns ord half parts records zones in
FLOOKUP(globals en)(Yag true)=Some(ValWord(Yx st)) /\Yau st=60/\Yrt en hp parts records zones st/\
Yo en hp/\Yfd X origin en hp registry R packet/\YkY registry R records zones/\
YcM en hp dir parts records zones/\sourceBase<=w2n dir/\accounts_at en hp dir(YuZ registry R X)(YFM registry)ks ns ord half/\
Yan en bs 72(Yx row) /\YaB en hp row/\Yau row=20/\table_stride row=24/\
Yv1 dir records zones(w2n bs) /\Ycw parts records zones buf 64/\
Yav kept row/\Yoj en hp bo bo bs row/\w2n bs+80<=w2n(Yx row) /\
forall b len,kept b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b/\YU b len buf 64.
Proof.
intros(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &st&Named&SizeSt&ProtectedSt) &IX)
(_&Xbuf&Prefix&Index&_)Bound End BsLow BoLow BoFit.
destruct Accounts as(_&Addr&AC);destruct(YJO en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl en bs _ _ YaF B Member)as(xs&row&ys&Eq&Slot&W&Str).
assert(Old:List.In row old)by(rewrite Eq;apply in_elt).
assert(InR:List.In row(old++fresh))by(apply in_or_app;auto).
pose proof(Strong row InR(or_introl Old))as RR.
assert(Lo:Yv1 dir records zones(w2n bs)).
{ destruct Floor as(D&Rec&Z);split;[lia|split;[intros ad A;specialize(Rec ad A);lia|intros ad k b size A J;specialize(Z ad k b size A J);lia]]. }
assert(Buf:Ycw parts records zones buf 64)by(exact(proj1(proj2(proj2(proj2 Regions))))).
exists origin,registry,R,ks,ns,ord,half,parts,records,zones,hp,row,st;cbn zeta;split;[exact Named|split;[exact SizeSt|split;[exact ProtectedSt|]]].
refine(conj H(conj Group(conj Private(conj Dir(conj Addr(conj AT(conj Slot(conj RR(conj W(conj Str(conj Lo(conj Buf _)))))))))))).
split.
- intros b len p size Kept Piece.
exact(Y4c X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir
(Index hp row H RR(or_introl(proj2 Slot))p size Piece)(Sep row InR p size Piece)b len Kept).
- set(regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Owned:regular bo 72)by(unfold regular,Ydi,Ybq,journal_output_regions,YKd;auto 12).
assert(Pref:regular(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;right;right;right;right;right;auto).
pose proof(proj2(proj1 G row InR))as Apart.
assert(Outside:YnB bo 72(Yx row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))(array_order(table_arrays_at row))(YcZ(table_arrays_at row))(table_stride row)).
{ repeat split;apply(Apart bo 72 _ _ Owned);unfold YZ,YJQ,YtE;auto 8. }
pose proof Runtime as(h&os&fs&ws&HP&A&Max&BL&TL&MF&Fst&Limit0&Bs&_).
unfold Yo in HP,H;rewrite H in HP;injection HP as<-.
split.
+unfold Yoj;refine(conj Bs(conj Slot(conj BsLow(conj _(conj _(conj(YaQ en hp row RR)(conj Str(conj Outside(conj _ _)))))))));try lia.
*intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
*intros b len a Piece Cell E;subst a;pose proof(Apart bo 72 b len Owned Piece);unfold YB in Cell;rewrite Yq in Cell by lia;unfold YU in*;lia.
+split.
*pose proof(Apart(n2w 88)(w2n bs+80-88)(Yx row)88 Pref(or_introl(conj eq_refl eq_refl)))as Past;unfold YU in Past;change(w2n(n2w 88:word 64))with 88 in Past;pose proof(proj1 RR)as RowLow;change sourceBase with 2701131776 in RowLow;lia.
*intros b len Kept;destruct(Yezo X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Kept)as(L&Size&Last).
refine(conj L(conj Size(conj Last(conj _ _)))).
-- exact(Yf0F X origin en hp dir registry R ks ns ord half parts records zones packet(w2n bs)(w2n arr+128-88)Group AT Dir Lo Prefix ltac:(lia)b len Kept).
-- exact(Y4c X origin en hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xbuf Buf b len Kept).
Qed.
End Qbo9.

Module QboA.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qae Qcj Qkj Qaq QaQ Qac QbR QaI Qad Qb9 QlS Qbb QaW Qbd Qas QY QaH QkX Qbj Qb35 Qb7g Qbz Qbo7 Qy6.

 
Definition YPO(bs tx:word 64)(rows:list table_instance)(b:word 64)(len:N):Prop:=
(b=bs/\len=72) \/(b=tx/\len=72) \/exists q,List.In q rows/\YZ q b len.

Lemma Yh23:forall spec,List.In spec block_rows ->record_offset spec+8<=72.
Proof. intros spec I;cbn[block_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.

Lemma Yh24 {F}(s t:state 64 F)hu h bs tx rows:
memaddrs t=memaddrs s ->be t=be s ->w2n hu<=w2n h ->Yb8(YPO bs tx rows)s t ->
(forall r,List.In r rows ->Ybe s hu r) ->forall r,List.In r rows ->Ybe t h r.
Proof.
intros D Be Le Keep Rd r In;destruct(Rd r In)as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yly s t hu h _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In S))))C).
Qed.

 
Theorem Yh25 {F}(s t:state 64 F)bs tx buf arr hu os0 r72 fs:
memaddrs t=memaddrs s ->be t=be s ->Yo s hu ->
List.Forall2(YaR s bs)block_rows os0 ->YaR s bs YaF r72 ->
List.Forall2(YaR s tx)tx_rows fs ->
(forall r,List.In r((os0++[r72])++fs) ->Ybe s hu r) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hu ->
Yb8(YPO bs tx(os0++fs))s t ->
Yh1z s t buf ->Yh20 t bs ->
Yj8 s bs tx buf arr ->Yj8 t bs tx buf arr.
Proof.
intros D Be Hu Bl0 B72 Tr Rd BsBuf BufTx TxHu Keep(Grow&Moved)Row72 P h' old' fresh' ix H' B' T' R' G' I'.
destruct(Moved h' ix H' G' I')as(h0&ref&H0&G0&I0&Addr&Rel&Buf).
unfold Yo in H0,Hu;rewrite Hu in H0;injection H0 as<-.
assert(Bl:List.Forall2(YaR s bs)(block_rows++[YaF])(os0++[r72]))
by(apply List.Forall2_app;[exact Bl0|constructor;[exact B72|constructor]]).
destruct(P hu(os0++[r72])fs ref Hu Bl Tr Rd G0 I0)as(S1&S2&S3).
pose proof(Grow hu h' Hu H')as Le.
assert(Lift:forall b len,w2n b+len<=w2n hu ->(forall c k,YZ ref c k ->YU b len c k) ->
forall c k,YZ ix c k ->YU b len c k).
{ intros b len E A c k S;destruct(Yeow t hu h' ref ix c k I' Addr Rel S)as[O|Hi];[exact(A c k O)|left;lia]. }
assert(Kept:forall r,List.In r(os0++fs) ->Ybe t h' r).
{ apply(Yh24 s t hu h' bs tx(os0++fs)D Be Le Keep).
intros r In;apply Rd;apply List.in_app_iff in In;apply List.in_app_iff;destruct In as[In|In];[left;apply List.in_app_iff;now left|now right]. }
assert(KeepRec:forall base,(base=bs \/base=tx) ->forall a,YB base 72 a ->memory t a=memory s a).
{ intros base[->| ->]a C;[exact(Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)|exact(Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)]. }
pose proof(w2n_lt buf);pose proof(w2n_lt hu).
assert(Bt:List.Forall2(YaR t bs)block_rows os0)
by(exact(Y3H s t bs block_rows os0 72 D ltac:(lia)Yh23(KeepRec bs(or_introl eq_refl))Bl0)).
assert(Tt:List.Forall2(YaR t tx)tx_rows fs)
by(exact(Y3H s t tx tx_rows fs 72 D ltac:(lia)Yf1d(KeepRec tx(or_intror eq_refl))Tr)).
destruct(List.Forall2_app_inv_l _ _ B')as(o1&o2&B1&B2& ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(Ysz t h' h' bs block_rows o1 os0 B1 Bt);[intros r I;apply R';apply List.in_app_iff;left;apply List.in_app_iff;now left|].
intros r I;apply Kept;apply List.in_app_iff;now left. }
assert(E2:fresh'=fs).
{ apply(Ysz t h' h' tx tx_rows fresh' fs T' Tt);[intros r I;apply R';apply List.in_app_iff;now right|].
intros r I;apply Kept;apply List.in_app_iff;now right. }
subst o1 fresh'.
split;[rewrite Addr;exact S1|split;[|exact Buf]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p&In&PS)]].
- apply(Lift(n2w 88)(w2n bs+80-88)ltac:(change(w2n(n2w 88:word 64))with 88;lia) (fun c k=>S2 _ _ c k(or_introl(conj eq_refl eq_refl)))c k Sg).
- apply(Lift tx 72 ltac:(lia) (fun c k=>S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl))))c k Sg).
- apply List.in_app_iff in In;destruct In as[In|In];[apply List.in_app_iff in In;destruct In as[In|[->|[]]]|].
+assert(Ip:List.In p((os0++[r72])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;now left).
destruct(Rd p Ip)as(L&W&Wide&Live).
destruct(YcA s hu _ _ _ _ Live L Wide b len PS)as(_&_&End).
apply(Lift b len End(fun c k=>S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS)))))c k Sg).
+assert(At:Yx p=Yaa(memory t)bs 72).
{ destruct Br as((_&Slot) &_);assert(O:record_offset YaF=72)by(vm_compute;reflexivity).
rewrite O in Slot;change(Yx p=theWord(Yj t bs 72));rewrite Slot;reflexivity. }
assert(Ip:List.In p((os0++[p])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;right;now left).
exact(Row72 h' ix p H' G' I'(R' p Ip)At b len c k PS Sg).
+assert(Ip:List.In p((os0++[r72])++fs))by(apply List.in_app_iff;now right).
destruct(Rd p Ip)as(L&W&Wide&Live).
destruct(YcA s hu _ _ _ _ Live L Wide b len PS)as(_&_&End).
apply(Lift b len End(fun c k=>S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS)))))c k Sg).
Qed.

Import QaR Qara.
Lemma Yh26(os0 fs:list table_instance)r72 q:List.In q(os0++fs) ->List.In q((os0++[r72])++fs).
Proof. intros I;apply List.in_app_iff in I;apply List.in_app_iff;destruct I as[I|I];[left;apply List.in_app_iff;now left|now right]. Qed.

 
Theorem Yh27 {F}(s:state 64 F)bs tx buf arr msg fence first owns bo:
Y7 s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->owns buf 64 ->owns tx 72 ->
88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Yj8 s bs tx buf arr ->
exists hu os0 r72 fs,Yo s hu/\List.Forall2(YaR s bs)block_rows os0/\YaR s bs YaF r72/\
List.Forall2(YaR s tx)tx_rows fs/\(forall r,List.In r((os0++[r72])++fs) ->Ybe s hu r) /\w2n tx+72<=w2n hu/\
(forall hp r ix,Yo s hp ->Yoj s hp bo bo bs r ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->YaB s hp ix ->
(forall b len,YPO bs tx(os0++fs)b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\
(forall b len,YPO bs tx(os0++fs)b len ->YU b len buf 64) /\Yav(YPO bs tx(os0++fs))r/\Yav(YPO bs tx(os0++fs))ix).
Proof.
intros(hu&os&fs&ws&Hu&_&_&BsTx&TxF&FM&MF&FH&_&_&Bl&Tr&_&Gr&Uniq&_)Pre Bf Tx Low BsBuf BufTx P.
destruct(List.Forall2_app_inv_l _ _ Bl)as(os0&o2&B0&B2& ->).
inversion B2 as[|spec r72 sl ol B72 Bnil];subst.
inversion Bnil;subst.
assert(InAll:forall r,List.In r((os0++[r72])++fs) ->List.In r(((os0++[r72])++fs)++ws))by(intros r I;apply List.in_app_iff;now left).
assert(Rd:forall r,List.In r((os0++[r72])++fs) ->Ybe s hu r)by(intros r I;exact(proj1(proj1 Gr r(InAll r I)))).
assert(Ap:forall r,List.In r((os0++[r72])++fs) ->Yav owns r)by(intros r I;exact(proj2(proj1 Gr r(InAll r I)))).
assert(I72:List.In r72((os0++[r72])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;right;now left).
assert(Distinct:forall q,List.In q(os0++fs) ->Yx r72<>Yx q).
{ intros q I E.
rewrite !List.map_app,<-!List.app_assoc in Uniq;cbn[List.app List.map]in Uniq.
apply(List.NoDup_remove_2 _ _ _ Uniq).
apply List.in_app_iff in I;rewrite E;destruct I as[I|I];apply List.in_app_iff;[left;now apply List.in_map|right;apply List.in_app_iff;left;now apply List.in_map]. }
assert(Above:forall q b len,List.In q((os0++[r72])++fs) ->YZ q b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hu/\88<=w2n b/\24<=len).
{ intros q b len I S;destruct(Rd q I)as(L&W&Wide&Live).
destruct(YcA s hu _ _ _ _ Live L Wide b len S)as(B1&B3&B4).
pose proof(Ap q I _ _ b len Pre S)as A;unfold YU in A;change(w2n(n2w 88:word 64))with 88 in A;lia. }
assert(O:record_offset YaF=72)by(vm_compute;reflexivity).
assert(TxHu:w2n tx+72<=w2n hu)by lia.
exists hu,os0,r72,fs;refine(conj Hu(conj B0(conj B72(conj Tr(conj Rd(conj TxHu _)))))).
intros hp r ix H Ret Name Size Ready.
unfold Yo in H,Hu;rewrite Hu in H;injection H as<-.
assert(r=r72).
{ destruct Ret as(_& (_&Slot) &_&_&_&RdR&_).
destruct B72 as((_&G72) &_);rewrite O in G72.
apply(Ya7 s hu hu r r72 RdR(Rd r72 I72));rewrite Slot in G72;now injection G72. }
subst r.
destruct(P hu(os0++[r72])fs ix Hu Bl Tr Rd Name Ready)as(S1&S2&S3).
split;[|split;[|split]].
- intros b len[(-> & ->)|[(-> & ->)|(q&I&S)]];[lia|lia|].
destruct(Above q b len(Yh26 os0 fs r72 q I)S);lia.
- intros b len[(-> & ->)|[(-> & ->)|(q&I&S)]];unfold YU;[lia|lia|].
pose proof(Ap q(Yh26 os0 fs r72 q I)buf 64 b len Bf S)as A;unfold YU in A;lia.
- intros b len c k K Sc;pose proof(Above r72 c k I72 Sc)as(Cb&_).
destruct K as[(-> & ->)|[(-> & ->)|(q&I&S)]].
+unfold YU;lia.
+exact(Ap r72 I72 tx 72 c k Tx Sc).
+exact(proj2 Gr r72 q(InAll r72 I72)(InAll q(Yh26 os0 fs r72 q I))(Distinct q I)b len c k S Sc).
- intros b len c k K Sc;destruct K as[(-> & ->)|[(-> & ->)|(q&I&S)]].
+pose proof(S2(n2w 88)(w2n bs+80-88)c k(or_introl(conj eq_refl eq_refl))Sc)as A;unfold YU in A|-*;change(w2n(n2w 88:word 64))with 88 in A;lia.
+exact(S2 tx 72 c k(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
+exact(S2 b len c k(or_intror(or_intror(ex_intro _ q(conj(Yh26 os0 fs r72 q I)S))))Sc).
Qed.
End QboA.

Module QboB.
Import QbnR Qbnd Qbnb Qy4 Qbnn Qbnl Qbnp QVm QbnY QCS Qbnq.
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
Import Qaz Qcc Qcr QeQ QY Qan QLv Qbnr.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qa9 QVx Qay0 Qfg Qvp Qah Qkj QGO Qxb Q65 QG.
Local Abbreviation YgP:=(YhF true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydj YgP=true/\keeps_key(strlit "ts")YAP YgP=true.
Proof. split;reflexivity. Qed.
Import QbG QaA QGO ProtectedGlobal Qab QZ QLv Qb67 QeH QxP QfH Qb69 QiC Qje.
Import panLang.
Import Qb9B Qarp Qaqe Q2b Qh8 QdE QaM Qcq QG QfC Qan QbH Qg4 Qao QbN Qau Qaj QcB Qai QfQ Qcv QbNL QbNM QCS QaV QLb QeG QbnT Qb6A Qkj QxP.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QbnU Qb71 Qb6i Qjz QBf Qx5 Qkj Qaxi Qes QuD Qarp Qara Qaro Qay3 Qaxr Qpv QrJ Qpq QPP Qcp Qb7F Qb72 QbnV Qd7 Qvo QbnW Qb73 Qb6s Qbns Qbnt Qcd QbMO QcL Qbnc Qb7t Qbny Q95 Qbo8 QCn Qbo9 QBh QO3 QM9 QFm Qbz QA0 Qbo7 QboA QgE Qaz.
 
Definition scan_extra {F}(en:state 64 F)bs tx arr(X:word 64->N->Prop)b len:Prop:=
X b len \/ (b=YE bs/\len=Yc6(YE bs)arr) \/
exists h os r72 fs,Yo en h/\
List.Forall2(YaR en bs)block_rows os/\YaR en bs YaF r72/\
List.Forall2(YaR en tx)tx_rows fs/\
(forall r,List.In r((os++[r72])++fs) ->Ybe en h r) /\
YPO bs tx(os++fs)b len.

Import QtW.
 
Definition Yvi {F}(en:state 64 F)sources b len:Prop:=
YdB sources b len \/
exists h ix,Yo en h/\FLOOKUP(globals en)(Yag true)=Some(ValWord(Yx ix)) /\
YaB en h ix/\YZ ix b len.

Definition Yh28 {F}(en:state 64 F)hp bs tx arr buf msg dir packet X scope r item:Prop:=
(forall b len,YZ item b len ->w2n b+len<=w2n bs) \/
(Yav(YZ item)r/\Yav(fun b len=>b=buf/\len=64)item/\
Yav(Yh1C en bs tx msg)item/\
(forall b len,w2n bs<=w2n b ->scan_extra en bs tx arr scope b len ->
forall p width,YZ item p width ->YU b len p width) /\
Yh0z en hp bs buf dir packet X r item).

Definition YVd {F}(start en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)(X scope:word 64->N->Prop):Prop:=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
forall hp r ix,Yo en hp ->Yoj en hp bo bo bs r ->
FLOOKUP(globals en)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->YaB en hp ix ->
exists addr slot ws item,Ya en(strlit "addr")addr/\Ya en(strlit "key")slot/\
(forall u hp,reached index_body en Yco u ->Tables u ->Yo u hp ->
exists nib X,FLOOKUP(globals u)YaH=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\
YEr u X/\Yjr u bs tx msg owns X/\
YwN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
(forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yx ix)) ->
YaB u hp ix ->forall b n,YZ ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n/\YB b n a)) /\
(forall u hp,reached index_body en(YhF true)u ->Tables u ->Yo u hp ->
exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\
(forall b n,X b n ->YU b n buf 64) /\YDR u hp buf X/\Yjr u bs tx msg owns X/\
YwN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
(forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yx ix)) ->YaB u hp ix ->forall b n,YZ ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n/\YB b n a)) /\
(forall before mid q,reached index_body en Yco before ->Yoj before mid bo bo bs q ->
Yx q=Yx r ->YEr before(YET bs q)) /\
sourceBase<=w2n ws/\
YbU en hp ws item/\
(w2n ws+40<=w2n bs/\Yh28 en hp bs tx arr buf msg dir packet X scope r item) /\Yav(YZ ix)item/\
Ya9 start ws/\
let peers:=Yh1C en bs tx msg in
Yav(Yum peers buf)ix.
Theorem Yh29 input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X(extra scope:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YdN en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X en dir packet) ->
Ydm en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
Yby en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n/\YB b n a) ->
(forall h,Yo en h ->w2n bo+72<=w2n h) ->
(forall hp st,Yo en hp ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yx st)) ->YaB en hp st ->w2n bs<=w2n(Yx st)) ->Ysh en bs ->
(forall h st,Yo en h ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yx st)) ->YaB en h st ->forall b len,YZ st b len ->X b len) ->
(forall addr,Ya en(strlit "addr")addr ->Yni en tx addr) ->
(forall hp r ix,Yo en hp ->Yoj en hp bo bo bs r ->
FLOOKUP(globals en)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->YaB en hp ix ->
(forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\
(forall b len,extra b len ->YU b len buf 64) /\Yav extra r/\Yav extra ix) ->
(forall b len,extra b len ->scan_extra en bs tx arr scope b len) ->
YVd start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Ydm t bs tx buf arr msg owns(YgN en t X) /\
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu(YgN en t X)t dir packet) /\named_storage_index_covered t(YgN en t X) /\Ysh t bs/\Y4b t bs) /\Yby t msg/\(YmK en t tx wanted/\YOR en t tx/\Yb8 extra en t/\YlL t bs bo buf extra/\Yh1z en t buf/\Yh20 t bs/\Yb8(Yh1C en bs tx msg)en t).
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room HeaderFloor Separation Covers ArgKey Geometry ScopeX Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YUE en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
pose proof(HeaderFloor hp ix H Name Live)as IxLow.
assert(ReadRowAddr:Yx r=Yaa(memory en)bs 72)by(change(Yx r=theWord(Yj en bs 72));now rewrite(proj2 Bind)).
pose proof(YDt r ix(proj2 Separation hp ix r H Name Live Ready ReadRowAddr))as RowsApart.
assert(SepBuf:forall b n,YET bs r b n ->YU b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_).
assert(ht=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybl en bs _ _ YaF Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yj en bs 72=Word(Yx q))in Field.
assert(q=r)by(apply(Ya7 en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YU in*;lia. }
pose proof WC as(_&_&_&WsBefore&Base&Wide&Stride&Contents).
assert(Bounds:forall b n,YZ item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp)by(exact(Yha _ _ _ _ _ _ Contents Base Stride)).
pose proof(Bounds(Yx item)88(or_introl(conj eq_refl eq_refl)))as HB.
assert(CacheBounds:forall b n,YW4 ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b len[(-> & ->)|C];[unfold sourceBase in WsLow;lia|exact(Bounds b len C)]. }
pose proof(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(Yh1E en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp r Ts BsLow Order BsBuf BufTx H Ret)as Geo.
assert(PB:forall b len,Yh1C en bs tx msg b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b)by(intros b len C;exact(proj1(Geo b len C))).
assert(PA:forall b len,Yh1C en bs tx msg b len ->YU b len buf 64)by(intros b len C;exact(proj1(proj2(Geo b len C)))).
assert(PR:Yav(Yh1C en bs tx msg)r)by(intros b len p width C Seg;exact(proj2(proj2(Geo b len C))p width Seg)).
pose proof(Yh1X en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns hp r Ts Ret)as Above.
assert(CacheRead:Yav(YW4 ws item)r).
{ intros b len p size Cell Piece;specialize(Above p size Piece);destruct Cell as[(-> & ->)|C];unfold YU;[lia|destruct CacheSeg as[L|[R0 _]];[specialize(L b len C);lia|exact(R0 b len p size C Piece)]]. }
assert(CacheBuf:forall b n,YW4 ws item b n ->YU b n buf 64).
{ intros b len[(-> & ->)|C];unfold YU;[lia|destruct CacheSeg as[L|[_[B0 _]]];[specialize(L b len C);lia|pose proof(B0 buf 64 b len(conj eq_refl eq_refl)C);unfold YU in*;lia]]. }
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
assert(ht=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
destruct(Geometry hp r ix H Ret Name Size Live)as(EB&EA&ER&EI).
set(combined:=fun b len=>Yh1C en bs tx msg b len \/extra b len).
assert(CB:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b)by(intros b len[C|C];[exact(PB b len C)|exact(EB b len C)]).
assert(CA:forall b len,combined b len ->YU b len buf 64)by(intros b len[C|C];[exact(PA b len C)|exact(EA b len C)]).
assert(CR:Yav combined r)by(intros b len p w[C|C]Sg;[exact(PR b len p w C Sg)|exact(ER b len p w C Sg)]).
assert(CI:Yav(Yum combined buf)ix).
{ intros b len p w[[C|C]|Buf]Sg;[exact(PI b len p w(or_introl C)Sg)|exact(EI b len p w C Sg)|exact(PI b len p w(or_intror Buf)Sg)]. }
enough(Post:(Ydm t bs tx buf arr msg owns(YgN en t X) /\
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu(YgN en t X)t dir packet) /\named_storage_index_covered t(YgN en t X) /\Ysh t bs/\Y4b t bs) /\Yby t msg/\YmK en t tx wanted/\YOR en t tx/\Yb8 combined en t/\YlL t bs bo buf combined/\Yh1z en t buf/\Yh20 t bs).
{ destruct Post as(Wfinal&SepFinal&ObsFinal&OuterFinal&KeepFinal&FactsFinal&MovedFinal&ApartFinal);exact(conj Wfinal(conj SepFinal(conj ObsFinal(conj OuterFinal(conj(fun b len a E C=>KeepFinal b len a(or_intror E)C) (conj(Yh1y t bs bo buf combined extra FactsFinal(fun _ _ E=>or_intror E))(conj MovedFinal(conj ApartFinal(fun b len a E C=>KeepFinal b len a(or_introl E)C))))))))). }
assert(Select:Yh0y en hp bs buf dir packet X r ix item).
{ destruct CacheSeg as[L|(_&_&_&_&Choose)];[|exact(Choose ix Name Live)].
exists origin,registry,R,ks,ns,ord,half,parts,records,zones.
refine(conj Group(conj Priv(conj Dir(conj Db(conj AT(conj CProt(conj Apart(conj _ PrivateBounds)))))))).
intros b len p w C Seg;pose proof(PrivateBounds b len C);specialize(L p w Seg);unfold YU;lia. }
clear Group Priv Dir Db AT CProt Apart PrivateBounds Bound Buffer origin registry R ks ns ord half parts records zones.
destruct Select as(origin&registry&R&ks&ns&ord&half&parts&records&zones&Group&Priv&Dir&Db&AT&CProt&Apart&CacheFrame&PrivateBounds).
refine(Yh22 input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r bo wanted D Sys At U Pair Low BsBuf BufTx Al KB A S Ts Sep Away Owned Key Suffix Alloc Group Priv Dir Db AT Ret RowLow Room ltac:(lia)H Pal Lim Front SepBuf CacheSites _ _ ltac:(lia)ltac:(lia)ltac:(lia)Al ltac:(lia)Name Size Live _ IxLow Apart RowsApart WsLow WC _ CacheBounds CacheRead CacheBuf _ Work combined(fun _ _ C=>or_introl C)CB CA CI CR _ Separation Ready(conj Live CProt)(Covers hp ix H Name Live)Run Cut).
- intros b len C;destruct(PrivateBounds b len C)as(L&K&E&Before0&_);auto.
- intros b len C;exact(proj2(proj2(proj2(proj2(PrivateBounds b len C))))).
- intros b len p width[C|(-> & ->)]SegI;pose proof(Covers hp ix H Name Live p width SegI)as Own.
+exact(Y4c X origin en hp dir registry R ks ns ord half parts records zones packet p width Group AT Dir Own(CProt p width SegI)b len C).
+exact(PI buf 64 p width(or_intror(conj eq_refl eq_refl))SegI).
- intros b len p width[[C|(-> & ->)]|I]Which.
+exact(CacheFrame b len p width C Which).
+destruct CacheSeg as[L|(_&Ap&_)];[specialize(L p width Which);unfold YU;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+exact(Peer b len p width I Which).
- intros before cache h Path Ptr0 Limit0 Time Ready0 Cache.
exact(Yfwb input ctxt s0 k sys before cache h lower ws item D Sys(Yn _ _ _ _ _ _ At Path)U Pair InitialCache Ptr0 Limit0 Ready0 Time Cache).
- intros b len p width[[C|(-> & ->)]|I]Which.
+pose proof(CB b len C)as(_&_&_&BL0);destruct CacheSeg as[L|(_&_&Peers&More&_)];[specialize(L p width Which);unfold YU;lia|destruct C as[C|C];[exact(Peers b len p width C Which)|exact(More b len BL0(ScopeX b len C)p width Which)]].
+destruct CacheSeg as[L|(_&Ap&_)];[specialize(L p width Which);unfold YU;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+exact(Peer b len p width I Which).
Qed.
End QboB.

Module QboC.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qjg QbNV Qbd QbR Qar QY QboB Qb9 QgE Qn6 Qara QaxV Qaq Qas Qaz QbnS Qbnd QaQ.
Open Scope N_scope.

 
Theorem Yh2A {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf msg fence first ws item kb sources r ix:
YbF en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ykl pl bs msg item ->
Yoj en hp bo bo bs r ->
FLOOKUP(globals en)(Yag false)=Some(ValWord(Yx ix)) ->
w2n bs<=w2n(Yx ix) ->
(forall p k,YZ item p k ->w2n msg+176<=w2n p ->
forall b len,YZ ix b len ->YU b len p k) ->
w2n bs<=w2n buf ->w2n buf+64<=w2n tx ->
w2n bs<=w2n(YE bs) ->w2n(YE bs)<=w2n arr+128 ->w2n arr+128<=w2n msg ->
Yav(Yvi en sources)item ->
Yav(YZ item)r/\Yav(fun b len=>b=buf/\len=64)item/\
Yav(Yh1C en bs tx msg)item/\
Yav(scan_extra en bs tx arr(Yvi en sources))item.
Proof.
intros(_&_&_&h&os&fs&warm& (_&_&_&Bt&Tf&Fm&_&_&_&_&Bl&Tr&Wa&Gr&_) &Cache)
Loc(_& (_&Field) &_&_&_&R&_)Name IxLo IxHi BufLo BufHi KeyLo KeyHi ArrHi Live.
assert(Band:forall b len,w2n bs<=w2n b ->w2n b+len<=w2n msg+176 ->
forall p k,YZ item p k ->YU b len p k).
{ intros b len L U p k Seg;specialize(Loc p k Seg);unfold YU;lia. }
assert(Rows:forall q,List.In q((os++fs)++warm) ->Yav(YZ q)item).
{ intros q I;apply YDt;intros b len p k S;apply(Cache q I b len p k(or_intror S)). }
split.
{ destruct(YDw _ _ _ 6%nat YaF Bl eq_refl)as(q&J& ((_&Slot) &_)).
change(Yj en bs 72=Word(Yx q))in Slot.
assert(I:List.In q((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact J).
assert(q=r)by(apply(Ya7 en h hp q r(proj1(proj1 Gr q I))R);congruence).
subst q;exact(YDt _ _(Rows r I)). }
split;[intros b len p k(-> & ->);apply Band;lia|split].
- intros b len p k[Peer|(h0&q&Ready&Slot&Seg)]Piece.
+destruct(Yh12 en bs tx msg os fs warm ix b len Bl Tr Wa Name Peer)
as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I& -> & -> &_)]]]];try solve[apply Band;[lia|lia|exact Piece]].
*destruct(Loc p k Piece)as[(_&L)|High];[right;lia|exact(IxHi p k Piece High _ _(or_introl(conj eq_refl eq_refl)))].
*apply(Rows q I _ _ p k);[left;auto|exact Piece].
+destruct(YDw _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &_)).
change(Yj en tx 32=Word(Yx src))in Tx.
assert(I:List.In src((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(Ya7 en h0 h q src Ready(proj1(proj1 Gr src I)));congruence);subst q.
exact(Rows src I _ _ _ _ Seg Piece).
- intros b len p k[Scope|[(-> & ->)|(h0&old&r72&fresh&Ptr&B&B72&T&Rd&Keep)]]Piece.
+exact(Live _ _ _ _ Scope Piece).
+apply Band;[lia|unfold Yc6;lia|exact Piece].
+assert(E:old++[r72]=os).
{ refine(Yhp en h0 h bs(block_rows++[YaF]) (old++[r72])os _ Bl _ _).
- apply List.Forall2_app;[exact B|constructor;[exact B72|constructor]].
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
assert(G:fresh=fs).
{ apply(Yhp en h0 h tx _ _ _ T Tr).
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
destruct Keep as[(-> & ->)|[(-> & ->)|(q&I&Seg)]];try solve[apply Band;[lia|lia|exact Piece]].
refine(Rows q _ b len p k Seg Piece).
rewrite<-E,<-G;repeat rewrite in_app_iff in*;tauto.
Qed.
End QboC.

Module QboD.
Import Qaq.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QaA Qjg QboC QbnR QbNV QbR Qar QbG QboB Qa8 Qjz Qara Qas Qaz Qvo Qad Qa5 QcL.
Open Scope N_scope.

 
Definition Yh2B {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YbU en bs ws item \/
((exists kb,YbF en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\
Ykl pl bs msg item/\Yav(Yvi en sources)item/\
(forall h ix,Yo en h ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yx ix)) ->
YaB en h ix ->forall p k,YZ item p k ->w2n msg+176<=w2n p ->
forall b len,YZ ix b len ->YU b len p k) /\
YdN en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(Yh10 en bs dir packet X item)).

Theorem Yh2C {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item r:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ydm en bs tx buf arr msg owns X ->
Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
88<=w2n bs ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
Yo en hp ->Yoj en hp bo bo bs r ->
Yh2B en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->
YbU en hp ws item/\Yh28 en hp bs tx arr buf msg dir packet X(Yvi en sources)r item.
Proof.
intros owns Work(Lo&Hi)End Bs Floor Buf Tx H Ret[Early|((kb&Prefix) &Loc&Live&Index&Reg)].
- destruct Early as(Name&Slot&W&Space&L&Width&Wide&Contents).
split.
+pose proof(proj1(proj2(proj2(proj2 Ret))))as Limit.
refine(conj Name(conj Slot(conj W(conj Space(conj L(conj Width(conj Wide _))))))).
destruct Contents as(Min&Ak&An&Ao&E&Rest);refine(conj Min(conj Ak(conj An(conj Ao(conj _ Rest)))));lia.
+left;intros b len I;pose proof(Yha en bs _ _ _ _ Contents L Wide b len I);lia.
- pose proof(proj1 Prefix)as(h&Ph&_&_&_&Cache).
assert(h=hp)by(unfold Yo in H,Ph;rewrite H in Ph;now injection Ph);subst h.
pose proof Reg as((h&_&_&_&_&_&_&_&Tf&Fm&_) &top&ps&rs&zs&os&fs&ix&Ptr&_&_&_&_&_&_&Name&_&Low&Ready&_).
destruct(Yh2A en hp bs pl rows n bo arr tx log buf msg fence first ws item kb sources r ix Prefix Loc Ret Name ltac:(lia)(Index top ix Ptr Name Ready)ltac:(lia)Tx ltac:(lia)ltac:(lia)ltac:(lia)Live)
as(Read&Scratch&Peers&More).
split;[exact Cache|right].
exact(conj Read(conj Scratch(conj Peers(conj(fun b len(_:w2n bs<=w2n b)C p w=>More b len p w C)
(Yh11 en hp bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X r item Reg Work ltac:(lia)Floor Bs H Ret))))).
Qed.
End QboD.

Module QboE.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdf QaA Qbd QbR Qar Qd7 Qem QT QdV QbG QZ Qbb Qbs Qb9 QLv Qjz QGO Qbj QaI Qaq Qas Qaxk QfP Qad Qa5 QaW Qcj.
Open Scope N_scope.

Import panLang.
Definition Yh2D {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix b len:Prop:=
(b=bs/\len=80) \/ (b=tx/\len=72) \/ (b=msg/\len=176) \/
(b=pl/\len=64) \/ (b=bo/\len=72) \/
Yeo s hp dir parts records zones b len \/YZ ix b len \/
exists os fs ws q,List.Forall2(YaR s bs)(block_rows++[YaF])os/\
List.Forall2(YaR s tx)tx_rows fs/\List.Forall2(YaR s msg)message_access_rows ws/\
YcY s hp owns((os++fs)++ws) /\List.In q((os++fs)++ws) /\YZ q b len.

Lemma Yh2E {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix:
Yo s hp ->
Yjr s bs tx msg owns(Yh2D s hp bs tx msg pl bo owns dir parts records zones ix).
Proof.
intros Hp h os fs ws H B T W G a[C|[C|[C|(q&b&n&I&S&C)]]].
- exists bs,80;split;[left;auto|exact C].
- exists tx,72;split;[right;left;auto|exact C].
- exists msg,176;split;[right;right;left;auto|exact C].
- assert(h=hp)by(unfold Yo in H,Hp;rewrite Hp in H;now injection H);subst h.
exists b,n;split;[do 7 right;exists os,fs,ws,q;auto 8|exact C].
Qed.

Lemma Yh2F {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix:
w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->
forall a,YgS pl bo a ->
exists b n,Yh2D s hp bs tx msg pl bo owns dir parts records zones ix b n/\YB b n a.
Proof.
intros P B a[<-|[<-|[<-|[<-|[]]]]].
all:first[exists pl,64;split;[do 3 right;left;auto|unfold YB;rewrite Yq by lia;lia]
|exists bo,72;split;[do 4 right;left;auto|unfold YB;rewrite Yq by lia;lia]].
Qed.

Lemma Yh2G {F}(s:state 64 F)hp bs tx msg pl bo(arr:word 64)buf(owns:word 64->N->Prop)dir parts records zones ix floor:
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n msg ->w2n msg+176<=w2n hp ->
owns(n2w 88)(w2n bs+80-88) ->owns buf 64 ->
YcM s hp dir parts records zones ->Yv1 dir records zones floor ->w2n bs<=floor ->
Ycw parts records zones buf 64 ->
YaB s hp ix ->w2n arr+128<=w2n(Yx ix) ->Yav(fun b n=>b=buf/\n=64)ix ->
forall b len,Yh2D s hp bs tx msg pl bo owns dir parts records zones ix b len ->
88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n pl<=w2n b/\YU b len buf 64.
Proof.
intros L P B O A K T M Prefix Buffer Dir Floor BF(Cov&Rows&Lists)R Low Ap b len C.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(os&fs&ws&q&_&_&_&G&J&S)]]]]]]].
1-5:unfold YU;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(Ync s hp dir parts records zones Dir b len D).
pose proof(YuU s hp dir parts records zones floor Cat Floor b len D).
pose proof(YBW s hp dir parts records zones buf 64 Cat Cov Rows Lists b len D);unfold YU in*;lia.
- pose proof(YQV s hp ix R b len I).
destruct R as(Base&_&Wide&Live).
pose proof(Yha _ _ _ _ _ _ Live Base Wide b len I).
pose proof(Ap buf 64 b len(conj eq_refl eq_refl)I);unfold YU in*;lia.
- destruct(proj1 G q J)as((Base&_&Wide&Live) &Away).
pose proof(YcA s hp _ _ _ _ Live Base Wide b len S).
pose proof(Away _ _ _ _ Prefix S)as Before.
pose proof(Away _ _ _ _ Buffer S).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Before;lia.
Qed.

 
Definition Yh2H {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)
(P:(word 64->N->Prop)->Prop):=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->P(Yh2D s hp bs tx msg pl bo owns dir parts records zones ix)).

Lemma Yh2I {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)P:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s hp ->
Yh2H s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P ->
exists X,P X/\
(forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n pl<=w2n b/\YU b len buf 64) /\
Yjr s bs tx msg owns X/\
YwN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->forall b n,YZ ix b n ->X b n) /\
(forall a,YgS pl bo a ->exists b n,X b n/\YB b n a).
Proof.
intros owns L A B O K T F0 Hp
(Runtime&h&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&PropX) &Last).
assert(h=hp)by(unfold Yo in H,Hp;rewrite Hp in H;now injection H);subst h.
pose proof Runtime as(th&os&fs&ws&Ptr&_&_&_&TL&MF&Fst&Limit&_).
assert(th=hp)by(unfold Yo in Ptr,Hp;rewrite Hp in Ptr;now injection Ptr);subst th.
pose(X:=Yh2D s hp bs tx msg pl bo owns dir parts records zones ix).
exists X;split;[exact(PropX ix Name Ready)|split].
- assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybq;right;right;right;right;right;auto. }
assert(Buffer:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
exact(Yh2G s hp bs tx msg pl bo arr buf owns dir parts records zones ix floor L A B O K T ltac:(lia)ltac:(lia)
Prefix Buffer Dir Floor F0(proj1(proj2(proj2(proj2 Regions))))Ready Start Scratch).
- split;[exact(Yh2E s hp bs tx msg pl bo owns dir parts records zones ix Hp)|split].
+split;[exact Runtime|exists hp,parts,records,zones,old,fresh,ix].
do 17(split;[assumption|]);split;[split;[exact Heat|intros b len C;do 5 right;left;exact C]|exact Last].
+split.
*intros q N R b len Seg.
rewrite Name in N;injection N as E.
assert(ix=q)by(exact(Ya7 s hp hp ix q(YaQ s hp ix Ready)(YaQ s hp q R)E)).
subst q;do 6 right;left;exact Seg.
*exact(Yh2F s hp bs tx msg pl bo owns dir parts records zones ix ltac:(pose proof(w2n_lt bs);lia)ltac:(pose proof(w2n_lt arr);lia)).
Qed.
End QboE.

Module QboF.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Qjg QboE QbNV QbR Qar Qd7 Qem QdV QbG Qb9 Qjz Qn6 Qaq Qas Qaxk Qad Qcj QcL.
Open Scope N_scope.

Import panLang.

 
Definition Yh2J {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)ws item:=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(exists kb,YbF s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\
Ykl pl bs msg item/\
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>forall p k,YZ item p k ->w2n msg+176<=w2n p ->
Ycw ps rs zs p k/\
forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s h ix ->forall b len,YZ ix b len ->YU b len p k).

Theorem Yh2K {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
Yh2J s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->
exists h,Yo s h/\YbU s h ws item/\
Yh2H s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yav Y item).
Proof.
intros PL BS BO A T Lo
((kb& (h&Ptr&_&_&_&Ready) &_&_&top&os&fs&ws0&
(_&_&_&Bt&Tf&Fm&_&_&_&_&B&Tr&W&Group&_) &Peers) &
Loc&Runtime&hp&parts&records&zones&old&fresh&index&
H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions&
(Heat&Far) &Last).
exists h;split;[exact Ptr|split;[exact Ready|]].
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R b len p k C Seg.
pose proof(Loc p k Seg)as Place.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr&J&S)]]]]]]].
1-5:unfold YU;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
destruct Place as[Low|High].
+pose proof(YuU s hp dir parts records zones floor Cat Floor b len D);right;lia.
+destruct(proj1(Far p k Seg High))as(Cov&Rec&Lists).
pose proof(YBW s hp dir parts records zones p k Cat Cov Rec Lists b len D);unfold YU in*;lia.
- destruct Place as[Low|High];[|exact(proj2(Far p k Seg High)ix N R b len I)].
rewrite Name in N;injection N as E.
assert(index=ix)by(exact(Ya7 s hp hp index ix(YaQ s hp index Live)(YaQ s hp ix R)E)).
subst ix;pose proof(YQV s hp index R b len I);right;lia.
- assert(oo=os)by(apply(Yhp s hp top bs _ _ _ B0 B);
intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(Yhp s hp top tx _ _ _ T0 Tr);
intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws0)by(apply(Yhp s hp top msg _ _ _ W0 W);
intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(Peers q J p k b len(or_intror Seg)S);unfold YU in*;lia.
Qed.

Import QeH Qa5 Qbj.
Theorem Yh2L {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
88<=w2n pl ->w2n pl+64<=w2n ws ->YbU s bs ws item ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) ->
exists h,Yo s h/\YbU s h ws item/\
Yh2H s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yav Y item).
Proof.
intros PL BS BO A T Lo L Early(Name&Slot&W&Space&Low&Width&Wide&Contents)
(Runtime&hp&parts&records&zones&old&fresh&index&
H&Dir&Bl&Tx&G&Strong&Sep&Named&Size&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions&
Heat&Last).
pose proof Runtime as(top&_&_&_&Ptr&_&_&Bt&Tf&Fm&M&End&_).
assert(top=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
exists hp;split;[exact H|split].
{ refine(conj Name(conj Slot(conj W(conj Space(conj Low(conj Width(conj Wide _))))))).
destruct Contents as(Min&Ak&An&Ao&E&Rest);refine(conj Min(conj Ak(conj An(conj Ao(conj _ Rest)))));lia. }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R b len p k C Seg.
pose proof(Yha s bs _ _ _ _ Contents Low Wide p k Seg).
pose proof(YQV s bs item(conj Low(conj Width(conj Wide Contents)))p k Seg).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr&J&S)]]]]]]].
1-5:unfold YU;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(YuU s hp dir parts records zones floor Cat Floor b len D);right;lia.
- rewrite Named in N;injection N as E.
assert(index=ix)by(exact(Ya7 s hp hp index ix(YaQ s hp index Live)(YaQ s hp ix R)E)).
subst ix;pose proof(YQV s hp index R b len I);right;lia.
- pose proof(proj2(proj1 Gr q J)(n2w 88)(w2n bs+80-88)b len
ltac:(left;left;left;do 5 right;auto)S)as Away.
destruct(proj1(proj1 Gr q J))as(Base&_&WideQ&LiveQ).
pose proof(YcA s hp _ _ _ _ LiveQ Base WideQ b len S).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End QboF.

Module QboG.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QaA Qjg QboC QbnR QbNV QbR Qar QbG QboB Qa8 Qjz Qara Qas Qaz Qvo Qad Qa5 QcL.
Open Scope N_scope.


Import QboD QboF Qaq.

 
Definition Yh2M {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(w2n pl+64<=w2n ws/\YbU en bs ws item) \/
((exists kb,YbF en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\
Ykl pl bs msg item/\Yav(Yvi en sources)item/\
(forall h ix,Yo en h ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yx ix)) ->
YaB en h ix ->forall p k,YZ item p k ->w2n msg+176<=w2n p ->
forall b len,YZ ix b len ->YU b len p k) /\
YdN en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(Yh10 en bs dir packet X item)).


Theorem Yh2N {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:
Yh2M en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->
Yh2B en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item/\
((w2n pl+64<=w2n ws/\YbU en bs ws item) \/
Yh2J en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item).
Proof.
intros[Early|(Prefix&Loc&Live&Index&Reg)].
- split;[left;exact(proj2 Early)|now left].
- split;[right;exact(conj Prefix(conj Loc(conj Live(conj Index Reg))))|right].
destruct Reg as(Runtime&hp&parts&records&zones&old&fresh&ix&
H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&
(Heat&_&Far) &Last).
split;[exact Prefix|split;[exact Loc|split;[exact Runtime|]]].
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros p k J L;split;[|intros q N R;exact(Index hp q H N R p k J L)].
destruct(Far p k J)as[Low|(_&Clear)];[|exact Clear].
destruct Runtime as(_&_&_&_&_&_&_&Bt&Tf&Fm&_);lia.
Qed.
End QboG.

Module QboH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qw7 QboG QbnR QbNV QbR Qar QA0 QbG QboB Qa8 Qjz Qara QaR Qaq Qas Qaz Qy6 Qaxk QtW Qad QcL.
Open Scope N_scope.
Import alignment.

Import Parameters.

Definition Yh2O {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(w2n pl+64<=w2n ws/\YbU en bs ws item) \/
((exists h,Yo en h/\YbU en h ws item) /\Ykl pl bs msg item/\
Y7 en bs tx msg fence first(YdG msg item) /\
(forall p k,YdG msg item p k ->
(forall b len,Yvi en sources b len ->YU b len p k) /\
forall h ix,Yo en h ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yx ix)) ->
YaB en h ix ->forall b len,YZ ix b len ->YU b len p k) /\
YdN en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(Yh10 en bs dir packet X item)).

Theorem Yh2P {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r:
sourceBase<=w2n ws ->w2n ws+40<=w2n bs ->Yaj bs tx ->w2n bs<=w2n arr+128 ->
Yj8 s bs tx buf arr ->YlL s bs bo buf(YdB sources) ->
Yo s hp ->Yoj s hp bo bo bs r ->
Yh2O s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->
Yh2M s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Proof.
intros Low End Key Bound Prot Peers Ptr Ret[Cold|((top&P&Ready) &Loc&High&Gap&Reg)];[now left|right].
split;[exists(YE bs);exact(YgyI s bs pl rows n bo arr tx log buf msg fence first packet stop ws item top Low End Key P Ready Loc(proj1 Reg)High)|].
split;[exact Loc|split;[|split;[|exact Reg]]].
- destruct Reg as(_&h&ps&rs&zs&os&fs&ix&H&D&Bl&Tr&G&Strong&Sep&Name&Width&Lo&R&Apart&Scratch&Safe&Floor&Bd&Regions& (_& (_&st&Named&Size&Live&_) &_) &Last).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst h.
intros b len p k C J;destruct(Loc p k J)as[(_&E)|A];[right|exact(proj1(Gap p k(conj J A))b len C)].
destruct C as[Src|(h1&q&H1&Nq&Rq&S)].
+pose proof(proj1(Peers hp r st Ptr Ret Named Size Live)b len Src);lia.
+assert(h1=hp)by(unfold Yo in Ptr,H1;rewrite Ptr in H1;now injection H1);subst h1.
destruct(Prot hp os fs q Ptr Bl Tr(fun v I=>proj1(proj1 G v I))Nq Rq)as(L&_).
pose proof(YQV s hp q Rq b len S);lia.
- intros h ix H N R p k J A;exact(proj2(Gap p k(conj J A))h ix H N R).
Qed.
End QboH.

Module QboI.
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
Import QbMQ QT Qci Qax QbE7 Qzu QbU Qh3 QQO QjD Q2b Qao QJ QN Qa2.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Abbreviation getter:=(Yh guestFn_get_pre_tx_storage).

Definition Yh2Q:=Eval vm_compute in grow_preparation 20(source_callees getter).
Definition getter_member:=Ydr Yh2Q.
Definition Yh2R:=Eval vm_compute in grow_preparation 20
(List.filter(fun f=>negb(bool_decide(f=strlit "get_pre_tx_storage")))(callees(Yh guestFn_idx_start_storage))).
Definition Yh2S:=Ydr Yh2R.
Example scan_scope_checks:
forallb(YaG world_mark getter_member)(functions guestAst)=true/\
forallb(YaG(fun _=>false)getter_member)(functions guestAst)=true/\
excludes_site(fun _=>false)getter_member getter=true/\
forallb(YaG world_mark Yh2S)(functions guestAst)=true/\
forallb(fun f=>bool_decide(f=strlit "get_pre_tx_storage")||Yh2S f)(callees(Yh guestFn_idx_start_storage))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yh2T {F}(h y:state 64 F):
code h=Yi ->reached(Yh guestFn_idx_start_storage)h Yco y ->
exists site x args ls rt,lreach(Yh guestFn_idx_start_storage)h site x/\
YN site(strlit "get_pre_tx_storage")args/\
QJ.entry_call x(strlit "get_pre_tx_storage")args getter ls rt/\
lreach getter(set_locals ls(dec_clock x))Yco y.
Proof.
intros C At.
destruct scan_scope_checks as(M&G&B&Outside&All).
destruct(YfWv _ _ _ _ At)as[L|(site&x&f&args&b&ls&rt&L&Here&En&Rest)].
{ exfalso;refine(YmZ _ _ _ _(strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")]_ L(conj eq_refl eq_refl));vm_compute;reflexivity. }
pose proof(Yc2 _ _ _ _ C L)as Cx.
pose proof(YJU _ _ _ _(Qci.lreach_sub _ _ _ _ L)Here)as In.
pose proof(proj1(forallb_forall _ _)All f In)as Cases.
apply orb_true_iff in Cases as[Get|Other].
- apply bool_decide_spec in Get;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ Cx En Fn)as ->.
exists site,x,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(YMG _ _ _(set_locals ls(dec_clock x))_ _ M G B Cx Rest eq_refl).
- pose proof(Yeq _ _ Outside _ _ _ _ _ _ Cx En Other)as Check.
pose proof(YaT _ _ Outside _(set_locals ls(dec_clock x))_ _ Cx Check Rest)as Bad.
discriminate Bad.
Qed.
End QboI.

Module QboJ.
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
Import QboI QdZ QT QU Qci Qzu Qh3 QLb QjV Q2b Qao QJ Qac Qbo Qjh QN Qa2.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Abbreviation getter:=(Yh guestFn_get_pre_tx_storage).

Import extra.

Theorem Yh2U {F}(s y:state 64 F)addr:
code s=Yi ->Ya s(strlit "addr")addr ->
lreach getter s Yco y ->
exists en fin rv,Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl y=Yl fin.
Proof.
intros C Key L.
assert(Here:YN Yco(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")])by exact(conj eq_refl eq_refl).
cbn[Yh guestFn_get_pre_tx_storage body]in L.
apply YgU in L;destruct L as[[E0 _]|(b&ls&rt&v&mid&En&Get&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.
pose proof(Ye1V(set_locals ls(dec_clock s))mid v C Get)as Frame.
set(after:=set_var(strlit "v")v(set_locals(locals s)mid))in L.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
apply YeD in L;destruct L as[[E0 _]|[L|(u&Test&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply YmZ;[|exact L|exact Here];vm_compute;reflexivity. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval after _)as[[[w]| |]|]eqn:W;try discriminate Test.
destruct(negb _)eqn:Zero in Test.
{ rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(eval after _)as[x|]in Test;try discriminate Test;destruct(_<=? 32)in Test;discriminate Test. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;injection Test as<-.
apply YeD in L;destruct L as[[E0 _]|[L|(before&Mark&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply YmZ;[|exact L|exact Here];vm_compute;reflexivity. }
apply YgU in L;destruct L as[[_ ->]|(br&lr&rr&vr&zr&_&_&_&_&Last)].
2:{ exfalso;eapply YmZ;[|exact Last|exact Here];vm_compute;reflexivity. }
destruct(Yc1 after before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>exists en,fin,rv end.
exact(conj Frame(conj eq_refl(conj Body Exit))).
Qed.

Example scan_getter_sites:
forallb(fun p=>negb(Y1a(strlit "get_pre_tx_storage")p)||bool_decide(p=Yrq true))(subs index_body)=true.
Proof. vm_compute;first[reflexivity|match goal with|-context[?d(?a= ?b)]=>destruct(d(a=b));[reflexivity|congruence]end]. Qed.

Theorem Yh2V {F}(s y:state 64 F)addr:
code s=Yi ->Ya s(strlit "addr")addr ->
reached index_body s Yco y ->
exists x en fin rv,lreach index_body s(Yrq true)x/\
Yl en=Yl x/\Ya en(strlit "addr")addr/\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl y=Yl fin.
Proof.
intros C Key At.
destruct(Yh2T s y C At)as(site&x&args&ls&rt&L&Call&En&Inside).
pose proof(Yc2 _ _ _ _ C L)as Cx.
pose proof(proj1(forallb_forall _ _)scan_getter_sites site(Qci.lreach_sub _ _ _ _ L))as Site.
apply orb_true_iff in Site as[Bad|Site].
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate Bad. }
apply bool_decide_spec in Site;subst site.
destruct Call as[_<-].
assert(A:Ya x(strlit "addr")addr).
{ unfold Ya;rewrite(YiH(strlit "addr")index_body s(Yrq true)x ltac:(vm_compute;reflexivity)L);exact Key. }
destruct En as(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cx,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
exists x;lazymatch type of Inside with lreach _ ?st _ _=>destruct(Yh2U st y addr Cx eq_refl Inside)as(en&fin&rv&Rest)end.
exists en,fin,rv;exact(conj L Rest).
Qed.
End QboJ.

Module QboK.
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
Import QaA QcM QboJ Qar QT Qah QU QbG Qbnl QQ QLb Qab Q2b QJ Qac QYf QeH Qaq Qa2 Qm1 QbNK QcL.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.

 
Theorem Yh2W {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped s ->Ya s(strlit "addr")addr ->sourceBase<=w2n ws ->
(forall x,lreach index_body s(Yrq true)x ->
Tables x/\Yni x tx addr/\YbU x bs ws item) ->
reached index_body s Yco y ->
YbU y bs ws item/\Tables y.
Proof.
intros owns Tables M Key Low Pre At.
destruct(Yh2V s y addr(proj1 M)Key At)as(x&en&fin&rv&L&Entry&Addr&Run&Exit).
destruct(Pre x L)as(Tx&Ix&Cache).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ L))as Mx.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mx).
pose proof(Yrx x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Tx)as Te.
destruct(Yh1P x en tx addr Entry Ix)as(aw&Cell&Index).
destruct(Yfzg en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv
Me Te Addr Cell Index Run)as(Done&Keep).
split;[|exact(Yrx fin y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)].
change(YbU(Yl y)bs ws item);rewrite Exit;change(YbU fin bs ws item).
assert(C:YbU en bs ws item)by(change(YbU(Yl en)bs ws item);rewrite Entry;exact Cache).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yis en fin bs bs ws item C(N.le_refl _)_ D B _).
- exact(Yap _ _(proj1 decoder_keeps_ws)(Yh guestFn_record_pre_state_read,en)(proj1 Me)eq_refl _ _ Run).
- intros b len a Seg W.
destruct(YkU en bs ws item Low C b len Seg)as(H&_&End).
apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;do 5 right;auto.
+unfold YB in*;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QboK.

Module QboL.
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
Import Q65 QeG QT QU Qzu Qh3 Quz QQ QLb QjV Qao Qac Qjh QN Qa2.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).

Theorem Yh2X {F}(s x:state 64 F)buf(P:state 64 F->Prop):
mapped s ->FLOOKUP(globals s)YbA=Some(ValWord buf) ->
(forall a b,Yl b=Yl a ->P a ->P b) ->
(forall p a b,YBB p ->mapped a ->Ya a(strlit "kb")buf ->
evaluate(p,a)=(None,b) ->P a ->locals b=locals a/\P b) ->
P s ->lreach index_body s(Yrq true)x ->P x.
Proof.
intros M KB Frame Step Init L.
assert(Here:YN(Yrq true)(strlit "get_pre_tx_storage")[Var Local(strlit "addr");Var Local(strlit "key")])by exact(conj eq_refl eq_refl).
cbn[Yh guestFn_idx_start_storage body]in L.
apply YlP in L;destruct L as[[E _]|(v&Read&_&L)];[discriminate E|].
change(FLOOKUP(globals s)YbA=Some v)in Read;rewrite KB in Read;injection Read as<-.
set(cur:=set_var(strlit "kb")(ValWord buf)s)in L.
assert(K:Ya cur(strlit "kb")buf)by(unfold cur,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:P cur)by exact(Frame s cur eq_refl Init).
assert(Mc:mapped cur)by exact M.
do 3(apply YeD in L;destruct L as[[E _]|[L|(next&Run&L)]];
[discriminate E|exfalso;eapply YmZ;[|exact L|exact Here];vm_compute;reflexivity|];
lazymatch type of Run with evaluate(?p,_)=_=>destruct(Step p cur next ltac:(unfold YBB;auto 6)Mc K Run R)as(Loc&R')end;
assert(K':Ya next(strlit "kb")buf)by(unfold Ya;rewrite Loc;exact K);
pose proof(YQ _ _ _ _ Run Mc)as M';
clear Mc K R Loc Run;clear cur;rename next into cur,R' into R,K' into K,M' into Mc).
apply YgU in L;destruct L as[[E _]|(b&ls&rt&val&mid&En&Get&_&_&L)].
{ rewrite E in Here;destruct Here as[Bad _];discriminate Bad. }
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mc)En D)as ->.
pose proof(Yyj(set_locals ls(dec_clock cur))mid val(proj1 Mc)Get)as Eq.
apply YeD in L;destruct L as[[E _]|[L|(before&Test&L)]].
{ discriminate E. }
{ exfalso;eapply YmZ;[|exact L|exact Here];vm_compute;reflexivity. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval _ _)as[[[w]| |]|]eqn:W;try discriminate Test.
destruct(negb _)eqn:Zero in Test.
{ rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(eval _ _)as[z|]in Test;try discriminate Test;destruct(_<=? 32)in Test;discriminate Test. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;injection Test as<-.
apply YgU in L;destruct L as[[_ ->]|(br&lr&rr&vr&zr&_&_&_&_&Last)].
- apply(Frame cur);[exact Eq|exact R].
- exfalso;eapply YmZ;[|exact Last|exact Here];vm_compute;reflexivity.
Qed.
End QboL.

Module QboM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qbd Qb3h QRS QbR Qar QkI Qem QYV QcF QY QT QU QbG QZ Qcl QQ Q9I QwK Qbs Qb9 Qb3i Qjz Qn6 QaI Qaq Qas QfZ QaQ Qad Qa5 Qbt QaW Qcj Qb3g.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Local Abbreviation setter:= (Yh guestFn_htab_set).
 
Theorem Yh2Y {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop)(pieces:word 64->N->Prop)(avoid:table_instance->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
YdN s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>(forall p k,pieces p k ->Ycw parts records zones p k) /\
forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->avoid ix) ->
List.In br(block_rows++[YaF]) ->Yj s bs(record_offset br)=Word dst ->
YeoZ s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YdN t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>(forall p k,pieces p k ->Ycw parts records zones p k) /\
forall ix,FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx ix)) ->YaB t hp ix ->avoid ix) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YerB s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BaseCover M
(Yei s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init)Bin D Operand Dst Key Value Run)as(Tz&Protected).
pose proof(proj1 Tz)as FinalRuntime.
pose proof(Yer9 s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds)
(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhp s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhp s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YZ index b len).
assert(WithIndex:YcY s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybl s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers/\Ybe s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(Yeoa s hp tx br extended key owns peers item fresh Operand Dsize(fun b len H=>or_introl H)Tx FreshPeer)as(Fit&Query).
destruct(Yer2 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(YAR s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yv2 parts hp top)in*.
set(new:=YdA item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YAR t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YTY t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Which as[OldR|(i&Off&Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-Slot;symmetry;apply(proj2 Tframe);unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YBU s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(YYD s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,Ycw parts records zones b len ->Ycw more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:Ycw parts records zones packet(w2n stop-w2n packet) ->
Ycw more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &SlabE);split;[split;[now apply MovePacket|]|].
2:{ destruct SlabE as(Shield&Clear);split.
- intros c k S;destruct(Shield c k S)as((p&size&Cover&L&R) &Sep).
split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep].
- intros q N R;rewrite(YBU s t ret M Run(Yag false)ltac:(cbn;tauto)),IndexName in N.
injection N as E.
assert(index=q)by(exact(Ya7 t top top index q(YaQ t top index Ix)(YaQ t top q R)E)).
subst q;exact(Clear index IndexName IndexReady). }
apply(Yer3 s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YB in*;lia].
Qed.
End QboM.

Module QboN.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdf Qbd QbR Qje Qem Qty QcF QY QdV QZ QQ Qb9 Qjz Qn6 QlS QRc Qbj QaR Qaq Qas Qad Qa5 Qbt QaW Qcj.
Open Scope N_scope.

 
Theorem Yh2Z {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(pieces:word 64->N->Prop)(avoid:table_instance->Prop):
mapped s ->YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>(forall p k,pieces p k ->Ycw parts records zones p k) /\
forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->avoid ix) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->owns buf 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>(forall p k,pieces p k ->Ycw parts records zones p k) /\
forall ix,FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx ix)) ->YaB t hp ix ->avoid ix).
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &Shield&Clear) &IX)Before After Own G Dom Byte Write.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yo t hp)by(unfold Yo;rewrite G;exact H).

assert(WordFrame:forall b n a,YU b n buf 64 ->YB b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(Yzg s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)buf 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(Yhp s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yhp s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YB b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:Ycw parts records zones buf 64)by exact Buf.
assert(Dt:YcM t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(Ypj s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YBW s hp dir parts records zones buf 64 C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia. }
assert(HeatT:YAC t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(Yeb3 s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yly s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YkD;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YB;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- split;[exact(conj Packet HeatT)|split;[exact Shield|]].
intros q N R;rewrite G,Name in N;injection N as E.
assert(index=q)by(exact(Ya7 t hp hp index q(YaQ t hp index Ix)(YaQ t hp q R)E)).
subst q;exact(Clear index Name Ready).
Qed.
End QboN.

Module QboO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Ql7 QcM QboF Qbd QboM QRS QbR Qar Qem QY QT Qah Q1X QU QbG QCS QQ Qjz QiD Qaq Qas Qnw Qm1 QaQ Qad.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Local Abbreviation setter:= (Yh guestFn_htab_set).

Import QboN Qbs QZ.
Theorem Yh2a {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:
mapped s ->
Yh2J s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n ws+40<=w2n bs ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
Yh2J t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item.
Proof.
intros M((kb&Prefix) &Loc&Runtime&hp&parts&records&zones&old&fresh&index&
H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions&
(Heat&Far) &Last)Early Late Ws Gl Dom Byte Words.
set(base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(cache:=Ymo ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(both:=fun b len=>base b len \/cache b len).
set(pieces:=fun p k=>YZ item p k/\w2n msg+176<=w2n p).
set(avoid:=fun ix=>forall p k,pieces p k ->forall b len,YZ ix b len ->YU b len p k).
pose proof(YEF s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Cache.
assert(Both:YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun h ps rs zs=>(forall p k,pieces p k ->Ycw ps rs zs p k) /\
forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s h ix ->avoid ix)).
{ split;[exact(Yqu s bs tx msg fence first base cache Runtime Cache)|].
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
- intros p k(J&L);exact(proj1(Far p k J L)).
- intros ix N R p k(J&L);exact(proj2(Far p k J L)ix N R). }
assert(Buf:both buf 64).
{ left;left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Yh2Z s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid
M Both Early Late Buf Gl Dom Byte Words)as(Rt&Rest).
split.
- exists kb;destruct Prefix as((h&Ptr&A&Lim&Low&C) &Clear&Gap&_).
refine(YO2 t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ Clear Gap
(Yd0 t bs tx msg fence first both cache(fun _ _ Z=>or_intror Z)Rt)).
exists h;refine(conj _(conj A(conj Lim(conj Low _)))).
+unfold Yo;now rewrite Gl.
+refine(Yis s t h h ws item C(N.le_refl _)ltac:(now rewrite Gl)Dom Byte _).
pose proof Runtime as(_&_&_&_&_&_&_&_&TF&FM&_).
intros b len a[(-> & ->)|Seg] [StartA EndA];apply Words;[left;lia|].
specialize(Loc b len Seg);lia.
- split;[exact Loc|split;[exact(Yd0 t bs tx msg fence first both base(fun _ _ Z=>or_introl Z)Rt)|]].
destruct Rest as(h&ps&rs&zs&os&fs&ix&P&Cd0&B&T&Gr&St&Sp&N&W&Lo&R&Ap&Sc&Sa&Fl&Bd&Reg&
(Heat0&Shield&Clear) &End).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat0|]|exact End].
intros p k J L;split;[exact(Shield p k(conj J L))|intros q Nq Rq;exact(Clear q Nq Rq p k(conj J L))].
Qed.
End QboO.

Module QboP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Ql7 QcM QboF Qbd QboM QRS QbR Qar Qem QY QT Qah Q1X QU QbG QCS QQ Qjz QiD Qaq Qas Qnw Qm1 QaQ Qad.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yh2b {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item tab aw key ret:
mapped s ->
Yh2J s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->
Yj s bs 72=Word tab ->Yj s tx 32=Word aw ->YhY s aw key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Yh2J t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item.
Proof.
intros M((kb&Prefix) &Loc&Runtime&hp&parts&records&zones&old&fresh&index&
H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions&
(Heat&Far) &Last)D S I Tk K V Run.
set(base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(cache:=Ymo ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(both:=fun b len=>base b len \/cache b len).
set(pieces:=fun p k=>YZ item p k/\w2n msg+176<=w2n p).
set(avoid:=fun ix=>forall p k,pieces p k ->forall b len,YZ ix b len ->YU b len p k).
pose proof(YEF s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Cache.
assert(Both:YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun h ps rs zs=>(forall p k,pieces p k ->Ycw ps rs zs p k) /\
forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s h ix ->avoid ix)).
{ split;[exact(Yqu s bs tx msg fence first base cache Runtime Cache)|].
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
- intros p k(J&L);exact(proj1(Far p k J L)).
- intros ix N R p k(J&L);exact(proj2(Far p k J L)ix N R). }
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
assert(Q:YeoZ s tx YaF both key).
{ right;exists(Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(Yh2Y s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF tab key(n2w 1)ret both pieces avoid
(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt&Rest) &Keep).
split.
- exists kb;destruct Prefix as((h&Ptr&A&Lim&Low&C) &Clear&Gap&_).
refine(YO2 t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ Clear Gap
(Yd0 t bs tx msg fence first both cache(fun _ _ Z=>or_intror Z)Rt)).
destruct(YoS s t h ret M Ptr A Lim Run)as(_&top&Pt&_&Grow&Cap).
pose proof Rt as(h0&_&_&_&P&Al&_).
assert(h0=top)by(unfold Yo in P,Pt;rewrite Pt in P;now injection P);subst h0.
exists top;refine(conj Pt(conj Al(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yis s t h top ws item C Grow _ Dom Byte _).
+exact(Yap _ _(proj1 decoder_keeps_ws)(setter,s)(proj1 M)eq_refl _ _ Run).
+intros b len a Reg WordAt;exact(Keep b len a(or_intror(or_intror Reg))WordAt).
- split;[exact Loc|split;[exact(Yd0 t bs tx msg fence first both base(fun _ _ Z=>or_introl Z)Rt)|]].
destruct Rest as(h&ps&rs&zs&os&fs&ix&P&Cd0&B&T&Gr&St&Sp&N&W&Lo&R&Ap&Sc&Sa&Fl&Bd&Reg&
(Heat0&Shield&Clear) &End).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat0|]|exact End].
intros p k J L;split;[exact(Shield p k(conj J L))|intros q Nq Rq;exact(Clear q Nq Rq p k(conj J L))].
Qed.
End QboP.

Module QboQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QboE QbNV QbR Qar Qd7 Qem QdV QbG Qb9 Qjz QiD Qn6 Qbj Qaq Qas Qkj Qaxk Qad Qcj.
Open Scope N_scope.
Import alignment.

Definition Y76(msg:word 64)st item p k:=
YZ st p k \/ (YZ item p k/\w2n msg+176<=w2n p).
Definition Yh2c {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)st item:=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Y76 msg st item in
let both:=fun b len=>owns b len \/Y b len in
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx st)) /\Yau st=60/\
(forall h,Yo s h ->YaB s h st) /\
Ykl pl bs msg item/\Yav(YZ st)item/\
(forall p k,Y p k ->w2n arr+128<=w2n p/\YU tx 72 p k/\YU msg 176 p k/\YU buf 64 p k) /\
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun h ps rs zs=>(forall p k,Y p k ->Ycw ps rs zs p k) /\
forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s h ix ->Yav Y ix).

Theorem Yh2d {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->
Yh2c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
Yh2H s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(fun X=>YDR s h buf X/\Yav X item/\Yav(YZ st)item).
Proof.
intros L PL B O A K F0 H(Named&Size&Live&Loc&Gap&Order&Runtime&hp&parts&records&zones&old&fresh&index&
Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&
(Heat&Shield&Clear) &Last).
assert(hp=h)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(Y:=Y76 msg st item).
pose proof(Yd0 s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top&os&fs&ws&P&_&_&Bt&Tf&Fm&_&_&_&_&Block&Tx&Warm&Gr&_).
assert(top=h)by(unfold Yo in P,H;rewrite H in P;now injection P);subst top.
set(X:=Yh2D s h bs tx msg pl bo owns dir parts records zones ix).
assert(Disjoint:forall b len p k,X b len ->Y p k ->YU b len p k).
{ intros b len p k C J;destruct(Order p k J)as(Low&Tx0&Msg&Buf).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YU in*;lia.
- destruct(Shield p k J)as(Cov&Rec&Lists).
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(YBW s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold YU in*;lia.
- pose proof(Clear ix N R p k b len J I);unfold YU in*;lia.
- assert(oo=os)by(apply(Yhp s h h bs _ _ _ B0 Block);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(Yhp s h h tx _ _ _ T0 Tx);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(Yhp s h h msg _ _ _ W0 Warm);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold YU in*;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k[C|(-> & ->)]Seg;[exact(Disjoint b len p k C(or_introl Seg))|exact(proj2(proj2(proj2(Order p k(or_introl Seg))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP&EndP)|High].
+assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(Ya7 s h h index ix(YaQ s h index Ready)(YaQ s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YU;lia.
*pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(YuU s h dir parts records zones floor Cat Floor b len D);right;lia.
*pose proof(YQV s h index R b len I);right;lia.
*pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq&_&Wq&Rq).
pose proof(YcA s h _ _ _ _ Rq Bq Wq b len S).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+exact(Disjoint b len p k C(or_intror(conj Seg High))).
Qed.
End QboQ.

Module QboR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QboQ QboN Qbd QboM QRS Qar QY QT Qah QU QbG QZ QCS QQ Qbs Qaq Qas Qnw Qaxi QaQ Qad Qa5.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Local Abbreviation setter:= (Yh guestFn_htab_set).

Theorem Yh2e {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:
mapped s ->
Yh2c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
Yh2c t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros M(Named&Size&Live&Loc&Gap&Order&Both)Early Late Gl Dom Byte Words.
set(base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(pieces:=Y76 msg st item).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yav pieces).
assert(Buf:both buf 64).
{ left;left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Yh2Z s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid
M Both Early Late Buf Gl Dom Byte Words)as(Rt&Rest).
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- now rewrite Gl.
- intros h H;unfold Yo in H;rewrite Gl in H.
destruct(Live h H)as(Base&W&Wide&R);refine(conj Base(conj W(conj Wide _))).
refine(YfF s t h h _ _ _(table_lanes st)_ R(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J[L U];apply Words;destruct(Order b len(or_introl J))as(_&_&_&Of);unfold YU in Of;lia.
Qed.

 
Definition scan_words {F}(s t:state 64 F)(bs msg:word 64)item:=
memaddrs t=memaddrs s/\be t=be s/\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\
(forall b len a,YZ item b len ->w2n msg+176<=w2n b ->
YB b len a ->memory t a=memory s a) /\
forall h top,Yo s h ->Yo t top ->w2n h<=w2n top.

Lemma scan_words_trans {F}(s t u:state 64 F)bs msg item:
(exists h,Yo t h) ->scan_words s t bs msg item ->scan_words t u bs msg item ->
scan_words s u bs msg item.
Proof.
intros(h&Ptr)(D&B&L&A&G)(D' &B' &L' &A' &G').
split;[now rewrite D'|split;[now rewrite B'|split;[|split]]].
- intros a I J;rewrite(L' a I J);exact(L a I J).
- intros b len a I J C;rewrite(A' b len a I J C);exact(A b len a I J C).
- intros x y P Q;exact(N.le_trans _ _ _(G x h P Ptr)(G' h y Ptr Q)).
Qed.

Lemma Yh2f {F}(s t:state 64 F)(bs msg buf:word 64)item:
w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
scan_words s t bs msg item.
Proof.
intros A B G D E Keep;refine(conj D(conj E(conj _(conj _ _)))).
- intros;apply Keep;lia.
- intros b len a _ L C;apply Keep;unfold YB in C;lia.
- intros h top P Q;unfold Yo in*;rewrite G,P in Q;now injection Q as<-.
Qed.

Theorem Yh2g {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item tab aw key ret:
mapped s ->
Yh2c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
Yj s bs 72=Word tab ->Yj s tx 32=Word aw ->YhY s aw key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Yh2c t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item/\
scan_words s t bs msg item.
Proof.
intros M(Named&Size&Live&Loc&Gap&Order&Both)D S I Tk K V Run.
set(base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(pieces:=Y76 msg st item).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yav pieces).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
assert(Q:YeoZ s tx YaF both key).
{ right;exists(Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(Yh2Y s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF tab key(n2w 1)ret both pieces avoid
(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt&Rest) &Keep).
split.
2:{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(conj Dom(conj Byte(conj _(conj _ _)))).
- intros a L U;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;left;do 5 right;auto.
+unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
- intros b len a J H;exact(Keep b len a(or_intror(or_intror(conj J H)))).
- intros h top P Qtop;pose proof(proj1 Both)as(h0&_&_&_&Ptr&A&Lim&_).
assert(h0=h)by(unfold Yo in P,Ptr;rewrite P in Ptr;now injection Ptr);subst h0.
destruct(YoS s t h ret M P A Lim Run)as(_&u&Pu&_&Grow&_).
unfold Yo in Qtop,Pu;rewrite Qtop in Pu;now injection Pu as<-. }
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- rewrite(Yap _ _(proj1 storage_index_global_closed)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- intros top Pt;pose proof(proj1 Both)as(h&_&_&_&Ptr&A&Lim&_).
destruct(YoS s t h ret M Ptr A Lim Run)as(_&h0&P&_&Grow&Cap).
assert(h0=top)by(unfold Yo in P,Pt;rewrite Pt in P;now injection P);subst h0.
destruct(Live h Ptr)as(Base&W&Wide&R);refine(conj Base(conj W(conj Wide _))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YfF s t h top _ _ _(table_lanes st)_ R Grow W eq_refl Dom Byte _).
intros b len a J WordAt;exact(Keep b len a(or_intror(or_introl J))WordAt).
Qed.
End QboR.

Module QboS.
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
Import QboJ Qxb QT Qci Qax Qzu QbU Qck Qh3 QQO QLb QjD QJ Qac QN Qa2.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Abbreviation getter:=(Yh guestFn_get_pre_tx_storage).

Definition Yh2h(p:prog 64):=
match p with
|DecCall k _ f[panLang.Const w]_=>bool_decide(k=strlit "rec" /\f=strlit "alloc" /\w=n2w 32)
|_=>false end.
Definition Yh2i:=Eval vm_compute in grow_preparation 20(source_callees index_body).
Definition Yh2j:=Ydr Yh2i.
Example scan_allocation_checks:
forallb(YaG Yh2h Yh2j)(functions guestAst)=true/\
forallb(YaG(fun _=>false)Yh2j)(functions guestAst)=true/\
excludes_site(fun _=>false)Yh2j index_body=true/\
forallb(fun p=>negb(YiZ Yh2h p)||Y1a(strlit "get_pre_tx_storage")p)(subs index_body)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma lexical_parent {F} root(s:state 64 F)q y mark:
lreach root s q y ->mark q=true ->mark root=false ->
exists site x,lreach root s site x/\lchild site x q y/\YiZ mark site=true.
Proof.
intros L A B;inversion L as[|p x q0 y0 At Edge];subst;[congruence|].
exists p,x;split;[exact At|split;[exact Edge|]].
destruct Edge;cbn[YiZ];try exact A;try solve[rewrite A;reflexivity|rewrite A;apply orb_true_r].
destruct(negb _)in A;rewrite A;[reflexivity|apply orb_true_r].
Qed.

Import Qaf QU QdZ Q2b.
Import extra.
Local Opaque guestAst Yi evaluate.
Theorem Yh2k {F}(s y:state 64 F)addr:
code s=Yi ->Ya s(strlit "addr")addr ->reached index_body s(YhF true)y ->
exists x g z v,lreach index_body s(Yrq true)x/\
reached index_body s getter g/\Yl g=Yl x/\
evaluate(getter,g)=(Some(panSem.Return v),z) /\Yl y=Yl z/\Ya g(strlit "addr")addr.
Proof.
intros C Key At.
destruct scan_allocation_checks as(Closed&All&Root&Sites).
pose proof(YMG _ _ _ _ _ _ Closed All Root C At eq_refl)as L.
destruct(lexical_parent _ _ _ _ Yh2h L eq_refl eq_refl)as(p&x&Px&Step&Parent).
pose proof(Qci.lreach_sub _ _ _ _ Px)as I.
pose proof(proj1(forallb_forall _ _)Sites p I)as Check.
cbv beta in Check;rewrite Parent in Check.
pose proof(proj1(forallb_forall _ _)scan_getter_sites p I)as Site.
change(Y1a(strlit "get_pre_tx_storage")p=true)in Check.
cbv beta in Site;rewrite Check in Site;cbn[negb orb]in Site;apply bool_decide_spec in Site;subst p.
unfold Yrq in Step;cbn[Ye7D]in Step.
inversion Step as[| | | | | | |k sh f args q s0 bd ls rt val u En Run];subst.
assert(D:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(Yc2 _ _ _ _ C Px)En D)as ->.
exists x,(set_locals ls(dec_clock x)),u,val;split;[exact Px|split].
{ eapply reached_child;[exact(Yac _ _ _ _ Px)|eapply bound_run;exact En]. }
refine(conj eq_refl(conj Run(conj eq_refl _))).
pose proof(Yc2 _ _ _ _ C Px)as Cx.
assert(A:Ya x(strlit "addr")addr).
{ unfold Ya;rewrite(YiH(strlit "addr")index_body s(Yrq true)x ltac:(vm_compute;reflexivity)Px);exact Key. }
destruct En as(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite Cx,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.

Theorem Yh2l {F}(s y:state 64 F)addr:
code s=Yi ->Ya s(strlit "addr")addr ->reached index_body s(YhF true)y ->
exists x,lreach index_body s(Yrq true)x/\
(Yl y=Yl x \/
exists en fin before last rv v,
Yl en=Yl x/\Ya en(strlit "addr")addr/\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin/\reached index_body s Yco before/\
evaluate(Yco,before)=(Some(panSem.Return v),last) /\Yl y=Yl last).
Proof.
intros C Key At.
destruct(Yh2k s y addr C Key At)as(x&g&z&v&L&Hit&E&Run&Exit&Arg).
exists x;split;[exact L|].
destruct(Ye1W _ s g z addr v Hit(YP _ _ C _ _ Hit)Arg Run)
as[Frame|(en&fin&before&last&rv&_&Entry&K&Mark&Back&_&Site&Suf&End)].
- left;exact(eq_trans Exit(eq_trans Frame E)).
- right;exists en,fin,before,last,rv,v.
exact(conj(eq_trans Entry E)(conj K(conj Mark(conj Back(conj Site(conj Suf(eq_trans Exit End))))))).
Qed.
End QboS.

Module QboT.
Import Qad.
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
Import QaA QcM QboJ Qar QT Qah QU QbG Qbnl QQ QLb Qab Q2b QJ Qac QYf QeH Qaq Qa2 Qm1 QbNK QcL.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.


Import QboK QboL Q65 QeG Qbs QZ ProtectedGlobal Qb7G.

Import QboO QboP QboF Qno Qbt Qbd QY Qas QboR QboQ QboS Qxb QiD QaR.
Theorem Yh2m {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reserve:=fun u=>Yh2c u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in
let Cache:=fun u=>Reserve u/\scan_words s u bs msg item in
mapped s ->Ya s(strlit "addr")addr ->
FLOOKUP(globals s)YbA=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Yni s tx addr ->Reserve s ->
reached index_body s(YhF true)y ->
Cache y \/exists before last v,reached index_body s Yco before/\Cache before/\
evaluate(Yco,before)=(Some(panSem.Return v),last) /\Yl y=Yl last.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
assert(Ptr:forall u,Reserve u ->exists h,Yo u h).
{ intros u(_&_&_&_&_&_&_&h&_&_&_&_&_&_&H&_);eauto. }
assert(High:w2n buf+64<=w2n msg).
{ destruct R0 as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Tf&Fm&_) &_);lia. }
assert(C:Cache s).
{ split;[exact R0|exact(Yh2f s s bs msg buf item ltac:(lia)High eq_refl eq_refl eq_refl(fun _ _=>eq_refl))]. }
assert(Scratch:forall a b,mapped a ->Cache a ->globals b=globals a ->memaddrs b=memaddrs a ->be b=be a ->
(forall z,w2n z+8<=w2n buf \/w2n buf+64<=w2n z ->memory b z=memory a z) ->Cache b).
{ intros a b Ma(Ra&Wa)G D B W;split.
- exact(Yh2e a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Ma Ra Before After G D B W).
- exact(scan_words_trans s a b bs msg item(Ptr a Ra)Wa(Yh2f a b bs msg buf item ltac:(lia)High G D B W)). }
assert(Frame:forall a b,mapped a ->Yl b=Yl a ->Cache a ->Cache b).
{ intros a b Ma E Ca;exact(Scratch a b Ma Ca(f_equal(@globals 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)
(fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(Yh2l s y addr(proj1 M)Key At)as(x&L&Cases).
assert(Base:forall u,Cache u ->Y7 u bs tx msg fence first owns).
{ intros u((_&_&_&_&_&_&R&_) &_).
exact(Yd0 u bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)R). }
pose(P:=fun u=>mapped u/\Yni u tx addr/\Cache u).
assert(Px:P x).
{ refine(Yh2X s x buf P M KB _ _(conj M(conj Ix C))L).
- intros a b E(Ma&Ia&Ca).
refine(conj _(conj(Yh1P a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(Yl b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev(_&Ia&Ca).
destruct(YLk a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(Yh1Q a b bs tx msg fence first owns buf addr(Base a Ca)Buf After Ia D Words)as Ib.
refine(conj Loc(conj(YQ _ _ _ _ Ev Ma)(conj Ib
(Scratch a b Ma Ca _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvW k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx&I&Cached).
destruct Cases as[E|(en&fin&before&last&rv&v&Entry&Addr&Run&Exit&At0&Ev&E)].
{ left;exact(Frame x y Mx E Cached). }
right;exists before,last,v;refine(conj At0(conj _(conj Ev E))).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin before(YQ _ _ _ _ Run Me)Exit).
pose proof(Base en Ce)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl en bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoQ en fin bs(Yx q)rv(proj1 Me)Bs Slot Run)as(u&z&ret&key&Eu&Ez&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Eu;exact Me).
apply(Frame z fin(YQ _ _ _ _ Body Mu)Ez).
destruct(Yh1P x u tx addr(eq_trans Eu Entry)I)as(aw&Cell&Index).
assert(D:Yj u bs 72=Word(Yx q))by(change(Yj(Yl u)bs 72=Word(Yx q));rewrite Eu;exact(proj2 Slot)).
destruct(Frame en u Me Eu Ce)as(Ru&Wu).
destruct(Yh2g u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Yx q)aw addr ret
Mu Ru D Cell Index T K V Body)as(Rz&Wz).
exact(conj Rz(scan_words_trans s u z bs msg item(Ptr u Ru)Wu Wz)).
Qed.
End QboT.

Module QboU.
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
Import QaA QbR Qar QT QbG QQ Qb9 QLv QGO Qb59 Qaq Qas Qkj Qad Qa5 Qcj Qae.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).

Import alignment.

Definition Yh2n {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)(wanted:word 64->Prop)(X:word 64->N->Prop):=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\
(forall b n,X b n ->YU b n buf 64) /\YDR s hp buf X/\Yjr s bs tx msg owns X/\
YwN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b n,YZ ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n/\YB b n a).

Theorem Yh2o {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
Yh2n s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YB b n a ->memory t a=memory s a) ->
(forall st,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx st)) ->
YaB s hp st ->forall b n a,YZ st b n ->YB b n a ->memory t a=memory s a) ->
Yh2n t top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X.
Proof.
intros owns M H P Al Span(Bounds&Gap& (st&Named&Size&Live&Sep) &Cover&Dc&Ic&Wc)G Dom Byte Keep StKeep.
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&R)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp top _ _ _(table_lanes r)_ R(proj1 Span)W eq_refl Dom Byte Kept). }
split;[intros b k B;pose proof(Bounds b k B);lia|split;[exact Gap|split]].
- exists st;split;[rewrite G by(cbn;tauto);exact Named|exact(conj Size(conj(Move st Live(StKeep st Named Live))Sep))].
- split;[|split].
+refine(Yevh s t bs tx msg fence first hp top owns X(proj1 Dc)H(proj1 Span)Dom Byte Cover _).
intros os fs ws B T W Gr a Cell;destruct(Cover hp os fs ws H B T W Gr a Cell)as(b&k&J&WordAt);exact(Keep b k a J WordAt).
+exact(Yeyc s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Dc H P Al Span Cover Ic
(fun k I=>G k ltac:(cbn in I|-*;tauto))Dom Byte Keep).
+split;[|exact Wc].
destruct Dc as(_&h&ps&rs&zs&os&fs&ix&Ptr&_&_&_&_&_&_&Name&_&_&Ready&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros q N R;rewrite G,Name in N by(cbn;tauto);injection N as E.
pose proof(Move ix Ready(fun b k a J=>Keep b k a(Ic ix Name Ready b k J)))as Rt.
assert(ix=q)by(exact(Ya7 t top top ix q(YaQ t top ix Rt)(YaQ t top q R)E)).
subst q;exact(Ic ix Name Ready).
Qed.
End QboU.

Module QboV.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QboU QbR Qxb Qar Qcv QT Qah Qau QbG Qan Qaj QfQ QQ QcB Qab Qai Q2b Qao QJ Qac Qcq Qaa Qaq Qas QG Qaqe Qb9B Qarp Qad Qae.
Open Scope N_scope.

Local Abbreviation YgP:=(YhF true).
Import panLang.

Definition Yh2p {F}(s:state 64 F)hp(X:word 64->N->Prop)b len:=
X b len \/exists st,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx st)) /\
YaB s hp st/\YZ st b len.

Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ye1X.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Yco)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh2q input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X(wanted:word 64->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->
Yh2n s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X ->
(forall b n,Yh2p s hp X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) ->
YEr s(Yh2p s hp X) ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
forall y top,Yl y=Yl t ->Yo y top ->
Yh2n y top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X.
Proof.
intros owns Decl start Sys At U Pair H Al Low Limit Nib Ready Bounds Cache Run Time y endp Exit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YR guestAst _ s0 Decl)).
pose proof(Yae _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yho Yco s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:Ygd s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(Yco,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yo in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Yco,s)(proj1 Ms)AtKey _ _ Run). }
assert(Words:forall b n a,Yh2p s hp X b n ->YB b n a ->memory t a=memory s a).
{ intros b len a Part W;destruct(Bounds b len Part)as(B&Size&End&Sponge&Nibbles);pose proof W as(L&E).
apply(Yf5Q input ctxt s0 k sys s t ret nib hp a lower(Yh2p s hp X)Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(top=endp).
{ change(Yo(Yl y)endp)in Heap;rewrite Exit in Heap;change(Yo t endp)in Heap.
unfold Yo in Heap;rewrite P in Heap;now injection Heap. }
subst endp.
refine(Yh2o s y hp top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X Ms H Heap Al' Span Ready _ _ _ _ _).
- intros name In;rewrite(f_equal(fun z=>FLOOKUP(globals z)name)Exit:FLOOKUP(globals y)name=FLOOKUP(globals t)name);exact(Names name In).
- exact(eq_trans(f_equal(@memaddrs 64 _)Exit)D).
- exact(eq_trans(f_equal(@be 64 _)Exit)Byte).
- intros b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_introl J)C)).
- intros st N R b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_intror(ex_intro _ st(conj N(conj R J))))C)).
Qed.
End QboV.

Module QboW.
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
Import QaA QcM QboJ Qar QT Qah QU QbG Qbnl QQ QLb Qab Q2b QJ Qac QYf QeH Qaq Qa2 Qm1 QbNK QcL.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.


Import QboK QboL Q65 QeG Qbs QZ ProtectedGlobal Qb7G.

Import QboO QboP QboF Qno Qbt Qbd QY Qas.
Theorem Yh2r {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Cache:=fun u=>Yh2J u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item in
mapped s ->Ya s(strlit "addr")addr ->w2n ws+40<=w2n bs ->
FLOOKUP(globals s)YbA=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Yni s tx addr ->Cache s ->
reached index_body s Yco y ->Cache y.
Proof.
intros owns Cache M Key Low KB Before After Ix C At.
assert(Frame:forall a b,mapped a ->Yl b=Yl a ->Cache a ->Cache b).
{ intros a b Ma E Ca.
exact(Yh2a a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item
Ma Ca Before After Low(f_equal(@globals 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)
(fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(Yh2V s y addr(proj1 M)Key At)as(x&en&fin&rv&L&Entry&Addr&Run&Exit).
pose(P:=fun u=>mapped u/\Yni u tx addr/\Cache u).
assert(Px:P x).
{ refine(Yh2X s x buf P M KB _ _(conj M(conj Ix C))L).
- intros a b E(Ma&Ia&Ca).
refine(conj _(conj(Yh1P a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(Yl b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev(_&Ia&Ca).
destruct(YLk a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(Yh1Q a b bs tx msg fence first owns buf addr(proj1(proj2(proj2 Ca)))Buf After Ia D Words)as Ib.
refine(conj Loc(conj(YQ _ _ _ _ Ev Ma)(conj Ib
(Yh2a a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item Ma Ca Before After Low _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvW k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx&I&Cached).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin y(YQ _ _ _ _ Run Me)Exit).
pose proof(proj1(proj2(proj2 Ce)))as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl en bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoQ en fin bs(Yx q)rv(proj1 Me)Bs Slot Run)as(u&z&ret&key&Eu&Ez&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Eu;exact Me).
apply(Frame z fin(YQ _ _ _ _ Body Mu)Ez).
destruct(Yh1P x u tx addr(eq_trans Eu Entry)I)as(aw&Cell&Index).
assert(D:Yj u bs 72=Word(Yx q))by(change(Yj(Yl u)bs 72=Word(Yx q));rewrite Eu;exact(proj2 Slot)).
exact(Yh2b u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item(Yx q)aw addr ret
Mu(Frame en u Me Eu Ce)D Cell Index T K V Body).
Qed.
End QboW.

Module QboX.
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
Import QaA QcM QboJ Qar QT Qah QU QbG Qbnl QQ QLb Qab Q2b QJ Qac QYf QeH Qaq Qa2 Qm1 QbNK QcL.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.


Import QboK QboL Q65 QeG Qbs QZ ProtectedGlobal Qb7G.
Theorem Yh2s {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped s ->Ya s(strlit "addr")addr ->sourceBase<=w2n ws ->
FLOOKUP(globals s)YbA=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Tables s ->Yni s tx addr ->YbU s bs ws item ->
reached index_body s Yco y ->
YbU y bs ws item/\Tables y.
Proof.
intros owns Tables M Key Low KB Before After Ts Ix C.
apply(Yh2W s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item M Key Low).
intros x L.
pose(P:=fun u=>Tables u/\Yni u tx addr/\YbU u bs ws item).
refine(Yh2X s x buf P M KB _ _(conj Ts(conj Ix C))L).
- intros a b E(Ta&Ia&Ca).
refine(conj(Yrx a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Ta)(conj(Yh1P a b tx addr E Ia)_)).
change(YbU(Yl b)bs ws item);rewrite E;exact Ca.
- intros p a b Piece Ma K Ev(Ta&Ia&Ca).
destruct(YLk a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
destruct(Yf0G a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Before After Ta Ev)as(Tb&_&_).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(Yh1Q a b bs tx msg fence first owns buf addr(proj1 Ta)Buf After Ia D Words)as Ib.
refine(conj Loc(conj Tb(conj Ib(Yis a b bs bs ws item Ca(N.le_refl _)_ D B _)))).
+refine(ProtectedGlobal.globals_check_sound(strlit "ws")_(YvW _ 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity.
+intros c len z Seg W;apply Words;destruct(YkU a bs ws item Low Ca c len Seg)as(_&_&End).
unfold YB in W;left;lia.
Qed.
End QboX.

Module QboY.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QboE QbR Qar QdV QbG Qbb Qjz QaI Qaq Qas Qkj Qy6 Qaxk QEJ Qad QFm.
Open Scope N_scope.

Import panLang.

 
Definition Yh2t {F}(s:state 64 F)msg(hp:word 64)ix:=
(forall p k,YZ ix p k ->YU msg 176 p k) /\
forall ws q,List.Forall2(YaR s msg)message_access_rows ws ->
List.In q ws ->Ybe s hp q ->Yav(YZ q)ix.
End QboY.

Module QboZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Ql7 QboY QboG QbnR QboQ QbNV QbR Qar Q1X QbG Qy4 Qjz QiD QVM QaR Qaq Qas Qy6 Qaxk Qad Qa5.
Open Scope N_scope.
Import alignment.

Definition Yh2u {F}(s:state 64 F)msg:=
forall h st,Yo s h ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx st)) ->
YaB s h st ->Yh2t s msg h st.

Theorem Yh2v {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
w2n bs<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YkA s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Yj8 s bs tx buf arr ->Yh2u s msg ->
Yh2M s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->
exists st,Yh2c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros owns A B T(Base&_& (Pair&_) &_)Prot Warm Route.
set(High:=fun p k=>YZ item p k/\w2n msg+176<=w2n p).
assert(Pack:Ykl pl bs msg item/\
Y7 s bs tx msg fence first High/\
(forall h st,Yo s h ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx st)) ->
YaB s h st ->w2n arr+128<=w2n(Yx st) ->Yav(YZ st)item) /\
(forall h ix,Yo s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s h ix ->Yav High ix) /\
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(Yh10 s bs dir packet X item)).
{ destruct Route as[(Low&_&_&_&Start&Ready)|( (kb&Prefix) &Loc&Live&Index&Reg)].
- destruct Base as(Runtime&h&ps&rs&zs&os&fs&ix&P&D&Bl&Tr&G&Strong&Sep&Name&Width&Lo&R&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Extra) &Last).
assert(Loc:forall p k,YZ item p k ->w2n pl+64<=w2n p/\w2n p+k<=w2n bs).
{ intros p k Seg;pose proof(YQV s bs item Ready p k Seg).
destruct Ready as(Base&_&Str&C);pose proof(Yha s bs _ _ _ _ C Base Str p k Seg);lia. }
pose proof Runtime as(_&_&_&_&_&_&_&Bt&Tf&Fm&_).
split;[intros p k J;left;exact(Loc p k J)|split].
+refine(Yd0 s bs tx msg fence first owns High _ Runtime).
intros p k(J&L);pose proof(Loc p k J);lia.
+split;[|split].
*intros hp st H N S LowSt b len p k I J;pose proof(Loc p k J);pose proof(YQV s hp st S b len I);right;lia.
*intros hp q H N S p k b len(J&L);pose proof(Loc p k J);lia.
*split;[exact Runtime|exists h,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Extra|]]|exact Last].
intros p k J;left;exact(proj2(Loc p k J)).
- split;[exact Loc|split;[|split;[|split;[|exact Reg]]]].
+refine(Yd0 s bs tx msg fence first _ High _
(YEF s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)).
intros p k(J&_);right;right;exact J.
+intros h st H N S _ b len p k I;apply(Live b len p k);right;exists h,st;auto.
+intros h ix H N R p k b len(J&L)I;pose proof(Index h ix H N R p k J L b len I);unfold YU in*;lia. }
destruct Pack as(Loc&Cache&Gap&Index&Runtime&h&ps&rs&zs&os&fs&ix&H&D&Bl&Tr&G&Strong&Sep&Name&Width&Lo&R&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat& (_&st&Named&Size&Live&Cover) &Far) &Last).
destruct(Prot h os fs st H Bl Tr(fun q I=>proj1(proj1 G q I))Named Live)as(Low&Away&Buf).
destruct(Warm h st H Named Live)as(Msg&Rows).
pose proof Runtime as(_&_&_&_&_&_&_&Bt&Tf&Fm&_).
exists st;refine(conj Named(conj Size(conj _(conj Loc(conj(Gap h st H Named Live Low)(conj _ _)))))).
- intros hp P;unfold Yo in H,P;rewrite H in P;injection P as<-;exact Live.
- intros p k[J|(_&L)];[|unfold YU;lia].
pose proof(YQV s h st Live p k J).
split;[lia|split;[exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))J)|]].
exact(conj(Msg p k J)(Buf buf 64 p k(conj eq_refl eq_refl)J)).
- split.
+assert(Ext:Y7 s bs tx msg fence first(fun b n=>owns b n \/YZ st b n)).
{ refine(Yf2g s bs tx msg fence first owns(YZ st)Runtime _ _).
*intros hp old fresh warm P Block Tx W Group q I.
assert(hp=h)by(unfold Yo in H,P;rewrite H in P;now injection P);subst hp.
apply YDt;pose proof(proj1(proj1 Group q I))as Q.
apply in_app_or in I as[J|J];[|exact(Rows warm q W J Q)].
destruct(Prot h old fresh st H Block Tx(fun r L=>proj1(proj1 Group r(in_or_app _ _ _(or_introl L))))Named Live)as(_&Peers&_).
intros b len p k S;apply(Peers b len p k);right;right;exists q;auto.
*intros b len I;destruct Live as(BaseSt&_&Str&C);pose proof(Yha s h _ _ _ _ C BaseSt Str b len I).
split;[lia|split;[lia|intros hp P;unfold Yo in H,P;rewrite H in P;injection P as<-;lia]]. }
refine(Yd0 s bs tx msg fence first _ _ _(Yqu s bs tx msg fence first _ High Ext Cache)).
intros b len[I|[I|I]];[left;now left|left;now right|now right].
+exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
*intros p k[J|(J&L)];[exact(Cover p k J)|destruct(Far p k J)as[U|(_&C)];[lia|exact C]].
*intros q N S p k b len[J|J]I;[|exact(Index h q H N S p k b len J I)].
pose proof(Pair h q st H N Named S Live b len p k I J);unfold YU in*;lia.
Qed.
End QboZ.

Module Qboa.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QL1 Qb5 QT Qah Qax Qaj Qa9 QQ Qab Qai Qc8 QJ Qcd Qaa Qas QG Qm1.
Open Scope N_scope.

Local Example Yh2w:
keeps_key(strlit "ws")Ynj YaV=true/\
keeps_key(strlit "bs")Ydj YaV=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem Yh2x input ctxt s0 k sys lower p en bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys p en ->
lower<=clock sys ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
w2n ws+40<=w2n bs/\Ya9 start ws.
Proof.
intros D start Sys At Cut U P B W.
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D Sys Cut U P)
as(b&h&w&base&bo&item&Root&To&_&_&Bs&Older&Work& (Ws&_&_&Low&_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
pose proof(Yn _ _ _ _ _ _ To At)as Path.
rewrite(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _ Code(proj1 Yh2w)Path)),Ws in W.
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Code(proj2 Yh2w)Path)),Bs in B.
injection W as<-;injection B as<-.
split;[|exact Work].
specialize(Older(Yx item)88(or_introl(conj eq_refl eq_refl)));lia.
Qed.
End Qboa.

Module Qbob.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QSj QaA Qbd QY Qbb QaxV Qas Qkj Qbnd QaW.
Open Scope N_scope.
Lemma Yh2y {F}(s t:state 64 F)bs tx msg os fs ws q:
List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->
List.Forall2(YaR s msg)message_access_rows ws ->
List.NoDup(map Yx((os++fs)++ws)) ->
Yb8(Yh1C s bs tx msg)s t ->
List.In q ws ->YRa s t(Yx q).
Proof.
intros Bl Tr Wa ND Peer I a C.
apply(Peer(Yx q)88 a);[|exact C].
left;right;right;right;exists q;split;[reflexivity|split;[reflexivity|split]].
- destruct(YDw _ _ _ 6%nat YaF Bl eq_refl)as(r&At& ((_&Slot) &_)).
change(Yj s bs 72=Word(Yx r))in Slot.
rewrite Slot;intro E;injection E as E.
rewrite map_app in ND;apply(NoDup_app_disj(map Yx(os++fs))(map Yx ws)ND(Yx r)).
+apply in_map;apply in_or_app;left;eapply List.nth_error_In;exact At.
+rewrite E;apply in_map;exact I.
- left;exists os,fs,ws;split;[exact Bl|split;[exact Tr|split;[exact Wa|apply in_or_app;now right]]].
Qed.
End Qbob.

Module QHB.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QaA QbR Qes QY Qb35 Qbb Qb9 Qbz QeH QRc QV4 Qbj QaI QaxV QaR QO3 Qaq Qas Qbo7 Qy6 QbnS Qbnd QaQ Qad Qcj QIP.
Open Scope N_scope.
Definition Yh2z {F}(s:state 64 F)msg ix:=
(forall p k,YZ ix p k ->YU msg 176 p k) /\
forall ws q,List.Forall2(YaR s msg)message_access_rows ws ->List.In q ws ->
forall p k,YZ ix p k ->YU(Yx q)88 p k.

Lemma Yh30 {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first hp ix owns:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
88<=w2n bs ->Yj8 s bs tx buf arr ->Ysh s bs ->
Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->Yh2z s msg ix ->
Yav(Yum(Yh1C s bs tx msg)buf)ix.
Proof.
intros(Runtime&h&parts&records&zones&old&fresh&ac&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest)
Low Prot(Pair&_)Hp Named Live(Msg&Warm).
assert(h=hp)by(unfold Yo in H,Hp;rewrite Hp in H;now injection H);subst h.
destruct(Yzg s bs tx msg fence first hp owns Runtime Hp)as(os&fs&ws&Bl&Tr&Wa&Gr&_).
assert(Rd:forall q,List.In q(os++fs) ->Ybe s hp q).
{ intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I)))). }
destruct(Prot hp os fs ix Hp Bl Tr Rd Named Live)as(_&Away&Buf).
intros b len p k[Peer|Buffer]Seg;[|exact(Buf b len p k Buffer Seg)].
destruct Peer as[Row|(h&q&R&Slot&Piece)].
- destruct(Yh12 s bs tx msg os fs ws ac b len Bl Tr Wa Name Row)
as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I& -> & -> &_)]]]].
+pose proof(Away(n2w 88)(w2n bs+80-88)p k(or_introl(conj eq_refl eq_refl))Seg)as E.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in E;lia.
+exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))Seg).
+exact(Msg p k Seg).
+exact(Pair hp ac ix Hp Name Named Ready Live _ _ p k(or_introl(conj eq_refl eq_refl))Seg).
+apply in_app_or in I as[I|I];[apply Away;[right;right;exists q;split;[exact I|left;auto]|exact Seg]|exact(Warm ws q Wa I p k Seg)].
- destruct(YDw _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &_)).
change(Yj s tx 32=Word(Yx src))in Tx.
assert(I:List.In src(os++fs))by(apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(Ya7 s h hp q src R(Rd src I));congruence);subst q.
apply Away;[right;right;exists src;auto|exact Seg].
Qed.

Import Qkj Qbob QboY.
Definition Yms {F}(s:state 64 F)msg:=
forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->Yh2z s msg ix/\Yh2t s msg hp ix.




Lemma Yh31 {F}(s t:state 64 F)bs tx msg fence first owns buf:
Y7 s bs tx msg fence first owns ->Yms s msg ->Yh1z s t buf ->
Yb8(Yh1C s bs tx msg)s t ->
(forall spec,List.In spec message_access_rows ->Yj t msg(record_offset spec)=Yj s msg(record_offset spec)) ->
Yms t msg.
Proof.
intros(h&os&fs&ws&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Wa&Gr&ND&_)
Prev(_&Move)Peer Words hp ix Hp Named Live.
destruct(Move hp ix Hp Named Live)as(h0&old&Ptr&Name&R&Addr&Shift&_).
assert(h0=h)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h0.
destruct(Prev h old H Name R)as((M&W) &_&Whole).
split;split.
- intros b n Seg;destruct(Yeow t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(M b n Was)|left;lia].
- intros warm q Bind I b n Seg.
destruct(Yf0M s t msg _ _ _ Wa Bind Words q I)as(v&InV&E);rewrite E.
destruct(Yeow t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(W ws v Wa InV b n Was)|left].
destruct(proj1(proj1 Gr v(in_or_app _ _ _(or_intror InV))))as(L&K&Wide&Rep).
destruct(YcA s h _ _ _ _ Rep L Wide(Yx v)88(or_introl(conj eq_refl eq_refl)))as(_&_&End);lia.
- intros b n Seg;destruct(Yeow t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(M b n Was)|left;lia].
- intros warm q Bind I Q p k b n J Seg.
destruct(Yf0M s t msg _ _ _ Wa Bind Words q I)as(v&InV&E).
pose proof(proj1(proj1 Gr v(in_or_app _ _ _(or_intror InV))))as V.
assert(q=v)by(exact(YFJ s t h hp v q V Q E
(Yh2y s t bs tx msg os fs ws v Bl Tr Wa ND Peer InV))).
subst q.
destruct(Yeow t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(Whole ws v Wa InV V p k b n J Was)|left].
destruct V as(L&K&Wide&Rep).
destruct(YcA s h _ _ _ _ Rep L Wide p k J)as(_&_&End);lia.
Qed.
End QHB.

Module Qboc.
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
Import Qdf QaA QHB QbR Qxb Qar QhV QT Qah QdV QbG Qan QboB Qy4 Qa9 Qaro QcB Qvp Q2b QJ Qcd QeH Qjz Qara QGO QN Qaq Qas QG Qaxt Qkj Qy6 Qaxk Qarp Qad Qcp QcL QLv Qbnr.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Definition Yh32 {F}(start en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)(X:word 64->N->Prop)sources:Prop:=
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
Yms en msg/\
forall hp r,Yo en hp ->Yoj en hp bo bo bs r ->
exists ws item,
(forall u hp,reached index_body en Yco u ->Tables u ->Yo u hp ->
exists nib X,FLOOKUP(globals u)YaH=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\
YEr u X/\Yjr u bs tx msg owns X/\
YwN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
(forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yx ix)) ->
YaB u hp ix ->forall b n,YZ ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n/\YB b n a)) /\
(forall u hp,reached index_body en(YhF true)u ->Tables u ->Yo u hp ->
exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\
(forall b n,X b n ->YU b n buf 64) /\YDR u hp buf X/\Yjr u bs tx msg owns X/\
YwN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
(forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yx ix)) ->YaB u hp ix ->forall b n,YZ ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n/\YB b n a)) /\
(forall before mid q,reached index_body en Yco before ->Yoj before mid bo bo bs q ->
Yx q=Yx r ->YEr before(YET bs q)) /\
sourceBase<=w2n ws/\
YbU en hp ws item/\
(w2n ws+40<=w2n bs/\Yh28 en hp bs tx arr buf msg dir packet X(Yvi en sources)r item) /\
Ya9 start ws.

Theorem Yh33 {F}(start mid en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
code start=Yi ->reached QG.entry_call start Yb3 mid ->
reached Yb3 mid index_body en ->88<=w2n bs ->
YkA en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Yj8 en bs tx buf arr ->
Yh32 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources ->
YVd start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(Yvi en sources).
Proof.
intros owns Code Root Hit Low(Reg&Cov&Sep&Floor)Prot(Warm&Inputs)hp r ix H Ret Name Size Live.
destruct(YeOi start mid en Code Root Hit)as(caller&addr&slot&_&_&_&A&S&_).
destruct(Inputs hp r H Ret)as(ws&item&Suffix&Alloc&Sites&WsLow&WC& (Before&Safe) &Work).
exists addr,slot,ws,item.
refine(conj A(conj S(conj Suffix(conj Alloc(conj Sites(conj WsLow(conj WC(conj(conj Before Safe)(conj _(conj Work _)))))))))).
- intros b len p w Seg Piece.
pose proof(YQV en hp ix Live b len Seg).
pose proof(Floor hp ix H Name Live).
destruct Safe as[Bound|(_&_&_&Cover&_)].
+right;specialize(Bound p w Piece);lia.
+exact(Cover b len ltac:(lia)(or_introl(or_intror(ex_intro _ hp(ex_intro _ ix(conj H(conj Name(conj Live Seg)))))))p w Piece).
- exact(Yh30 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first hp ix owns
(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)Low Prot Sep H Name Live(proj1(Warm hp ix H Name Live))).
Qed.
End Qboc.

Module Qbod.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdf QaA Qbd QbR Qar Qd7 Qem QT QdV QbG QZ Qbb Qbs Qb9 QLv Qjz QGO Qbj QaI Qaq Qas Qaxk QfP Qad Qa5 QaW Qcj.
Open Scope N_scope.

Import panLang.
Import QboE Qkj Qes.

 
Definition Yazd(pl:word 64) (lo:N) (p:word 64) (len:N):=
lo<=w2n p/\len=24/\w2n p+24<=w2n pl+64.

Lemma Yh34 pl lo r(X:word 64->N->Prop):
(forall p k,YZ r p k ->w2n pl+64<=w2n p) ->
Yav X r ->Yav(fun p k=>X p k \/Yazd pl lo p k)r.
Proof.
intros Hi Old p k b n[H|H]B;[exact(Old p k b n H B)|].
left;unfold Yazd in H;pose proof(Hi b n B);lia.
Qed.
Local Lemma Yh35 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X Y:word 64->N->Prop):
YwN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->(forall b len,X b len ->Y b len) ->
YwN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX)Sub.
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|intros b len P;exact(Sub b len(DirCover b len P))]|exact IX].
Qed.
Lemma Yh36 {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)P(lo:N) (wanted:word 64->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s hp ->
Yh2H s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P ->
88<=lo ->lo<=w2n pl ->w2n bs<=w2n hp ->
(forall a,wanted a ->YgS pl bo a \/Yazd pl lo a 24) ->
(forall Y,P Y ->P(fun p k=>Y p k \/Yazd pl lo p k)) ->
exists X,P X/\
(forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\lo<=w2n b/\YU b len buf 64) /\
Yjr s bs tx msg owns X/\
YwN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->forall b n,YZ ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n/\YB b n a).
Proof.
intros owns L A B O K T F0 Hp PropY Base Low Top Widen Extend.
destruct(Yh2I s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P
L A B O K T F0 Hp PropY)as(Y&PY&Bounds&Look&RC&Ix&Early).
exists(fun p k=>Y p k \/Yazd pl lo p k);split;[exact(Extend Y PY)|].
split.
- intros p k[C|C].
+destruct(Bounds p k C)as(H&I&J&D&E);exact(conj H(conj I(conj J(conj(N.le_trans _ _ _ Low D)E)))).
+unfold Yazd in C;repeat split;try lia;left;lia.
- split.
+intros h os fs ws H R S U G a Rg.
destruct(Look h os fs ws H R S U G a Rg)as(b&k&J&V).
exists b,k;exact(conj(or_introl J)V).
+split;[exact(Yh35 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y(fun p k=>Y p k \/Yazd pl lo p k)RC(fun b len C=>or_introl C))|].
split;[intros r N R p k B0;left;exact(Ix r N R p k B0)|].
intros a W;destruct(Widen a W)as[H|H].
*destruct(Early a H)as(b&k&J&V);exists b,k;exact(conj(or_introl J)V).
*exists a,24;split;[right;exact H|unfold YB;lia].
Qed.
End Qbod.

Module Q8n.
Import QboH QA0 QtW QboT QboQ QboU QboV Qa5 QboW QboG Qaj QboX Qbnl QeG QU QQ Qab QboF QboZ QboD Qa8 Qaz Qvo Qboa.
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
Import Qdf QaA QHB QbR Qxb Qar QhV QT Qah QdV QbG Qan QboB Qy4 Qa9 Qaro QcB Qvp Q2b QJ Qcd QeH Qjz Qara QGO QN Qaq Qas QG Qaxt Qkj Qy6 Qaxk Qarp Qad Qcp QcL QLv Qbnr.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import Qaa Qbd Qaq QboE QfP QbNN Qboc QlK Qd0 QaV Qai QaR QaxV Qb9 QaI Qcj Qbj QRc Qes Qae QY Qad.
Lemma Yh37 {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix fence first mid q:
Y7 s bs tx msg fence first owns ->Yo s hp ->
Yoj s mid bo bo bs q ->
forall b len,YET bs q b len ->
Yh2D s hp bs tx msg pl bo owns dir parts records zones ix b len.
Proof.
intros R H(_& (_&Field) &_&_&_&Ready&_)b len[B|Seg];[left;exact B|].
destruct(Yzg s bs tx msg fence first hp owns R H)as(os&fs&ws&Bl&Tr&Wa&Gr&_).
destruct(YDw _ _ _ 6%nat YaF Bl eq_refl)as(dst&Ar& ((_&Dst) &_)).
change(Yj s bs 72=Word(Yx dst))in Dst.
assert(J:List.In dst((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact Ar).
assert(q=dst)by(apply(Ya7 s mid hp q dst Ready(proj1(proj1 Gr dst J)));congruence);subst q.
do 7 right;exists os,fs,ws,dst;auto 8.
Qed.

Definition Yh38 {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources:=
exists ws item,Yh2O en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.

Import Qbod QdE Qan.

Definition scan_words {F}(start:state 64 F)pl bo(a:word 64):=
YgS pl bo a \/
(w2n a+24<=w2n pl+64/\w2n YG<=w2n a/\
forall nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->w2n nib+64<=w2n a).

Lemma Yh39 {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item lo:
w2n pl+64<=w2n bs ->w2n bs<=w2n arr ->Yo s h ->
Yh2c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
w2n bs<=w2n h/\
(forall Y,YDR s h buf Y/\Yav Y item/\Yav(YZ st)item ->
YDR s h buf(fun p k=>Y p k \/Yazd pl lo p k) /\
Yav(fun p k=>Y p k \/Yazd pl lo p k)item/\Yav(YZ st)item).
Proof.
intros PL BA H(N&_&S&Loc&_&Order& (hp&_&_&_&P&_&_&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp=h)by(unfold Yo in H,P;rewrite H in P;now injection P);subst hp.
split;[lia|].
intros Y((q&Name&Size&Ready&Away) &Old&Gap).
assert(st=q)by(apply(Ya7 s h h st q(YaQ s h st(S h H))(YaQ s h q Ready));rewrite Name in N;now injection N).
subst q;split.
- exists st;split;[exact Name|split;[exact Size|split;[exact Ready|]]].
intros b len p k[[I|I]|I]J.
+exact(Away b len p k(or_introl I)J).
+left;unfold Yazd in I;pose proof(Order p k(or_introl J));lia.
+exact(Away b len p k(or_intror I)J).
- split;[apply(Yh34 pl lo item Y);[|exact Old]|exact Gap].
intros p k Seg;specialize(Loc p k Seg);lia.
Qed.
Theorem Yh3A input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Ydm en bs tx buf arr msg(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
FLOOKUP(globals en)YbA=Some(ValWord buf) ->
(exists addr,Ya en(strlit "addr")addr/\Yni en tx addr) ->
Yj8 en bs tx buf arr ->YlL en bs bo buf(YdB sources) ->
YkA en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->
(Yms en msg/\Yh38 en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources) ->
Yh32 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(scan_words start pl bo)X sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Ord KeyBound Workspace KB(addr&Key&ArgIx)Prot Peers LoopU(Heads&ws&item&Geometry).
split;[exact Heads|].
intros hp r H Ret.
assert(World:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ destruct Geometry as[(_&W&_)|((h0&_&W&_) &_)];exact W. }
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh2x input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
assert(LowWs:sourceBase<=w2n ws)by(pose proof(proj1 Work)as StartWs;change(w2n YG)with 2701132496 in StartWs;unfold sourceBase;lia).
pose proof(Yh2P en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r LowWs End Ord ltac:(lia)Prot Peers H Ret Geometry)as Route.
destruct(Yh2v en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Route)as(st&Res).
pose proof(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 LoopU))as Initial.
assert(Floor:w2n bs<=floor)by lia.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
destruct(Yh2N en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item Route)as(Entry&Cases).
destruct(Yh2C en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r Workspace Ord KeyBound ltac:(lia)ArrFloor A K H Ret Entry)as(WC&Safe).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N)as N0.
set(low:=N.max(w2n nib+64)(w2n YG)).
assert(LL:88<=low)by(unfold low;change(w2n YG)with 2701132496;lia).
assert(LP:low<=w2n pl)by(unfold low;lia).
assert(Wide:forall a,scan_words start pl bo a ->YgS pl bo a \/Yazd pl low a 24).
{ intros a[I|(Hi&Sp&Lo)];[now left|right;unfold Yazd,low;specialize(Lo nib N);lia]. }
assert(LocAll:forall p k,YZ item p k ->w2n pl+64<=w2n p).
{ pose proof Res as(_&_&_&Loc&_&_& (hp1&_&_&_&_&_&_&Bt&Tf&Fm&_) &_).
intros p k0 J;specialize(Loc p k0 J);lia. }
assert(Cache:forall u,reached index_body en Yco u ->
exists h,Yo u h/\YbU u h ws item/\
Yh2H u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yav Y item)).
{ intros u Hit;destruct Cases as[(Early&Cold)|Moved].
- assert(Low:sourceBase<=w2n ws)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
destruct(Yh2s en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item Me Key Low KB ltac:(lia)K Initial ArgIx Cold Hit)as(C&Tables).
exact(Yh2L u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item PL B O A K Floor L Early C Tables).
- exact(Yh2K u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item PL B O A K Floor(Yh2r en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item Me Key End KB ltac:(lia)K ArgIx Moved Hit)). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n YG)with 2701132496 in Low;unfold sourceBase;lia|exact(conj WC(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Cache u Hit)as(top&Ptr&Ready&Regions).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(proj1 Tables)as(top&_&_&_&P0&_&_&Bt0&Tf0&Fm0&Mf0&Fh0&_).
assert(top=h)by(unfold Yo in P0,Hu;rewrite Hu in P0;now injection P0);subst top;clear P0.
destruct(Yh36 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu Regions LL LP ltac:(lia)Wide(fun Y=>Yh34 pl low item Y LocAll))
as(Y&Away&Bounds&Look&RC&Ix&Early).
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof(Ykc input ctxt s0 k sys Yco u D Sys Site)as Eq.

unfold low in Bounds;exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top&os&fs&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(YFR input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away
(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))).
- intros u h Hit Tables Hu.
destruct(Yh2m en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)
as[(Here&_)|(before&last&v&Seen& (Before&_) &Run&Exit)].
+destruct(Yh39 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)Hu Here)as(TopLow&Widen).
destruct(Yh36 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu
(Yh2d u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here)LL LP TopLow Wide Widen)
as(Y& (Live&_) &Bounds&Look&RC&Ix&Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+destruct(Cache before Seen)as(top&Ptr&Ready&_).
destruct(Yh39 before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)Ptr Before)as(TopLow&Widen).
destruct(Yh36 before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Ptr
(Yh2d before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before)LL LP TopLow Wide Widen)
as(Y& (Live&Away&Gap) &Bounds&Look&RC&Ix&Early).
destruct Before as(Named&Size&St&Loc&_&Order& (hp0&_&_&_&P&Al&Lim&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp0=top)by(unfold Yo in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,Yh2p before top Y b len ->Y b len \/YZ st b len).
{ intros b len[C|(q&Nq&Rq&S)];[now left|right].
assert(st=q)by(apply(Ya7 before top top st q(YaQ before top st St)(YaQ before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(Ykc input ctxt s0 k sys Yco before D Sys Site)as Eq.

pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
unfold low in Bounds;exists Y;refine(Yh2q input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y(scan_words start pl bo)
D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq)_ _ _ Run _ u h Exit Hu).
*split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
*intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base&_&Str&R).
pose proof(Yha before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
*refine(YFR input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
*rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Cache u Hit)as(h&Hu&Ready&Runtime&top&ps&rs&zs&os&fs&ix&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top&os0&fs0&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yo in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
refine(YFR input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _
(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(Yh37 u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End Q8n.

Module Qpf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qol QhF QbnQ Qw7 Q8n QbNV QbR Qar Qem QY QT Q95 QbG QZ QboB Qy4 QaH Qai Q2b QJ Qcd QBh Qjz QaR Qaq Qas QG Qvo Qkj Qad Qa5 Qae QcL.
Open Scope N_scope.
Import alignment.

Import Parameters.

 
Definition Yg3 {F}(s:state 64 F)ws bs pl msg(X:word 64->N->Prop)item:=
w2n pl+64<=w2n ws/\Ycd s ws bs/\
Yan s ws 32(Yx item) /\Yau item=32/\
w2n ws+40<=w2n(Yx item) /\(exists h,YaB s h item) /\
Ykl pl bs msg item/\forall b len,YdG msg item b len ->X b len.

Lemma Yh3B {F}(s t:state 64 F)ws bs pl msg X item:
88<=w2n pl ->memaddrs t=memaddrs s ->be t=be s ->
Yb8 X s t ->(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
Yg3 s ws bs pl msg X item ->Yg3 t ws bs pl msg X item.
Proof.
intros Low Dom Byte Keep Early(PW&Placed& (D&Slot) &Size&Older& (h&L&W&Wide&Live) &Loc&High).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&bound&kinds&live&child&At&End&_).
unfold Yj in Slot;rewrite Slot in At;injection At as<-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(Yrg s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold Yj;rewrite Early;[exact Slot|rewrite Yq by(pose proof(w2n_lt bs);lia);lia|rewrite Yq by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _(conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(YfF s t h h _ _ _(table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C;destruct(Loc b len J)as[(P&E)|A].
+unfold YB in C;apply Early;lia.
+exact(Keep b len a(High b len(conj J A))C).
Qed.

Lemma YWE {F}(s:state 64 F)ws bs pl msg X item(top:word 64):
Yg3 s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
w2n bs<=w2n top ->(forall b len,X b len ->w2n b+len<=w2n top) ->
YbU s top ws item.
Proof.
intros(_&_&Slot&Size&Older& (h&L&W&Wide&Min&Ak&An&Ao&End&Shape) &Loc&High)Name Fit Bound.
refine(conj Name(conj Slot(conj Size(conj Older(conj L(conj W(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj _ Shape)))))))))))).
set(a:=table_arrays_at item).
assert(J:YZ item(array_order a)((YcZ a+1)*8))by(right;right;right;auto).
destruct(Loc _ _ J)as[(_&E)|A];[exact(N.le_trans _ _ _ E Fit)|exact(Bound _ _(High _ _(conj J A)))].
Qed.

Import SourceSemantics.

Lemma Yh3C {F}(s t:state 64 F)ws bs pl msg tx buf arr owns X item:
w2n bs<=w2n arr+128 ->88<=w2n pl ->
memaddrs t=memaddrs s ->be t=be s ->Yb8 X s t ->
Ydm s bs tx buf arr msg owns X ->
Yg3 s ws bs pl msg X item ->Yg3 t ws bs pl msg X item.
Proof.
intros A L D B Keep(_&_&Prefix&_).
refine(Yh3B s t ws bs pl msg X item L D B Keep _).
intros a Start End;apply(Keep _ _ a Prefix);unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Lemma Yh3D {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X item h:
YkA s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
Yg3 s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
Yo s h ->YbU s h ws item.
Proof.
intros((Runtime&top&ps&rs&zs&os&fs&ix&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&
(_& (origin&registry&regions& ((_&XS&_) &_) &_) &_) &_) &_)Data Name H.
assert(top=h)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
destruct Runtime as(h0&_&_&_&P&_&_&Bt&Tf&Fm&Mf&Fh&_).
assert(h0=h)by(unfold Yo in P,H;rewrite H in P;now injection P);subst h0.
refine(YWE s ws bs pl msg X item h Data Name ltac:(lia)_).
intros b len I;exact(proj1(proj2(proj2(XS b len I)))).
Qed.




Theorem Yh3E {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YkA s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Yg3 s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall p k,YdG msg item p k ->
(forall b len,Yvi s sources b len ->YU b len p k) /\
forall h ix,Yo s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s h ix ->forall b len,YZ ix b len ->YU b len p k) ->
((exists p k,YdG msg item p k) ->
Y7 s bs tx msg fence first(YdG msg item) /\
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>Ylu X s dir packet h ps rs zs/\
forall p k,YdG msg item p k ->Ycw ps rs zs p k)) ->
Yh38 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Loop Data Name Gap More.
pose proof Data as(PW&_&_&_&_&_&Loc&High).
exists ws,item;destruct(classic(exists p k,YdG msg item p k))as[SomeHigh|NoneHigh].
- destruct(More SomeHigh)as(Rt&Runtime&h&ps&rs&zs&os&fs&ix&H&D&Bl&Tr&G&Strong&Sep&Index&Width&Lo&R&Apart&Scratch&Safe&Floor&Bd&Regions& (Heat&Reg&Protect) &Last).
right;split;[exists h;exact(conj H(Yh3D s ws bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X item h Loop Data Name H))|].
refine(conj Loc(conj Rt(conj Gap(conj Runtime _)))).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Reg|]]|exact Last].
intros p k J;destruct(Loc p k J)as[(_&E)|A];[now left|right].
exact(conj(High p k(conj J A))(Protect p k(conj J A))).
- left;split;[exact PW|].
refine(YWE s ws bs pl msg(fun _ _=>False)item bs _ Name(N.le_refl _)ltac:(intros b k K0;contradiction)).
destruct Data as(_&Placed&Slot&Width&Older&Live&_).
refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Live(conj Loc _))))))).
intros p k J;apply NoneHigh;exists p,k;exact J.
Qed.

Import Qac.
Lemma YOL {F}(s t:state 64 F)ws bs pl msg X item:
88<=w2n pl ->Yl t=Yl s ->
Yg3 s ws bs pl msg X item ->Yg3 t ws bs pl msg X item.
Proof.
intros Low E;refine(Yh3B s t ws bs pl msg X item Low
(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)_ _).
- intros b len a _ _;exact(f_equal(fun z=>memory z a)E).
- intros a _ _;exact(f_equal(fun z=>memory z a)E).
Qed.
End Qpf.

Module Qboe.
Import QdT.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QaB Qpf Qw7 Qxb Q65 Qarw QeG QT Q95 QU Quz QaN QQ QLb Qab QJ Qac Qfd QN QaZ Qaq QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation get_body:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Section Completed.
Context {F:Type}(en:state 64 F)(addr buf:word 64).
Hypothesis M:mapped en.
Hypothesis Fit:w2n buf+64<=dimword 64.
Definition Yh3F(s t:state 64 F):=
memaddrs t=memaddrs s/\be t=be s/\
forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a.
Definition Yh3G(t:state 64 F)rv:=
exists u last,reached index_body en(YhF true)u/\Ya u(strlit "kb")buf/\
evaluate(YhF true,u)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\clock t=clock last.
Local Definition complete p:=forall s t rv,reached index_body en p s ->
Ya s(strlit "addr")addr ->Ya s(strlit "kb")buf ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->Yh3F s t \/Yh3G t rv.

Local Lemma complete_key p q:YBB p ->falls_through p=true ->complete q ->complete(Seq p q).
Proof.
intros Piece Fall Next s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaD _ _ _ _ _ Fall Run)as(u&Put&Tail).
destruct(YLk s u buf p Piece(proj1 Ms)K Fit Put)as(Loc&Around).
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))
ltac:(unfold Ya;rewrite Loc;exact A)ltac:(unfold Ya;rewrite Loc;exact K)Tail)as[(D&B&Keep)|Done];[left|now right].
destruct(evaluate_invariants _ _ _ _ Put)as(Dom&_&Byte&_).
split;[now rewrite D|split;[now rewrite B|intros a J;rewrite(Keep a J);exact(Around a J)]].
Qed.

Local Lemma complete_lookup retshape args g e:
complete(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yrq true))).
Proof.
intros s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(Yyj(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yl pre=Yl s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(Ye7G _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit&Body)].
- left;pose proof(eq_trans Exit(eq_trans Hit Fr))as E.
exact(conj(f_equal(@memaddrs 64 F)E)(conj(f_equal(@be 64 F)E)(fun z _=>f_equal(fun a=>memory a z)E))).
- right.
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
destruct(Ye7E true index_body en pre last addr buf rv(proj1 M)Visit
ltac:(unfold Ya;rewrite Loc by discriminate;exact A)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Body)
as(g0&mid0&u&z&val0&_&_&_&_&AtU&_&KB&Alloc&Ez&Cz&_).
exists u,z;exact(conj AtU(conj KB(conj Alloc(conj(eq_trans Exit Ez)(eq_trans Cl Cz))))).
Qed.

Theorem Yh3H t rv:
Ya en(strlit "addr")addr ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
Yh3F en t \/Yh3G t rv.
Proof.
intros Addr Key Run.
pose proof(reached_root index_body en)as At.
destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
change(FLOOKUP(globals en)YbA=Some x)in Read;rewrite Key in Read;injection Read as<-.
assert(Ex:Yl t=Yl last)by(rewrite Final;reflexivity).
assert(Cl:clock t=clock last)by(rewrite Final;reflexivity).
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:complete q);
[|destruct(P st last rv Visit ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr])
ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity])Tail)as[(D&B&Keep)|(u&z&Au&Ku&Ev&Ez&Cz)]]end.
- repeat first[solve[apply complete_lookup]|apply complete_key;[unfold YBB;auto 6|reflexivity|]].
- left;rewrite Final;exact(conj D(conj B Keep)).
- right;exists u,z;exact(conj Au(conj Ku(conj Ev(conj(eq_trans Ex Ez)(eq_trans Cl Cz))))).
Qed.
End Completed.

Lemma Ywx {F}(s:state 64 F)ws bs pl msg X(Y:word 64->N->Prop)item:
Yg3 s ws bs pl msg X item ->
(forall b len,YdG msg item b len ->X b len ->Y b len) ->
Yg3 s ws bs pl msg Y item.
Proof.
intros(P&C&S&W&O&R&L&High)Ext.
refine(conj P(conj C(conj S(conj W(conj O(conj R(conj L _))))))).
intros b len J;exact(Ext b len J(High b len J)).
Qed.

Lemma Yh3I {F}(s t:state 64 F)ws bs pl msg X item buf:
88<=w2n pl ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->
Yg3 s ws bs pl msg X item ->Yh3F buf s t ->
Yg3 t ws bs pl msg X item.
Proof.
intros L A B Data(Dom&Byte&Words).
pose proof Data as(_&_&_&_&_&_&_&High).
refine(Ywx t ws bs pl msg(YdG msg item)X item _(fun b len J _=>High b len J)).
refine(Yh3B s t ws bs pl msg _ item L Dom Byte _ _
(Ywx s ws bs pl msg X(YdG msg item)item Data(fun b len J _=>J))).
- intros b len a(_&M0)C;apply Words;right;unfold YB in C;lia.
- intros a _ E;apply Words;left;lia.
Qed.

Theorem Yh3J {F}(en t:state 64 F)ws bs pl msg X item addr buf rv:
mapped en ->88<=w2n pl ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->
Yg3 en ws bs pl msg X item ->
Ya en(strlit "addr")addr ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
(forall u last,reached index_body en(YhF true)u ->Ya u(strlit "kb")buf ->
evaluate(YhF true,u)=(Some(panSem.Return rv),last) ->Yl t=Yl last ->clock t=clock last ->
exists next,Yg3 last ws bs pl msg(YgN en t X)next) ->
exists next,Yg3 t ws bs pl msg(YgN en t X)next.
Proof.
intros M L A B Data Addr Key Run Alloc.
destruct(Yh3H en addr buf M ltac:(pose proof(w2n_lt msg);lia)t rv Addr Key Run)as[Scratch|(u&last&At&K&Ev&E&Cl)].
- exists item;exact(Ywx t ws bs pl msg X _ item(Yh3I en t ws bs pl msg X item buf L A B Data Scratch)
(fun b len _ J=>or_introl J)).
- destruct(Alloc u last At K Ev E Cl)as(next&New);exists next;exact(YOL last t ws bs pl msg _ next L E New).
Qed.
End Qboe.

Module Qbof.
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
Import Qpf Qboe Qac Qkj Qvo.
Open Scope N_scope.

 
Definition Yh3K {F}(mid u:state 64 F)bs pl msg X:=
88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
Yg3 u ws bs pl msg X item.

Lemma Yh3L {F}(mid u:state 64 F)bs pl msg X(Y:word 64->N->Prop):
Yh3K mid u bs pl msg X ->(forall b len,X b len ->Y b len) ->Yh3K mid u bs pl msg Y.
Proof.
intros(L&ws&item&N&D)Ext;split;[exact L|exists ws,item].
exact(conj N(Ywx u ws bs pl msg X Y item D(fun b len _=>Ext b len))).
Qed.

Lemma Yh3M {F}(mid u v:state 64 F)bs pl msg X:
Yl v=Yl u ->Yh3K mid u bs pl msg X ->Yh3K mid v bs pl msg X.
Proof.
intros E(L&ws&item&N&D);split;[exact L|exists ws,item].
exact(conj N(YOL u v ws bs pl msg X item L E D)).
Qed.

Lemma Yh3N {F}(mid u v:state 64 F)bs pl msg tx buf arr owns X:
w2n bs<=w2n arr+128 ->memaddrs v=memaddrs u ->be v=be u ->Yb8 X u v ->
Ydm u bs tx buf arr msg owns X ->
Yh3K mid u bs pl msg X ->Yh3K mid v bs pl msg X.
Proof.
intros A D B W Work(L&ws&item&N&Data);split;[exact L|exists ws,item].
exact(conj N(Yh3C u v ws bs pl msg tx buf arr owns X item A L D B W Work Data)).
Qed.
End Qbof.

Module Qbog.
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
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU Qb68 Q1x.

Import Qb7Q QiC QSE Qb5y QlS Qoh QaI Qas Qaz Qcr Qf3 QaA Qbs.

 
Theorem Yh3O {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret(x:word 64):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YjN s bs bo ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->
YB(YE bs)(w2n bo-w2n(YE bs))x ->memory t x=memory s x.
Proof.
intros owns M Inv Addr Run Env K88 KBo XGap.
pose proof(proj1 Inv)as(h&os&fs&ws&Hh&_&Hlim&_&_&_&_&_&Bs&_&_&_&_&_&_&Bounds).
pose proof(proj2 Inv)as(hp&segments&records&zones&old&fresh&index&Hp&_&OldRows&_&Grp&ReadyC&_).
assert(Eh:hp=h)by(unfold Yo in Hp,Hh;rewrite Hh in Hp;injection Hp as ->;reflexivity).
subst hp.
pose proof(Env h old OldRows(fun r In=>ReadyC r(List.in_or_app _ _ _(or_introl In))(or_introl In)))as Apart.
destruct(Ybl s bs _ _ YaF OldRows ltac:(apply List.in_or_app;right;left;reflexivity))as(pre&q&post&EqO& (Slot&_)).
assert(InOld:List.In q old)by(rewrite EqO;apply List.in_or_app;right;left;reflexivity).
assert(InAll:List.In q(old++fresh))by(apply List.in_or_app;left;exact InOld).
destruct(YoQ s t bs(Yx q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ready:Ybe en h q).
{ destruct(proj1 Grp q InAll)as((LowQ&WidthQ&WideQ&ContentQ) &_).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(Yly s en h h(Yx q)(Yau q)(table_stride q)(table_lanes q)(table_arrays_at q)ContentQ(N.le_refl _)WidthQ eq_refl).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cellQ _ _;change(memory(Yl en)cellQ=memory s cellQ);now rewrite Entry. }
assert(He:Yo en h)by(change(Yo(Yl en)h);rewrite Entry;exact Hh).
assert(OwnBo:owns bo 72)
by(left;left;left;unfold Ybq,journal_output_regions,YKd;right;right;right;left;left;right;left;split;reflexivity).
destruct(Bounds bo 72 OwnBo)as(_&_&BoHp).
pose proof(proj1(Yfg _ q)(Apart q InOld)_ _(conj eq_refl eq_refl))as Outside.
change(memory(Yl t)x=memory s x);rewrite Exit;change(memory fin x=memory s x).
rewrite(Ykj en fin h q key(n2w 1)rv Ready He Hlim Me T K V Body(YE bs)(w2n bo-w2n(YE bs))x K88 ltac:(lia)ltac:(lia)Outside XGap).
change(memory(Yl en)x=memory s x);now rewrite Entry.
Qed.
End Qbog.

Module Qboh.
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
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QCS Q42 Qb2 QdA.
Local Abbreviation setter:= (Yh guestFn_htab_set).

Import QRS Qb61 QsX QgE Q42 Qaz Qio Qa5 Qas.

 
Theorem Yh3P {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)br dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Ye0 s bs arr ->owns arr 128 ->w2n(YE bs)<=w2n arr+128 ->
mapped s ->
Y7 s bs tx msg fence first owns ->Yys s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaF]) ->Yj s bs(record_offset br)=Word dst ->
YeoZ s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Y7 t bs tx msg fence first owns/\
(forall b len x,owns b len ->YB b len x ->memory t x=memory s x) /\Ye0 t bs arr.
Proof.
intros BsO TxO FenceO R0 ArrO KeyArr M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
(h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin D Operand ArgD Key Val Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybl s bs _ _ br Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
destruct(YeHs s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya7 s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybe s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(Yeoa s hp tx br owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit&Q).
destruct(YeIX s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YBU s t ret M Run)as Gl.
assert(BindPost:List.Forall2(YaR t bs)(block_rows++[YaF])(pre++YdA target arrays::post)).
{ apply(YTY t bs _ pre target post arrays);rewrite<-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsO|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(SepOld:forall m,List.In m old ->forall c k,YZ m c k ->
YU(YE bs)(Yc6(YE bs)arr)c k).
{ intros m Im c k Seg.
destruct(YeyE s s bs _ old os(fun _ _=>eq_refl)Block CatalogB m Im)as(i&Ii&Ai).
assert(Gm:Ybe s hp m).
{ assert(Im3:List.In m(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;left;exact Im).
exact(proj1(proj1 Gr m Im3)). }
assert(Emi:m=i).
{ apply(Ya7 s hp hp m i Gm(YaQ s hp i(Strong i(in_or_app _ _ _(or_introl Ii))(or_introl Ii))));exact(eq_sym Ai). }
subst i;exact(R0 hp os CatalogB(fun r Ir=>Strong r(in_or_app _ _ _(or_introl Ir))(or_introl Ir))m Ii c k Seg). }
assert(InT:List.In target old)by(rewrite Old;apply in_elt).
destruct(Bounds arr 128 ArrO)as(_&_&ArrHp).
assert(RowsT:Ye0 t bs arr).
{ intros hp' xs BindT ReadyT q Inq c k Seg.
destruct(YeyE t t bs _ xs _(fun _ _=>eq_refl)BindT BindPost q Inq)as(m&Im&Am).
assert(Im2:List.In m(pre++YdA target arrays::tail)).
{ apply in_app_or in Im as[Ip|[Ew|Ip]];apply in_or_app;[left;exact Ip|right;left;exact Ew|right;right;unfold tail;apply in_or_app;left;exact Ip]. }
assert(Eqm:q=m).
{ apply(Ya7 t hp' top q m(YaQ t hp' q(ReadyT q Inq))(proj1(proj1 Group m Im2)));exact(eq_sym Am). }
subst q.
apply in_app_or in Im as[Ip|[Ew|Ip]].
- exact(SepOld m ltac:(rewrite Old;apply in_or_app;left;exact Ip)c k Seg).
- subst m;destruct Origin as[SameA|Above].
+rewrite SameA in Seg;exact(SepOld target InT c k Seg).
+pose proof(proj1(proj1 Group _ ltac:(apply in_elt)))as RN.
destruct RN as(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as((Rn&Ro&_) &Rk&KN&_).
unfold YZ,YJQ,YtE in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
*apply(SepOld target InT);left;split;reflexivity.
*unfold YU,Yc6;change(table_arrays_at(YdA target arrays))with arrays in*.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|exact Above].
*unfold YU,Yc6;change(table_arrays_at(YdA target arrays))with arrays in*.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|].
apply N.le_trans with(w2n(array_keys arrays));[exact Above|].
change(table_arrays_at(YdA target arrays))with arrays in KN,Ro;lia.
*unfold YU,Yc6;change(table_arrays_at(YdA target arrays))with arrays in*.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|].
apply N.le_trans with(w2n(array_keys arrays));[exact Above|].
change(table_arrays_at(YdA target arrays))with arrays in KN,Ro;lia.
- exact(SepOld m ltac:(rewrite Old;apply in_or_app;right;right;exact Ip)c k Seg). }
split;[|exact(conj W RowsT)].
exists top,(pre++YdA target arrays::post),fresh,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(YTY t bs _ pre target post arrays);rewrite<-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsO|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxO|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceO|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:((pre++YdA target arrays::post)++fresh)++warm=pre++YdA target arrays::tail)by(unfold tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qboh.

Module Qboi.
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
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU.

Import Qb7L QRS Qboh QsX Qaz Qcr Qf3 QaA Qbs.

 
Theorem Yh3Q {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value ret:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ye0 s bs arr ->w2n(YE bs)<=w2n arr+128 ->mapped s ->
Y7 s bs tx msg fence first owns ->Yys s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhY s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Y7 t bs tx msg fence first owns/\
(forall b len x,owns b len ->YB b len x ->memory t x=memory s x) /\Ye0 t bs arr.
Proof.
intros owns R0 KeyArr M Gr Cat Bin Tin Sz D S Row T K V Run.
refine(Yh3P s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br dst key value ret owns _ _ _ R0 _ KeyArr M Gr Cat Bin D _ T K V Run).
- left;left;left;left;auto.
- left;left;right;auto.
- left;right;auto.
- left;left;left;unfold Ybq,journal_output_regions,YKd;right;right;right;left;left;right;right;split;reflexivity.
- right;exists tr,src;auto.
Qed.

Theorem Yh3R {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->
Ye0 s bs arr ->w2n(YE bs)<=w2n arr+128 ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\Ye0 t bs arr.
Proof.
intros owns M Inv Addr Aw Indexed R0 KeyArr Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoQ s t bs(Yx q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(Yrx s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaF)=Word(Yx q))by(change(Yj(Yl en)bs 72=Word(Yx q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:YhY en aw addr)by(change(YhY(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(YerC en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF spec _ aw addr(n2w 1)rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(YZQ en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime&Cat).
destruct(Yh3Q en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF spec _ aw addr(n2w 1)rv(YpE s en bs _ Entry R0)KeyArr Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_&Words&RowsF).
split;[exact(Yrx fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
split;[intros b len a O Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell)|].
exact(YpE fin t bs _ Exit RowsF).
Qed.
End Qboi.

Module Qboj.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty QfH Qb3K Q1x Qb9 QaQ QU QY QZ QbQ Qbt.

Import Qb7P QRS Qb61 QsX QlS Qbj Qaz.

 
Theorem Yh3S input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Ye0 en bs arr ->Ye0 last bs arr.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time R0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&Bg&Tg&Br&Tr&Warm&Gr&ND&Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
pose proof(proj2 Inv)as(h2&parts&records&zones&old&fresh&index&H2&_&OldRows&_&_&Strong&_).
assert(Eh:h2=hp)by(unfold Yo in H2,Hp;rewrite Hp in H2;injection H2 as ->;reflexivity).
subst h2.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybq;right;right;right;right;right;auto. }
assert(SegLo:forall m,List.In m((os++fs)++ws) ->forall c kl,YZ m c kl ->w2n bs+80<=w2n c/\w2n c+kl<=w2n hp).
{ intros m Im c kl Seg.
destruct(proj1 Gr m Im)as((V&Wd&Wide&Live) &Apart).
destruct(YcA en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb&Min&End).
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold YU in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
lia. }
assert(BlockT:List.Forall2(YaR last bs)(block_rows++[YaF])os).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|]|exact Br].
- intros row Ir;apply in_app_or in Ir as[Ir|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Ir)|reflexivity].
- intros x Cx;apply Old;unfold YB in Cx;unfold lo in*;lia. }
intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(YeyE last last bs _ items os(fun _ _=>eq_refl)BindT BlockT q Inq)as(m&Im&Am).
assert(ImAll:List.In m((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Im).
assert(Rm:Ybe last hp m).
{ destruct(proj1 Gr m ImAll)as((LowQ&WidthQ&WideQ&ContentQ) &_).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(Yly en last hp hp(Yx m)(Yau m)(table_stride m)(table_lanes m)(table_arrays_at m)ContentQ(N.le_refl _)WidthQ eq_refl Dom Byte).
intros b0 n0 cellQ SegQ CellQ;destruct(SegLo m ImAll b0 n0 SegQ)as(SLo&SHi).
unfold YB in CellQ;apply Old;unfold lo in*;lia. }
assert(Eqm:q=m).
{ apply(Ya7 last hp' hp q m(YaQ last hp' q(ReadyT q Inq))Rm);exact(eq_sym Am). }
subst q.
destruct(YeyE en en bs _ os old(fun _ _=>eq_refl)Br OldRows m Im)as(i&Ii&Ai).
assert(Emi:m=i).
{ apply(Ya7 en hp hp m i(proj1(proj1 Gr m ImAll))(YaQ en hp i(Strong i(in_or_app _ _ _(or_introl Ii))(or_introl Ii))));exact(eq_sym Ai). }
subst i;exact(R0 hp old OldRows(fun r Ir=>Strong r(in_or_app _ _ _(or_introl Ir))(or_introl Ir))m Ii c kl Seg).
Qed.
End Qboj.

Module Qbok.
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
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU Qb7L QiL Qcw.
Import SourceSemantics Parameters.
Import Qb3N Qb7M QTt QdE QbV QcB Qan Qaj QfH Qb66 Qb7O Qb7L Qb3L QYf QiL Qb7P Qb7Q Q1x.

Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd Qd2 QaH Qdp QG Qc6 QdS QeK QcC Qek Qau Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl QfZ Qeb Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0 QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaI Qar QbG Qsd Qsr Qty QfH Qb3K Q1x Qbj Qb9 QaQ QU QY QZ QbQ Qbt QbKQ Qb7P Qbog Qboi Qboj QsX Qaz Qcr Qf3 QaA Qbs.

 
Theorem Yh3T input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall x:word 64,lo<=w2n x ->w2n x+8<=w2n bo ->memory last x=memory en x.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time x Lo Hx.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&Bg&Tg&Br&Tr&Warm&Gr&ND&Bounds).
assert(OwnBo:owns bo 72)
by(left;left;left;unfold Ybq,journal_output_regions,YKd;right;right;right;left;left;right;left;split;reflexivity).
destruct(Bounds bo 72 OwnBo)as(_&_&BoHp).
apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi ltac:(lia)Nib);unfold lo in*;try assumption;lia.
Qed.

 
Theorem Yh3U input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ye0 s bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->
Ye0 t bs arr/\forall x:word 64,YB(YE bs)(w2n bo-w2n(YE bs))x ->lo<=w2n x ->memory t x=memory s x.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut R0 K88 KBo BoArr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Yph block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[exact(YpE s t bs _ Eq R0)|intros x _ _;exact(f_equal(fun z=>memory z x)Eq)].
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yrx s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YhY en aw addr)by(change(YhY(Yl en)aw addr);rewrite Entry;exact Row).
pose proof(YpE s en bs _ Entry R0)as Ren.
assert(KeyArr:w2n(YE bs)<=w2n arr+128)by lia.
destruct(Yh3R en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Ren KeyArr Exec)as(Tf&_&RowsF).
pose proof(Yey9 en bs bo arr ltac:(lia)BoArr Ren)as Env.
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Ylf input ctxt s0 k out before _ D Root To),<-(Ylf input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(Yrx fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(YpE fin before bs _ Next RowsF)as Rb.
pose proof(Yh3S input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia)Rb)as RowsL.
split;[exact(YpE last t bs _ Exit RowsL)|].
intros x XGap Lo.
assert(XBo:w2n x+8<=w2n bo)by(unfold YB in XGap;lia).
change(memory(Yl t)x=memory s x);rewrite Exit;change(memory last x=memory s x).
rewrite(Yh3T input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia)x Lo XBo).
change(memory(Yl before)x=memory s x);rewrite Next;change(memory fin x=memory s x).
rewrite(Yh3O en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv x Me Te In Exec Env K88 KBo XGap).
change(memory(Yl en)x=memory s x);now rewrite Entry.
Qed.
End Qbok.

Module Qbol.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qbj Qbt Qau9 Qxb QG Q1x QZ Qac Qab Qd5 Qn6 QfH Qah QRc.
Local Abbreviation allocation:=(YhF false).
Import Qass Qdf Qje Qty Qh5 Qau9 Qb7C QYV QkI QdV QPU QlS QA2 Qhv Qfi Qem QiC Qaty.

Import Qb7D Qcj QsX Qaz.

 
Lemma rows_transfer_same_old {F}(s t:state 64 F)hp top bs arr old:
List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR t bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s hp r) ->(forall r,List.In r old ->YaB t top r) ->
Ye0 s bs arr ->Ye0 t bs arr.
Proof.
intros Bs Bt Rs Rt R0 hp' items BindT ReadyT.
assert(E:items=old)by exact(YuE t hp' top bs _ items old BindT Bt ReadyT Rt).
subst items;exact(R0 hp old Bs Rs).
Qed.

 
Theorem Yh3V {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
Tables s ->Yby s msg ->Ye0 s bs arr ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t/\Ye0 t bs arr.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint R0 Run.
destruct(Yf0C initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Disjoint Run)as(Final&MsgWords&WarmWords).
destruct Init as(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as<-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=Yeo s hp dir parts records zones).
set(pinned:=fun b k=>YL8 bs tx(old++fresh)b k \/pieces b k \/(b=packet/\k=bytes)).
assert(PacketRange:88<=w2n packet/\24<=bytes/\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,Yum pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(r&I&S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L&W&Wide&Live);exact(YcA s hp _ _ _ _ Live L Wide b k S).
- exact(Ync s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:Yav(Yum pinned buf)index).
{ intros b k q m[[A|[P|(-> & ->)]]|S]Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov&Rows&Lists).
exact(YBW s hp dir parts records zones q m(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(YeDf initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(more:=Yv2 parts hp top).
assert(Shape:more=parts \/(more=Ypf parts hp top/\w2n hp+24<=w2n top))
by(unfold more,Yv2;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> &_)];[exact P|left;exact P]).
assert(Ret:forall b k,Ycw parts records zones b k ->Ycw more records zones b k).
{ intros b k((p&n0&P&L&U) &Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(Dt:YcM t top dir more records zones).
{ refine(Ypj s t hp top dir parts more records zones Dir(path_mapped _ _ _ _ M Root)Dom Byte Ptr(proj1 Span)Shape
(Yap _ _(proj1 fill_preserves_account_directory)(allocation,s)C(proj2 fill_preserves_account_directory)_ _ Run)_).
intros b k P a Cell;apply(Words b k a(or_intror(or_introl P))Cell).
destruct Regions as(_&_&_& (Cov&Rows&Lists) &_).
pose proof(YBW s hp dir parts records zones buf 64(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
unfold YU in*;unfold YB in Cell;lia. }
assert(OwnBuf:Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a(or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg)))))Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold YB in Cell;[right|left];lia. }
assert(Fb:forall a,YB bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a(or_introl(or_introl(conj eq_refl eq_refl))));unfold YB in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,YB tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))Cell);unfold YB in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->Ybe s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
assert(HeatT:YAC t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+destruct(WarmReady r I)as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yly s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+intros b k Seg;apply Ret;exact(Yeb3 s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
assert(BlT:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t top r).
{ intros r I;assert(I2:List.In r(old++fresh))by(apply in_or_app;left;exact I).
destruct(Strong r I2(or_introl I))as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I2)). }
pose proof(rows_transfer_same_old s t hp top bs arr old Bl BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Final|exists top,more,records,zones,old,fresh,(YdA index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k(or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- exact(YkD s t hp top _ _ G(proj1 Span)Dom Byte(fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:YaB s hp r).
{ apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Ft;unfold YB;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(Yap _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m(or_introl(or_introl O))Seg).
- intros b k q m O Seg;exact(Kept b k q m(or_intror O)Seg).
- exact(YYD s t hp top dir parts records zones index(YdA index arrays)Dir Safe New eq_refl Origin).
- destruct Regions as(B&T&X&S&K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(Ret _ _ Packet)HeatT).
Qed.
End Qbol.

Module Qbom.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qbd QboM QRS Qar Qem QY QT QU QbG Qcl QCS QQ Qbs Qjz Qaq QaQ QaW.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Local Abbreviation setter:= (Yh guestFn_htab_set).
 
Theorem Yh3W {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop)(fence0:word 64)(len0:N):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
YdN s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>Ycw parts records zones fence0 len0) ->
List.In br(block_rows++[YaF]) ->Yj s bs(record_offset br)=Word dst ->
YeoZ s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YdN t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>Ycw parts records zones fence0 len0) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M(Rt&hp&parts&records&zones&old&fresh&index&
H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions&
(Heat&Slab) &Last)Bin D Q Tk K V Run.
destruct(Yh2Y s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns
(fun p k=>p=fence0/\k=len0)(fun _=>True)Cover M ltac:(split;[exact Rt|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);
split;[split;[exact Heat|split;[intros p k(-> & ->);exact Slab|intros;exact I]]|exact Last])Bin D Q Tk K V Run)as((Final&h&ps&rs&zs&os&fs&ix&P&Cat&B&T&Gr&St&Sp&N&W&Lo&R&Ap&Sc&Sa&Fl&Bd&Reg& (Heat0&Shield&_) &End) &Keep).
- split;[split;[exact Final|exists h,ps,rs,zs,os,fs,ix]|exact Keep].
do 17(split;[assumption|]).
exact(conj(conj Heat0(Shield fence0 len0(conj eq_refl eq_refl)))End).
Qed.

Theorem Yh3X {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret(fence0:word 64)(len0:N):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
YdN s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>Ycw parts records zones fence0 len0) ->
List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhY s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YdN t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>Ycw parts records zones fence0 len0).
Proof.
intros owns M Init Bin Tin Sz D S Row Tk K V Run.
refine(proj1(Yh3W s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns fence0 len0(fun _ _ H=>H)M Init Bin D _ Tk K V Run)).
right;exists tr,src;auto.
Qed.
End Qbom.

Module Qbon.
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
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QeH Qb3g Qty Qb3h QiC Qb3i Qjz.

Import QtW Qkj Qb3H QRS QdA.

 
Theorem Yh3Y {F}(b s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(sources:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let ext:=fun(b0:word 64)(n0:N)=>owns b0 n0 \/sources b0 n0 in
mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
Y7 s bs tx msg fence first ext ->Yb8(sources)b s ->
List.In br(block_rows++[YaF]) ->Yj s bs(record_offset br)=Word dst ->
YeoZ s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Y7 t bs tx msg fence first ext/\Yb8(sources)b t.
Proof.
intros owns ext M Init Ext Kb Bin D Q Tk K V Run.
assert(Q2:YeoZ s tx br ext key).
{ destruct Q as[(Fit&Cov)|R];[left;split;[exact Fit|intros a W;destruct(Cov a W)as(b0&n0&O&C);exists b0,n0;exact(conj(or_introl O)C)]|right;exact R]. }
destruct(YerA true s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret ext
(fun b0 n0 H=>or_introl H)M(conj Ext(proj2 Init))Bin D Q2 Tk K V Run)as((Rt&_) &Keep).
split;[exact Rt|].
intros b0 n0 a S C;rewrite(Keep b0 n0 a(or_intror S)C);exact(Kb b0 n0 a S C).
Qed.
End Qbon.

Module Qboo.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qauq Qfk QaY QaL Qbv Qi1 Qar Qbp QcW QbG QaA Qtc QbR QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.


Import Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QYf Qjz Qem.

 
Lemma Yh3Z {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fence0:word 64)(len0:N):
Yl t=Yl s ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>Ycw parts records zones fence0 len0) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>Ycw parts records zones fence0 len0).
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &SlabE) &IX)].
assert(Move:forall h reg rs,YcY s h reg rs ->YcY t h reg rs).
{ intros h reg rs G;eapply YkD;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YAC _ _ _ _ _ _) /\ _=>split;[|exact SlabE]end.
all:try match goal with|- _/\ YAC _ _ _ _ _ _=>
split;[exact Packet|eapply Yeb4;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(Yt1 s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
Qed.
End Qboo.

Module Qbop.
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
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU.

Import Qb7L Qboh QsX Qaz Qcr Qf3 QaA Qbs.

 

Import Qboi Qbom Qbon Qboo QKw Qjz Qem QtW Qkj QRS.

 
Theorem Yh3a {F}(s t b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret(fence0:word 64)(len0:N)(sources:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let ext:=fun(b1:word 64)(k:N)=>owns b1 k \/sources b1 k in
mapped s ->YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>Ycw parts records zones fence0 len0) ->
Y7 s bs tx msg fence first ext ->Yb8(sources)b0 s ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>Ycw parts records zones fence0 len0) /\
Y7 t bs tx msg fence first ext/\Yb8(sources)b0 t.
Proof.
intros owns ext M SlabS ExtS Kb Addr Aw Indexed Run.
pose proof(Yei s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabS)as Inv.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoQ s t bs(Yx q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaF)=Word(Yx q))by(change(Yj(Yl en)bs 72=Word(Yx q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:YhY en aw addr)by(change(YhY(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(Yh3Z s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry SlabS)as SlabEn.
pose proof(Yei en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabEn)as Ie.
pose proof(YuN s en bs tx msg fence first ext Entry ExtS)as ExtEn.
assert(KbEn:Yb8(sources)b0 en).
{ intros b1 k a Sg C;change(memory(Yl en)a=memory b0 a);rewrite Entry;exact(Kb b1 k a Sg C). }
pose proof(Yh3X en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF spec _ aw addr(n2w 1)rv fence0 len0
Me SlabEn Member InSpec eq_refl D S I T K V Body)as SlabFin.
destruct(Yh3Y b0 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaF _ addr(n2w 1)rv sources
Me Ie ExtEn KbEn Member D ltac:(right;exists spec,aw;split;[exact InSpec|split;[reflexivity|split;[exact S|exact I]]])T K V Body)as(ExtFin&KbFin).
split;[exact(Yh3Z fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit SlabFin)|split].
- exact(YuN fin t bs tx msg fence first ext Exit ExtFin).
- intros b1 k a Sg C;change(memory(Yl t)a=memory b0 a);rewrite Exit;exact(KbFin b1 k a Sg C).
Qed.
End Qbop.

Module Qboq.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QeH Qty QRc Qd5 QlS QbG QcJ QiC.
Definition registered_by_mode {F}(warm:bool)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:=
(Y7 s bs tx msg fence first owns/\
YTq s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h parts records zones=>if warm then Ycw parts records zones packet bytes/\YAC s h parts records zones msg
else Ycw parts records zones packet bytes)).
Import Qb3H Qjz Qem.

 
Theorem Yh3b {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(bytes:N)msg fence first hp top lo(owns:word 64->N->Prop)(fence0:word 64)(len0:N):
owns(n2w 88)(w2n bs+80-88) ->
mapped s ->YdN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>Ycw parts records zones fence0 len0) ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>Ycw parts records zones fence0 len0).
Proof.
intros OldPrefix M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Extra&IX)H Stop Al Span Lbs Lfloor Lindex G Dom Byte Keep.
unfold Yo in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Yzg s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg[L U];destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Away).
destruct(YcA s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Away _ _ _ _ OldPrefix Seg);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
apply Keep;destruct Away;lia. }
assert(BoEq:old=os0).
{ apply(Yhp s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yhp s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YB b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Keep;lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
assert(Dt:YcM t top dir parts records zones).
{ eapply(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a[L U];pose proof(YuU s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b k Piece).
destruct(Ync s hp dir parts records zones Dir b k Piece)as(_&_&End);apply Keep;lia. }
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t top index).
{ apply(Move index Ready);intros b k a S[L U];pose proof(Yda s hp index b k Ready S).
destruct Ready as(Base&W&Wide&Live);pose proof(Yha s hp _ _ _ _ Live Base Wide b k S)as(_&_&End);apply Keep;lia. }
assert(ExtraT:(Ycw parts records zones packet bytes/\YAC t top parts records zones msg) /\
Ycw parts records zones fence0 len0).
{ destruct Extra as((Packet&Heat) &SlabE);split;[split;[exact Packet|]|exact SlabE].
split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(Yeb3 s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yly s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YkD;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YB;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.

Qed.
End Qboq.

Module Qbor.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qb3M.
Example witness_registration_names:forallb(fun key=>forallb(Qah.entry_ok key Yqs)(functions guestAst) &&
keeps_key key Yqs after_block_read&&keeps_key key Yqs(Yh guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb3N Qboq Qjz Qem.

 
Theorem Yh3c body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(bytes:N)nib rv(owns:word 64->N->Prop)(fence0:word 64)(len0:N):
(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YdN en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>Ycw parts records zones fence0 len0) ->
evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YdN last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>Ycw parts records zones fence0 len0).
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YDq en last x rv C);[|exact Run].
apply(YDG input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(Yho body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygd en).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity)_ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yh3b en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns fence0 len0 Prefix(path_mapped _ _ _ _ M At)Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g Yqs body=true)by(destruct Kind as[->| ->];assumption).
exact(Yap _ _ G(body,en)C K _ _ Run).
Qed.
End Qbor.

Module Qbos.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qb3M.
Example witness_registration_names:forallb(fun key=>forallb(Qah.entry_ok key Yqs)(functions guestAst) &&
keeps_key key Yqs after_block_read&&keeps_key key Yqs(Yh guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_witness_mode(warm:bool)body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(bytes:N)nib rv(owns:word 64->N->Prop):
(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
registered_by_mode warm en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_by_mode warm last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YDq en last x rv C);[|exact Run].
apply(YDG input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(Yho body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygd en).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity)_ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yeq1 warm en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns Prefix(path_mapped _ _ _ _ M At)Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g Yqs body=true)by(destruct Kind as[->| ->];assumption).
exact(Yap _ _ G(body,en)C K _ _ Run).
Qed.

Import Qb3N QtW Qkj.

 
Theorem Yh3d input ctxt s0 k en last lower nib rv(hp bs arr:word 64)(floor:N)(b0:state 64 HostMemory.HostMemory)(sources:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yo en hp ->w2n hp<=w2n Yz ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
(forall b len,sources b len ->lo<=w2n b/\w2n b+len<=w2n hp) ->
Yb8(sources)b0 en ->Yb8(sources)b0 last.
Proof.
intros D start At Nib lo L F I U P Hp Hi Run Time Inside Kb.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
intros b len x S(Lo&Up);destruct(Inside b len S)as(Lb&Ub).
rewrite<-(Kb b len x S(conj Lo Up)).
apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi ltac:(lia)Nib);unfold lo in*;try assumption;lia.
Qed.
End Qbos.

Module Qbot.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qb3M.
Example witness_registration_names:forallb(fun key=>forallb(Qah.entry_ok key Yqs)(functions guestAst) &&
keeps_key key Yqs after_block_read&&keeps_key key Yqs(Yh guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb3N Qboq Qjz Qem.

Import Qbor Qbos QtW Qkj Qad.

 
Theorem Yh3e input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop)
(b0:state 64 HostMemory.HostMemory)(hp:word 64):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let ext:=fun(b1:word 64)(m:N)=>owns b1 m \/sources b1 m in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YdN en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>Ycw parts records zones fence0 len0) ->
Y7 en bs tx msg fence first ext ->Yb8(sources)b0 en ->
Yo en hp ->w2n hp<=w2n Yz ->
(forall b1 m,sources b1 m ->lo<=w2n b1/\w2n b1+m<=w2n hp) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YdN last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>Ycw parts records zones fence0 len0) /\
Y7 last bs tx msg fence first ext/\Yb8(sources)b0 last.
Proof.
intros owns ext D start At Nib lo L F I U P SlabEn ExtEn Kb Hp Hi Inside Run Time.
pose proof(Yei en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabEn)as Ie.
pose proof(YeqO input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Ie Run Time)as Ord.
assert(Pre:ext(n2w 88)(w2n bs+80-88))by(left;left;left;left;unfold Ybq;right;right;right;right;right;auto).
pose proof(Yh3c after_block_read input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)nib rv ext fence0 len0
(or_introl eq_refl)Pre D At Nib L F I U P(conj ExtEn(proj2 SlabEn))Run Time)as WS.
split;[exact(conj(proj1 Ord)(proj2 WS))|split;[exact(proj1 WS)|]].
exact(Yh3d input ctxt s0 k en last lower nib rv hp bs arr floor b0 sources D At Nib L F I U P Hp Hi Run Time Inside Kb).
Qed.
End Qbot.

Module Qbou.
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
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU Qb7L QiL Qcw.
Import SourceSemantics Parameters.
Import Qb3N Qb7M QTt QdE QbV QcB Qan Qaj QfH Qb66 Qb7O Qb7L Qb3L QYf QiL Qb7P Qb7Q Q1x.

Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd Qd2 QaH Qdp QG Qc6 QdS QeK QcC Qek Qau Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl QfZ Qeb Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0 QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaI Qar QbG Qsd Qsr Qty QfH Qb3K Q1x Qbj Qb9 QaQ QU QY QZ QbQ Qbt QbKQ Qb7P Qbog Qboi Qboj QsX Qaz Qcr Qf3 QaA Qbs.

 

Import Qbop Qbot Qboo QKw Qjz Qem QtW Qkj Qad QaR.

 
Lemma Yh3f {F}(u v b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns ext:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):
Yl v=Yl u ->
YdN u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>Ycw parts records zones fence0 len0) /\
Y7 u bs tx msg fence first ext/\Yb8(sources)b0 u ->
YdN v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>Ycw parts records zones fence0 len0) /\
Y7 v bs tx msg fence first ext/\Yb8(sources)b0 v.
Proof.
intros E(Sl&Ex&Kb);split;[exact(Yh3Z u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Sl)|split;[exact(YuN u v bs tx msg fence first ext E Ex)|]].
intros b1 m a S C;change(memory(Yl v)a=memory b0 a);rewrite E;exact(Kb b1 m a S C).
Qed.

 
Theorem Yh3g input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret
(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let ext:=fun(b1:word 64)(m:N)=>owns b1 m \/sources b1 m in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>Ycw parts records zones fence0 len0) /\Y7 s bs tx msg fence first ext/\Yb8(sources)b0 s ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->
(forall b1 m,sources b1 m ->lo<=w2n b1) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>Ycw parts records zones fence0 len0) /\Y7 t bs tx msg fence first ext/\Yb8(sources)b0 t.
Proof.
intros owns ext D start Root At Nib lo L F I U P Tri Arg Slot Row SegLo Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Yph block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- exact(Yh3f s t b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Eq Tri).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yh3f s en b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Entry Tri)as(SlE&ExE&KbE).
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YhY en aw addr)by(change(YhY(Yl en)aw addr);rewrite Entry;exact Row).
destruct(Yh3a en fin b0 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv fence0 len0 sources Me SlE ExE KbE In SlotE RowE Exec)as(SlF&ExF&KbF).
pose proof(Yh3f fin before b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Next(conj SlF(conj ExF KbF)))as(SlB&ExB&KbB).
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Ylf input ctxt s0 k out before _ D Root To),<-(Ylf input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof ExB as(hb&_&_&_&Hb&_&Hmax&_&_&_&_&_&_&_&_&_&_&_&_&BoundsB).
assert(Inside:forall b1 m,sources b1 m ->lo<=w2n b1/\w2n b1+m<=w2n hb).
{ intros b1 m S;split;[exact(SegLo b1 m S)|exact(proj2(proj2(BoundsB b1 m(or_intror S))))]. }
destruct(Yh3e input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret fence0 len0 sources b0 hb
D(Yn _ _ _ _ _ _ Root To)Nb L F I U P SlB ExB KbB Hb Hmax Inside RunW ltac:(lia))as(SlL&ExL&KbL).
exact(Yh3f last t b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Exit(conj SlL(conj ExL KbL))).
Qed.
End Qbou.

Module Qbov.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qbj Qbt Qau9 Qxb QG Q1x QZ Qac Qab Qd5 Qn6 QfH Qah QRc.
Local Abbreviation allocation:=(YhF false).
Import Qass Qdf Qje Qty Qh5 Qau9 Qb7C QYV QkI QdV QPU QlS QA2 Qhv Qfi Qem QiC Qaty.

Import Qb7D Qcj QsX Qaz.

 
Lemma rows_transfer_same_old {F}(s t:state 64 F)hp top bs arr old:
List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR t bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s hp r) ->(forall r,List.In r old ->YaB t top r) ->
Ye0 s bs arr ->Ye0 t bs arr.
Proof.
intros Bs Bt Rs Rt R0 hp' items BindT ReadyT.
assert(E:items=old)by exact(YuE t hp' top bs _ items old BindT Bt ReadyT Rt).
subst items;exact(R0 hp old Bs Rs).
Qed.

 
Import Qbol Qjz Qem.

 
Theorem Yh3h {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>YdN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>Ycw parts records zones fence0 len0)in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
Tables s ->Yby s msg ->Ye0 s bs arr ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t/\Ye0 t bs arr.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint R0 Run.
destruct(Yf0C initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(Yei s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ Init)Disjoint Run)as(Final&MsgWords&WarmWords).
destruct Init as(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &SlabE) &IX).
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as<-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=Yeo s hp dir parts records zones).
set(pinned:=fun b k=>YL8 bs tx(old++fresh)b k \/pieces b k \/(b=packet/\k=bytes)).
assert(PacketRange:88<=w2n packet/\24<=bytes/\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,Yum pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(r&I&S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L&W&Wide&Live);exact(YcA s hp _ _ _ _ Live L Wide b k S).
- exact(Ync s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:Yav(Yum pinned buf)index).
{ intros b k q m[[A|[P|(-> & ->)]]|S]Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov&Rows&Lists).
exact(YBW s hp dir parts records zones q m(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(YeDf initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(more:=Yv2 parts hp top).
assert(Shape:more=parts \/(more=Ypf parts hp top/\w2n hp+24<=w2n top))
by(unfold more,Yv2;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> &_)];[exact P|left;exact P]).
assert(Ret:forall b k,Ycw parts records zones b k ->Ycw more records zones b k).
{ intros b k((p&n0&P&L&U) &Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(Dt:YcM t top dir more records zones).
{ refine(Ypj s t hp top dir parts more records zones Dir(path_mapped _ _ _ _ M Root)Dom Byte Ptr(proj1 Span)Shape
(Yap _ _(proj1 fill_preserves_account_directory)(allocation,s)C(proj2 fill_preserves_account_directory)_ _ Run)_).
intros b k P a Cell;apply(Words b k a(or_intror(or_introl P))Cell).
destruct Regions as(_&_&_& (Cov&Rows&Lists) &_).
pose proof(YBW s hp dir parts records zones buf 64(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
unfold YU in*;unfold YB in Cell;lia. }
assert(OwnBuf:Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybq;cbn[Ypi YpU];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a(or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg)))))Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold YB in Cell;[right|left];lia. }
assert(Fb:forall a,YB bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a(or_introl(or_introl(conj eq_refl eq_refl))));unfold YB in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,YB tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))Cell);unfold YB in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->Ybe s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
assert(HeatT:YAC t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+destruct(WarmReady r I)as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yly s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+intros b k Seg;apply Ret;exact(Yeb3 s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
assert(BlT:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t top r).
{ intros r I;assert(I2:List.In r(old++fresh))by(apply in_or_app;left;exact I).
destruct(Strong r I2(or_introl I))as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I2)). }
pose proof(rows_transfer_same_old s t hp top bs arr old Bl BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Final|exists top,more,records,zones,old,fresh,(YdA index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k(or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- exact(YkD s t hp top _ _ G(proj1 Span)Dom Byte(fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:YaB s hp r).
{ apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Ft;unfold YB;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(Yap _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m(or_introl(or_introl O))Seg).
- intros b k q m O Seg;exact(Kept b k q m(or_intror O)Seg).
- exact(YYD s t hp top dir parts records zones index(YdA index arrays)Dir Safe New eq_refl Origin).
- destruct Regions as(B&T&X&S&K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(conj(Ret _ _ Packet)HeatT)(Ret _ _ SlabE)).
Qed.
End Qbov.

Module Qbow.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QGN Qcj QbR QkX Qh5 QBV Qb3H QeH QaR QaA QaI Qar QbG Qsd Qsr Qty Qbj Qbt Qau9 Qxb QG Q1x QZ Qac Qab Qd5 Qn6 QfH Qah QRc.
Local Abbreviation allocation:=(YhF false).
Example allocation_record_names:
(forallb(Qah.entry_ok(strlit "bs")YNa)(functions guestAst)=true/\keeps_key(strlit "bs")YNa allocation=true) /\
(forallb(Qah.entry_ok(strlit "ts")YNa)(functions guestAst)=true/\keeps_key(strlit "ts")YNa allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb7A.

Import Qb7B QRc QtW Qad.

 
Theorem Yh3i {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Yby s msg ->Y7 s bs tx msg fence first(fun b k=>owns b k \/X b k) ->
evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
(forall hp,Yo s hp ->exists top,Yo t top/\w2n hp<=w2n top) ->
Y7 t bs tx msg fence first(fun b k=>owns b k \/X b k).
Proof.
intros owns M Base Root Low Before Hi Align KB Init Sep Ext Run Grow.
destruct(Yf0B initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv
M Base Root Low Before Hi Align KB Init Sep Run)as(Words&Rt&_).
pose proof Ext as(h&os&fs&ws&H&_&_&_&_&_&_&_&BsS&TsS&_).
destruct(Yzg s bs tx msg fence first h _ Ext H)as(old&fresh&warm&Bl&Tr&Wa&Gr&Rec).
destruct(Grow h H)as(top&Ht&Le).
pose proof Rt as(h2&_&_&_&H2&Al2&Max2&_&_&_&_&_&BsT&TsT&_).
unfold Yo in Ht,H2;rewrite Ht in H2;injection H2 as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Rec t top Ht Al2(conj Le Max2));[rewrite BsT,BsS;reflexivity|rewrite TsT,TsS;reflexivity|exact Dom|exact Byte|].
intros a C;apply(Words h old fresh warm H Bl Tr Wa);[|exact C].
split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&A);split;[exact R|intros b k c m O S;exact(A b k c m(or_introl O)S)].
Qed.
End Qbow.
