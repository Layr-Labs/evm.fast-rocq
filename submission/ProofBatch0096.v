From Candidate Require Import ProofBatch0094 ProofBatch0095 ProofBatch0089 ProofBatch0054 ProofBatch0000 ProofBatch0022 ProofBatch0058 ProofBatch0070 ProofBatch0027 ProofBatch0066 ProofBatch0081 ProofBatch0004 ProofBatch0009 ProofBatch0086 ProofBatch0036 ProofBatch0083 ProofBatch0057 ProofBatch0023 ProofBatch0024 ProofBatch0014 ProofBatch0005 ProofBatch0041 ProofBatch0019 ProofBatch0015 ProofBatch0092 ProofBatch0062 ProofBatch0016 ProofBatch0056 ProofBatch0055 ProofBatch0043 ProofBatch0047 ProofBatch0013 ProofBatch0044 ProofBatch0063 ProofBatch0012 ProofBatch0084 ProofBatch0018 ProofBatch0046 ProofBatch0035 ProofBatch0080 ProofBatch0001 ProofBatch0045 ProofBatch0042 ProofBatch0065 ProofBatch0067 ProofBatch0085 ProofBatch0037 ProofBatch0082 ProofBatch0075 ProofBatch0051 ProofBatch0060 ProofBatch0088 ProofBatch0072 ProofBatch0059 ProofBatch0093 ProofBatch0028 ProofBatch0073 ProofBatch0079 ProofBatch0077 ProofBatch0064 ProofBatch0076 ProofBatch0053 ProofBatch0038 ProofBatch0039 ProofBatch0052 ProofBatch0074 ProofBatch0069 ProofBatch0026 ProofBatch0049 ProofBatch0090 ProofBatch0007 ProofBatch0078 ProofBatch0030 ProofBatch0006 ProofBatch0061 ProofBatch0071 ProofBatch0031 ProofBatch0091 ProofBatch0003.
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
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.

Module QUK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbOI Qart QcZM QaIP QPW QaEf QaAU QaZ6 QWK QdtW QaAo Qvg QauI Qas QT Qkw Qpd QU Qkb QXl Qel QsG QeJ QZ Qap QbV QcFX QaE Qgx QbQ QaD QaV QhE QpV QsK QdN Qkl QQ QbS QqM Qab Qao QJ Qac Qag QbA QkZ Q9n QN QG Qy8 Qam QKi Q7S Qact Qby0 Qaw.
Import QaK Qbr.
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
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Yux ev x:=Data x /\Yjt x bs pl rows n bo arr tx log builder msg fence first ev.
Definition Yt7 ev rec a x:=(Ykc s x bs tx msg fence first ev rec a /\Yux ev x) /\Yab x ev /\Y7 x.
Definition YEg(en:S)ev:=exists addr,Ya en(strlit "addr")addr /\
Ywu en(Y8(memory en)ev 168)addr.

Lemma YIR(x en:S)ev rec:
Yl en=Yl x ->Y7 x ->YZn x ev rec ->
Yjt x bs pl rows n bo arr tx log builder msg fence first ev ->
YfD en ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E Ga Sx Root.
assert(Ar:child_arena x rec).
{ destruct Sx as((_ & _ & _ & b & sp & c & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Low & Ord & _) &
(b1 & c1 & t1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto. }
apply(Ynw x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E)).
refine(conj Ga(conj Ar(conj(proj1 Sx)(conj _ Root)))).
destruct Root as(aa & ak & _ & _ & Links);exact Links.
Qed.

Lemma Y4r(x:S)ev ls:
YG ev ->Y7 x ->
Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w ->
YEg(set_locals ls(dec_clock x))ev.
Proof.
intros(Floor & Roof & _)(hp & fp & top & (Hp & _) & _)Addr.
exists(ev+n2w 240)%w;split;[exact Addr|exists hp;split;[exact Hp|right]].
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Y2i(x z:S)ev rec a args p ls rt r:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yt7 ev rec a x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YEg(set_locals ls(dec_clock x))ev ->Yt7 ev rec a z.
Proof.
intros M Fr Gap Clear Before After((Watch & DataX & Root) & Bf & Ga)Enter Body Fl(addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y0x en z ex(proj1 M)Body). }
pose proof(proj1(proj2 Watch))as Sx.
pose proof(YIR x en ev rec eq_refl Ga Sx Root)as Setup.
assert(Supported:YbzR en ev)by(right;right;exists addr;auto).
destruct(YbSk en z ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Setup Supported Body)
as(Arena & _ & _ & _ & Linked).
assert(I:LiveAt ev rec a en).
{ split;[exact(watch_frame s x en _ _ _ _ _ _ _ _ eq_refl Watch)|].
destruct DataX as(R & C);split.
- intros L Input;exact(YFZ x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YAR x en eq_refl)(R L Input)).
- intros w q k Input;exact(YFY x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YAR x en eq_refl)(C w q k Input)). }
destruct(Ylai s bs pl rows n bo arr tx log buf address msg fence first lo en z ev rec a addr rv
Fr Gap(proj1(proj2(proj2 Clear)))M Setup Rel Arg Body Before After I)as(W & D).
refine(conj(conj W(conj D Linked))(conj _ Arena)).
exact(Yd4r en z ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Setup Supported Body Bf).
Qed.

Definition Ye63(start d:S)op:Prop:=
exists f0 h ev rec a site f args x p ls rt val z,
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\
Yh(Yaz op)=Yh f0 /\
reached QG.entry_call start(Yh f0)h /\reached Yz d(Yh f0)h /\
Yl h=Yl s /\
YD s ev /\YG ev /\w2n rec+104<=w2n ev /\
Yel ev rec a /\Yen ev rec a /\cellP s ev rec a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") /\YJ site f args /\
reached(YdN(Yh f0))h site x /\Yt7 ev rec a x /\
QJ.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~YEg(set_locals ls(dec_clock x))ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\~Yt7 ev rec a z.

Lemma YaYx start d op ev root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->Yab s ev ->Y7 s ->mapped s ->Yl d=Yl s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
forall h f0 pre r,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yh(Yaz op)=Yh f0 ->
reached QG.entry_call start(Yh f0)h ->reached Yz d(Yh f0)h ->
Yl h=Yl s ->evaluate(YdN(Yh f0),h)=(r,pre) ->YaU r ->
~YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
Ye63 start d op.
Proof.
intros Before After M0 Buffer Arena M D N X(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live)Init
h f0 pre r Kind Fn Hit LocalHit H Run Flow Bad.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
pose proof(proj1(proj1 X))as(Ev & _).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->Yux ev x ->Yux ev z).
{ intros x z(Heap & Slots & _) (DataX & aa & ak & Linked).
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
apply NNPP;intro None0;apply Bad.
assert(Every:forall u a,YG ev ->w2n u+104<=w2n ev ->Yel ev u a ->
Yen ev u a ->cellP s ev u a(memory s a) ->LiveAt ev u a pre).
{ intros u a Fr Gap Cls Hand Cell.
enough(Yt7 ev u a pre)as((Wa & Da & _) & _)by exact(conj Wa Da).
refine(YcBg s bs tx msg fence first ev u a Fr Gap Cls Hand(Yux ev)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN Yhe _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as(J & Bf & Ga);split.
- destruct(YVc start x z s ev u bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
exact(conj Wa(conj Da Links)).
- exact(proj2(YEE start x z x site' ev u args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymf in Name;cbn in Name;intuition congruence. }
apply NNPP;intro Lost;apply None0.
assert(Cold:f=strlit "warm_address" ->~YEg(set_locals ls(dec_clock x))ev).
{ intros -> Key;apply Lost.
exact(Y2i x z ev u a args p ls rt v(path_mapped _ _ _ _ Mh Visit)Fr Gap Cls Before After I0 Enter Body Good Key). }
assert(Site:f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ intros ->.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yi7 opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0);rewrite <-Fn0 in Visit.
refine(YaQ3 opcode h x site args Op Mh Visit Here _).
destruct(wmark(Ygx opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply(Cold eq_refl);apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(YbkX opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR s h ev rec H Arena(proj1 X)Init)site x args p ls rt Visit Here Mk Enter). }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct Enter as(vs & _ & Found & _).
destruct Fns as[->|Other].
- assert(Fw:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fw Found)as ->.
exact(Y0x(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
- rewrite(proj1 Mx)in Found.
exact(YeS0 _ Other vs p ls rt Found(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
exists f0,h,ev,u,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
- split.
2:{ exact(proj2(rjbL_data s s h ev u(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split;[intros u a Fr Gap Cls Hand Cell;exact(proj1(Every u a Fr Gap Cls Hand Cell))|].
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ change(scratchStart<=w2n ev)in Pf;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Own:YdW s ev(ev+n2w 88)%w).
{ destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(Y4g s root stack ev rec tail l hp _ N X Hp Hi Own High)as(Cls & _ & Cell).
destruct(YDs s root stack ev rec tail l hp N X Hp Hi _ Own High)as(_ & Hand & _).
exact(proj2(Every rec _ Fr Gap Cls Hand Cell)).
Qed.

Lemma Ykm9 start d y op ev root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->Yab s ev ->Y7 s ->mapped s ->Yl d=Yl s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
YdOv start d y op(fun pre e=>~YBW s pre e bs pl rows n bo arr tx log buf address msg fence first lo) ->
Ye63 start d op.
Proof.
intros Before After M0 Buffer Arena M D N X Layout Init Loss.
destruct(Yknx _ _ _ _ _ Loss)as(h & f0 & e & pre & r & Kind & Fn & (Hit & LocalHit) & Entry & E & Run & Flow & Bad).
assert(H:Yl h=Yl s)by(rewrite Entry;exact D).
pose proof(proj1(proj1 X))as(Ev & _).
unfold YD in E;rewrite(f_equal globals D:globals d=globals s)in E.
assert(e=ev)by(unfold YD in Ev;rewrite Ev in E;now injection E);subst e.
exact(YaYx start d op ev root stack rec tail l kb Before After M0 Buffer Arena M D N X Layout Init
h f0 pre r Kind Fn Hit LocalHit H Run Flow Bad).
Qed.
End Loss.
End QUK.

Module QakY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Quw QY Qjc QT QU QZ QQ QbW Qmy Qbf QaG QN Qaq Qar Ql2 QaO Qad Qeu Qbm Qng QaT QeE.
Import QxQ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Lemma YgA2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YbT s tx ->YfO s tx ->Yj s msg 152=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj s msg 32 /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
YbT t tx /\YfO t tx.
Proof.
intros Tables Order(St & Cr)Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_ & Cell) & _);change(Yj s msg 152=Word(Yv r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(Yoy s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YjU s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YR bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold Yj.
apply(W base len _ L Le End(proj1(YeZ _ _)Away base len Own));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L & Le & End).
unfold Yj;apply(W _ _ _ L Le End(proj1(YeZ _ _)Away _ _ Own)).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YJ9 s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(Yhg s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->YfH s tx spec ->YfH t tx spec).
{ intros spec Member(cap & q & P & Slot & Row).
unfold Yo in P,H;rewrite H in P;injection P as <-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(YpT t hp stop q(proj1 Span)).
apply(Yed s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(Ybg s tx tx_rows fresh spec Tx Member)as(p & actual & z & Eq & ((_ & Sc) & _ & _)).
assert(I:List.In actual(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya6 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));congruence).
subst actual;rename I into Iq;clear Eq.
assert(Ne:Yv r<>Yv q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yv(old++fresh))(map Yv siblings)(Yv r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End(proj1(YeZ _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
}
split;[refine(Keep _ _ St)|refine(Keep _ _ Cr)];cbn[tx_rows List.In];auto 10.
Qed.
End QakY.

Module QaeR.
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
Import QZy Qahe QaB QSD QakY Quw Qas QY QT QU QE7 QcK Qap QaI QrT Qkl QyH QQ Qgr Qbq QJ QeR QfY Qac Qag QbA Qbs QaG QN Qaz QaO QcZ Qhz Qeu Qam Qng QajS Q0n.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

Lemma remaining_frame {F}(s t:state 64 F)tx:Yl t=Yl s ->
YfO s tx ->YfO t tx.
Proof.
intros E(A & B);split;[eapply YAf;[| | |exact A]|eapply YAf;[| | |exact B]];
first[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
Qed.

Lemma Yj4O {F}(s t:state 64 F)child tab addr ret bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yaj s child 168 tab ->Yj s msg 152=Word tab ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Ya s(strlit "addr")addr ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj s msg 32 /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
YjB bs pl rows n bo arr tx log buf msg fence first t.
Proof.
intros builder M Ev(D & Slot)Field0(((Rs & Cache & Idx) & Order) & Floor & Links)Addr Rt Run.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Tables:Yak en bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycd s en bs pl rows n bo arr tx log builder msg fence first eq_refl Rs)).
assert(Field:Yj en msg 152=Word tab)by exact Field0.
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
pose proof(Yb9S en fin bs pl rows n bo arr tx log builder msg fence first(YE bs)warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv Tables(Yxr s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl)eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(YcFn en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables(YdD s en _ _ eq_refl Idx)Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
pose proof(Yfic en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables Order Field M eq_refl eq_refl eq_refl SetCall)as Ofin.
destruct(YgA2 en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv
Tables Floor(remaining_frame s en tx eq_refl Links)Field M eq_refl eq_refl eq_refl SetCall)as(Msg32 & High & FloorF & LinksF).
split;[unfold Yj;rewrite(f_equal memory FrT:memory t=memory fin);exact Msg32|].
split;[intros a A;rewrite(f_equal memory FrT:memory t=memory fin);exact(High a A)|].
split.
- split.
+ exact(conj Rt(conj(Yxr fin t _ _ Cf(f_equal(@globals 64 F)FrT)(f_equal(@memaddrs 64 F)FrT)(f_equal(@be 64 F)FrT)(f_equal(@memory 64 F)FrT))(YdD fin t _ _ FrT Ifin))).
+ exact(YaHD fin t bs msg(f_equal(@Yx _)FrT)Ofin).
- split;[apply(Yhg fin t tx FloorF)|exact(remaining_frame fin t tx FrT LinksF)].
intros;unfold Yj;now rewrite(f_equal memory FrT:memory t=memory fin).
Qed.


Lemma Yag0 {F}(x z:state 64 F)ev args p ls rt rv bs pl rows n bo arr tx log buf msg fence first addr:
let builder:=BuilderKeyBuffer buf in
mapped x ->YG ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
Yjt x bs pl rows n bo arr tx log builder msg fence first ev ->
Yjt z bs pl rows n bo arr tx log builder msg fence first ev ->
YjB bs pl rows n bo arr tx log buf msg fence first x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->
Yj z msg 32=Yj x msg 32 /\
(forall a,scratchStart<=w2n a ->memory z a=memory x a) /\
YjB bs pl rows n bo arr tx log buf msg fence first z.
Proof.
intros builder M Fr Ev(aa & ak & _ & _ & E & _) (aa' & ak' & Rt & _)
(Ix & Floor & Links) (vs & _ & Look & _)Body Arg.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
refine(Yj4O en z ev(Y8(memory x)ev 168)addr rv bs pl rows n bo arr tx log buf msg fence first
M Ev _ _ _ Arg Rt Body).
- split;[apply(Yca x ev 168 M Fr);[lia|reflexivity]|exact(Ybo x ev 168)].
- rewrite E;exact(Ybo x msg 152).
- exact(conj(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(conj Floor(remaining_frame x en tx eq_refl Links))).
Qed.
End QaeR.

Module QyJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QauI Qxq QanJ QT Qpd QU QXl Qax Qap Qbu Qgx QQ QjR QWx QEI Qamd Qab ReachKey Qao QJ QN Qy8 Qact.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Definition Yey op:=before_mark YbU(Yh(Yaz op)).
Definition YJN op:=before_mark YbU(YnY op).
Definition YfhS(op:N):N:=if op=?242 then 244 else 250.
Lemma YaVF op:(op=241 \/op=242) ->
nsuffix 8(Yey op)=Some(YJN op) /\
donly wcall wcx 8(Yey op)=true /\
scanned_to(Ygx op)8(Yey op)false=true /\
rrk_check(wmark(Ygx op))(wax(YfhS op))(fun _=>true)(fun _=>true)(Ygx op)(YJN op)=true /\
excludes_site(YcEF op)wcx(Yey op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Lemma Ya4C {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->YG ev ->
YfD e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(Yey op)e site x ->YJ site(strlit "warm_address")args ->
wmark(Ygx op)site=true ->QJ.entry_call x(strlit "warm_address")args p ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Mk Enter.
destruct(YaVF op Op)as(Cut & Only & Scan & Check & _).
assert(Closed:forallb(YaE(wmark(Ygx op))(wax(YfhS op)))(functions guestAst)=true).
{ destruct Op as[->| ->];[exact(warm_closed 250(or_intror eq_refl))|exact(warm_closed 244(or_introl eq_refl))]. }
destruct(Yaqs wcall wcx(Ygx op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y60 site _ args Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
pose proof(proj2(YbO0(wmark(Ygx op))(wax(YfhS op))(fun _=>true)(fun _=>true)(Ygx op)(YJN op)z
(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold Yaw4;intros;exact I)Closed(YJN op)Check
z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply YbaV in Mk;subst site;destruct Here as(_ & <-).
exact(Y4K x _ _ _ _ _ Mx Key Enter).
Qed.

Theorem YaHw {F} op(e x:state 64 F)site args:
(op=241 \/op=242) ->mapped e ->
reached(Yey op)e site x ->YJ site(strlit "warm_address")args ->
wmark(Ygx op)site=false ->
site=delegated_warm /\args=[Var Local(strlit "code_address")].
Proof.
intros Op M At Here No.
destruct(YaVF op Op)as(_ & _ & _ & _ & Scan).
assert(Closed:forallb(YaE(YcEF op)wcx)(functions guestAst)=true).
{ destruct Op as[->| ->];[exact(proj1(Yfid 250(or_intror eq_refl)))|exact(proj1(Yfid 244(or_introl eq_refl)))]. }
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as E.
unfold YcEF in E;rewrite(Y60 _ _ _ Here eq_refl),No in E.
destruct(wmark(strlit "code_address")site)eqn:Hit;[|discriminate E].
apply YbaV in Hit;subst site;destruct Here as(_ & <-);split;reflexivity.
Qed.
End QyJ.

Module QaJR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY Qkh Qaa3 QaCJ Qamw QJf QjB QDM QaJf QaBY Qaw7 QCE Qas QT QU Qb8 Qape Qan Qp7 Qaj QN1 QNr QaD Qhk QrT QQ QbZ Qa6 Qab Qai QJ Qcn QeR QfY Qac Qaa QaG QN QG Qaz Qam.
Import Qag QaBn QaJg Qeu Quw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem Ye68 input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yaw ex ev rec ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
(YbT ex tx ->YfO ex tx ->Yb5H ex ef tx msg) /\
YeG ex ef bs tx msg fence first /\
(forall floor kbuf address lo items,
Ybs ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
Ybs ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items) /\
(forall ws row kb,Yba start ws ->
YbB ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
YbB ef ws row kb bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(YhH _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Idxen:YbS en bs tx)by exact(YdD ex en _ _ eq_refl Idx).
assert(Key:YdQ en bs tx target).
{ destruct Mode as[H|(A & B)];[now left|right].
exact(conj(YJd true ex en tx target eq_refl A)(YCK ex en bs target eq_refl B)). }
destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
destruct(Yaar input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YiI ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfC u1 tx(YE bs))by exact(YiI z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(YhH _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfC en2 tx(YE bs))by exact(YiI u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
assert(Finish:Yl ef=Yl z2)by(rewrite Ft1,Ft2,Final;reflexivity).
split.
{ intros Fields Links.
destruct(Yd7F input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen)
as(_ & Paid).
destruct(YaCS ex ex en tx msg(conj eq_refl(conj Fields Links))eq_refl eq_refl eq_refl)as(_ & Oe & Le).
destruct(YaCS en z en2 tx msg(Paid Oe Le)eq_refl eq_refl eq_refl)as(W & O2 & L2').
destruct(Yf3i en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2
(proj1 Order)Gap After Me2 Sk Body2 O2 L2')as(V & Rest).
exact(YaCS ex z2 ef tx msg(conj(eq_trans V W)Rest)
(f_equal(@Yx HostMemory.HostMemory)Finish)(f_equal(@memaddrs 64 _)Finish)(f_equal(@be 64 _)Finish)). }
split.
- apply(Yt6 ex z2 ef bs tx msg fence first Finish).
pose proof(proj1(Y4R input ctxt s0 k en z v1 lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)
(Yei ex en ev rec eq_refl Prefix)RMen Sponge target Kp Kb Kaddr))as CacheZ.
assert(R0:YeG ex ex bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof(YpL ex en z _ _ _ _ _(Yt6 ex ex en _ _ _ _ _ eq_refl R0)CacheZ)as PostZ.
pose proof(Yewf en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)Gap After Me2 Sk Body2)as Keep.
pose proof(YpL ex en2 z2 _ _ _ _ _(Yt6 ex z en2 _ _ _ _ _ eq_refl PostZ)Keep)as Cache2.
exact Cache2.
- split.
+ intros floor kbuf address lo items Rows.
apply(YcK z2 ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Finish).
pose proof(YavV input ctxt s0 k en z v1 lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge Before After target Kp Kb Kaddr
(YcK ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Rows))as CacheZ.
pose proof(get_code_rows en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(YcK z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)
C2(proj1 Order)Gap After Me2 Sk Body2)as Cache2.
exact Cache2.
+ intros ws row kb Work Cache.
apply(YcD z2 ef ws row kb bs pl rows n bo arr tx log builder msg fence first Finish).
assert(Get:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ eapply Qaa.Yn;[exact Visit|rewrite Sh;exact In]. }
pose proof(YaOf input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia)Work Sponge target Kp Kb Kaddr
(YcD ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache))as CacheZ.
pose proof(Yf3h en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2(YcD z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
exact Cache2.
Qed.
End QaJR.

Module QcZN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QDj Qf3 QUK QaJR Qbrr Qvg Qas QT Qah QU Qfq QbSe QTI Qan Qap Qaj QaD Qhk QQ Qa6 Qgf Qab Qai QJ QaW Qaa QN QbCZ QbJO QG Qaz.
Import QaBn Quw Qeu Qma.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem YglL input ctxt s0 k sys ex ef v lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Yt7 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
let Ix:=fun x=>Yee x bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
C ex ->Ix ex ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
C ef /\Ix ef /\YoX ex ef ev /\
(YbT ex tx ->YfO ex tx ->Yb5H ex ef tx msg).
Proof.
intros D start main builder C Ix Sys Visit U P Time Sponge Gap After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & (Rows & Cache) & Links) & Bf & Ga) (Idx & Handles)Run.
pose proof(YIR bs pl rows n bo arr tx log buf msg fence first ex ex ev rec eq_refl Ga(proj1 Cell)Links)as Setup.
destruct(Yb7I input ctxt s0 k sys sys ex ef target v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Visit U P Time Sponge Idx Order Addr Mode Fr Fr(N.le_refl _)Setup Handles Run)
as((Gf & _ & _ & _ & Lf) & Hf & B).
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
pose proof Idx as(RM & Code & Read).
destruct(Ye68 input ctxt s0 k sys ex ef v lower ev rec bs pl rows n bo arr tx log builder msg fence first target
D Sys Visit U P ltac:(lia)Sponge Gap After(proj1 Cell)RM Code Read Order Addr Mode Run)as(Paid & R & F & K).
split.
2:{ split.
- exact(conj(YbsW input ctxt s0 k sys ex ef lower target v bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Time Sponge Idx Order Addr Mode Run)Hf).
- split;[|exact Paid].
pose proof(proj1(proj2(proj1 Cell)))as(base & cap & top & _ & _ & Sp & Le & _).
pose proof(Ycz ex ev rec(proj1 Cell))as Low.
intros q Bound;exact(YaYD input ctxt s0 k sys sys ex ef target v q top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Visit U P Time Sponge Idx Order Addr Mode Sp ltac:(lia)ltac:(lia)Run). }
split;[|exact(conj(B Bf)Gf)].
split.
- split;[exact(YpL o ex ef _ _ _ _ _ Reg R)|].
pose proof(proj1(proj2(proj1 Cell)))as(base & cap & top & _ & _ & Sp & Le & _).
pose proof(Ycz ex ev rec(proj1 Cell))as Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
refine(YaoA ex ef ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ _).
+ intros key In;destruct(classic(key=strlit "scratch_ptr"))as[->|Ne].
* rewrite Sp;exact(YcmA ex ef top v M Sp Run).
* assert(I:List.In key live_keys)by(cbn in In|-*;intuition congruence).
pose proof((proj1(forallb_forall _ _))ext_live_keys key I)as Checks.
apply andb_true_iff in Checks as[Closed Check];exact(Yao _ _ Closed(_,ex)(proj1 M)Check _ _ Run).
+ intros q Bound;exact(YaYD input ctxt s0 k sys sys ex ef target v q top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Visit U P Time Sponge Idx Order Addr Mode Sp ltac:(lia)ltac:(lia)Run).
- split;[|exact Lf];split.
+ intros L I;exact(F _ _ _ _ _(Rows L I)).
+ intros ws item key I.
destruct Layout as(w & row & L & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(K _ _ _ Work(Cache _ _ _ I)).
Qed.
End QcZN.

Module QaaU.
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
Import QbtI Qbe QaB QU QGP Qbd QQ Qat Qab QJ Qac Qag QN Qad Qbo QeK Qaw Qae.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.

Definition fresh_step {F}(x y:state 64 F):=
exists hp stop,table_heap_frame x y hp stop /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
(forall q,scratchStart<=w2n q ->memory y q=memory x q).

Lemma YfHs {F}(s t:state 64 F)name src rest ret:
mapped s ->Y7 s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists u last,fresh_step s u /\reached(alloc_copy_twenty name src rest)s rest u /\
evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M Live Run;pose proof Live as(hp & fp & top & (Ptr & _) & Ord).
pose proof Ord as(_ & Ceiling & _ & _ & _ & Al & _).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Body & Exit).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(Yo s p)in H;unfold Yo in H;rewrite Ptr in H;injection H as <-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yaa hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
destruct(YaB(copy_twenty name src)rest before last ret eq_refl Body)as(u & Copy & Tail).
assert(Mb:mapped before)by exact(YP _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yaa hp(n2w 24)));lia)Copy)as(Names & Globals & Kept).
set(stop:=Yaa hp(n2w 24))in *.
assert(BG:globals u=globals s |+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yo u stop)by(unfold Yo;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1 & _ & B1 & _);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2 & _ & B2 & _).
exists u,last;split.
2:{ split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]. }
exists hp,stop;split.
- constructor.
+ exact Ptr.
+ exact S.
+ unfold stop,Yaa;apply aligned_align.
+ lia.
+ apply Keys;discriminate.
+ apply Keys;discriminate.
+ exact(eq_trans D2 D1).
+ exact(eq_trans B2 B1).
+ intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem).
- split;[exact Keys|].
intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem).
Qed.

 
Lemma YZ4 {F}(s t:state 64 F)ret(P:state 64 F->Prop):
mapped s ->evaluate(Yiu,s)=(Some(panSem.Return ret),t) ->
(forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x,P x ->Y7 x) ->(forall x y,fresh_step x y ->P x ->P y) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t.
Proof.
intros M Run Keep Arena Fresh Code.
assert(Same:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros x y E;exact(Keep x y(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(Ydf _(YbP 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(Keep x y G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YaUd,s)=(Some(panSem.Return ret),t))in Run.
pose proof(YaoT _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(YP _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]Ybc6,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(YbP 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D & _ & B & _).
assert(Py:P y)by(exact(Keep mid y Ec D B(Same z mid eq_refl Pz))).
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(YP _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YQj Ybc5,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YQj,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YQj gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YQj gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YP _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(YfHs after fin(strlit "da")YbpK Yai6 ret Ma(Arena _ Pa)Decision)
as(u & out & Step & R & Q & Eq).
apply(Same out fin Eq);exact(Read Yai6 u out _(path_mapped _ _ _ _ Ma R) (Fresh _ _ Step Pa) (proj2(proj2 delegation_readers))Q).
Qed.
End QaaU.

Module QblF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QcH QDj QaaU QUK Qbrr QCE Qas QT QXl QGP Qel Qfq QZ Qap QbqW QaE Qgx QaD QhE QdL QQ Qv3 Qab Qao QJ Qac Qag QkZ QN Qaq QG Qet Qad Qam.
Import QaK.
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

Local Abbreviation C:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Ye64 ev rec a(x y:S):
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
fresh_step x y ->C ev rec a x ->C ev rec a y.
Proof.
intros Fr Gap Clear Before After(hp & stop & Frame & Keys & Hi) (((Regions & Cell) & (Rows & Cache) & Links) & Bf & Ga).
pose proof(YIR bs pl rows n bo arr tx log buf msg fence first x x ev rec eq_refl Ga(proj1 Cell)Links)as Setup.
destruct(YdwR x y ev rec ev bs pl rows n bo arr tx log builder msg fence first hp stop Fr Fr Frame Keys Hi Setup)
as(Gy & _ & _ & _ & Ly).
split.
2:{ split;[|exact Gy];apply(Yio x y ev);[apply Keys;discriminate| |exact Bf].
intros i I;apply Hi;pose proof Fr as(Floor & Roof & _).
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;unfold Ymm in I.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+ refine(YpL s x y _ _ _ _ _ Regions _).
intros owns O;exists owns;split;[exact(YsX x y _ _ _ _ _ _ _ _ O Frame)|auto].
+ pose proof(Ycz x ev rec(proj1 Cell))as Low.
refine(YaoA x y ev rec a _ Fr Gap(proj1(proj2(proj2 Clear)))Cell _ _).
* intros k I;apply Keys;cbn in I;intuition congruence.
* intros;apply Hi;lia.
- split;[|exact Ly];split.
+ intros L I;refine(Yv0 x y hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Rows L I)Frame _ Before After).
intros k[<-|[<-|[<-|[]]]];apply Keys;discriminate.
+ intros ws item kb I;pose proof(Cache ws item kb I)as C0.
destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
pose proof C0 as((h & H0 & _ & _ & Low & Ready) & Apart & KeyBuf & top & old & fresh & warm & Layout & Sep).
pose proof Layout as(Ht & _ & _ & BT & TF & FM & MF & FH & _).
unfold Yo in H,H0,Ht;rewrite H in H0,Ht;injection H0 as <-;injection Ht as <-.
split.
* exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(Yh4 x y hp stop ws item Ready(proj1 Bounds) (Keys(strlit "ws")ltac:(discriminate))D B _).
intros base len q R W;apply Keep.
pose proof(Ykw x hp ws item Low Ready base len R);unfold YA in W;lia.
* split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(Yqk x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds(Keys(strlit "bs")ltac:(discriminate)) (Keys(strlit "ts")ltac:(discriminate))D B _).
intros q Read;apply Keep;exact(Ysq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Read).
Qed.
Lemma Yc9n ev rec a:
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->C ev rec a u ->C ev rec a v.
Proof.
intros Fr Gap Cls Before After.
intros u v E D B I;apply(Ye64 ev rec a u v Fr Gap Cls Before After);[|exact I].
pose proof(proj2(proj2 I))as(hp & fp & sp & (H & _) & _ & Max & _ & _ & _ & Al & _).
pose proof(f_equal fst E:memory v=memory u)as Mem.
pose proof(f_equal snd E:globals v=globals u)as G.
exists hp,hp;split.
- constructor;[exact H|unfold Yo;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|intros;now rewrite Mem].
- split;intros;[now rewrite G|now rewrite Mem].
Qed.

Lemma Ylaa ev rec a(x y:S)ret:
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped x ->evaluate(Yiu,x)=(Some(panSem.Return ret),y) ->
(forall b ls rt val z,QJ.entry_call x(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->C ev rec a z) ->C ev rec a y.
Proof.
intros Fr Gap Cls Before After M Body Code.
refine(YZ4 x y ret(C ev rec a)M Body _(fun u I=>proj2(proj2 I))
(fun u v=>Ye64 ev rec a u v Fr Gap Cls Before After)Code).
exact(Yc9n ev rec a Fr Gap Cls Before After).
Qed.
Definition Yg5V(start d:S)op:Prop:=
exists f0 h ev rec a site f args x p ls rt val z,
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\
Yh(Yaz op)=Yh f0 /\
reached QG.entry_call start(Yh f0)h /\reached Yz d(Yh f0)h /\
Yl h=Yl s /\
YD s ev /\YG ev /\w2n rec+104<=w2n ev /\
Yel ev rec a /\Yen ev rec a /\cellP s ev rec a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "ext_code_of") /\YJ site f args /\
reached(YdN(Yh f0))h site x /\C ev rec a x /\
QJ.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~YEg(set_locals ls(dec_clock x))ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\~C ev rec a z.

Theorem YaYX start d op:
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ye63 s bs pl rows n bo arr tx log buf address msg fence first lo start d op ->
Yg5V start d op.
Proof.
intros M Before After(f0 & h & ev & rec & a & site & f & args & x & p & ls & rt & val & z &
Kind & Fn & Hit & LocalHit & E & Ev & Fr & Gap & Clear & Hand & Cell & Names & Here & At & Live & Enter & Run & Cold & Site & Lost).
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Other].
2:{ assert(N:f=strlit "warm_address" \/f=strlit "ext_code_of")by tauto.
exists f0,h,ev,rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite E;exact M).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(YdN(Yh f0))h Yiu en).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
apply NNPP;intro None0;apply Lost.
refine(Ylaa ev rec a en z val Fr Gap Clear Before After Mx Run _).
intros b l ty v y Ent Body;apply NNPP;intro Bad;apply None0.
assert(AtEn:C ev rec a en)by exact(Yc9n ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl Live).
exists f0,h,ev,rec,a,Yiu,(strlit "ext_code_of"),[Var Local(strlit "addr")],en,b,l,ty,v,y.
assert(W:strlit "ext_code_of"=strlit "warm_address" \/strlit "ext_code_of"=strlit "ext_code_of")by(now right).
assert(Call:YJ Yiu(strlit "ext_code_of")[Var Local(strlit "addr")])by(split;reflexivity).
assert(NK:strlit "ext_code_of"=strlit "warm_address" ->~YEg(set_locals l(dec_clock en))ev)by discriminate.
assert(NS:strlit "ext_code_of"=strlit "warm_address" ->Yiu=delegated_warm /\([Var Local(strlit "addr")]:list(exp 64))=[Var Local(strlit "code_address")])by discriminate.
repeat first[assumption|split].
Qed.
End Loss.
End QblF.

Module QR9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QWK QaAo Qxq Qxl QT Qel QZ Qap QbV Qbu QbQ QTs QFp Qbr Qp1 QatO QQ QjR Qer Qab Q3J Qao Qbv QN Qam Qaw.
Import Qbe Qadi QyJ Qax Qact Qbi QJ Qag Qgx.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Definition sender_site(q:prog 64):bool:=
match q with
|DecCall k _ f _ _=>bool_decide(k=strlit "sender") &&bool_decide(f=strlit "get_account")
|_=>false end.
Definition Yk6s:=Eval vm_compute in grow_bad sender_site[]20.
Definition Yalh f:=negb(Ydv Yk6s f).
Example sender_closed:forallb(YaE sender_site Yalh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition YcA3(q:prog 64):bool:=
YqI q ||match q with
|DecCall _ _ _ _ tail=>if sender_site q then arithmetic_read_only(arithmetic_reader 12)tail else false
|_=>false end.
Definition Yakl f:=YRE f &&negb(bool_decide(f=strlit "get_account")).

Lemma sender_check op:(op=241 \/op=242) ->
checked_binding_spine sender_site Yalh(Yey op)=true /\
Yj7 YcA3(effect_function Yakl 5)(Yey op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
End QR9.

Module QaHz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QWK QaAo Qxq Qxl QT Qel QZ Qap QbV Qbu QbQ QTs QFp Qbr Qp1 QatO QQ QjR Qer Qab Q3J Qao Qbv QN Qam Qaw.
Import Qbe Qadi QyJ Qax Qact Qbi QJ Qag Qgx.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.
Import QR9.
Lemma sender_leaf {F} root(start:state 64 F) (P:state 64 F->Prop)q:
mapped start ->YcA3 q=true ->YqI q=false ->
(forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->P x ->P z) ->
(forall args,sender_site q=true ->YJ q(strlit "get_account")args ->
YcC root start P q(strlit "get_account")args) ->
YdX root start P q.
Proof.
intros M Special No Same Writer.
unfold YcA3 in Special;rewrite No in Special;cbn[orb]in Special.
destruct q;try discriminate Special.
lazymatch goal with |-YdX _ _ _(DecCall ?k ?sh ?f ?args ?p)=>
destruct(sender_site(DecCall k sh f args p))eqn:Site in Special;[|discriminate];
pose proof Site as Check;cbn[sender_site]in Check;apply andb_true_iff in Check as[_ Eq];apply bool_decide_spec in Eq;subst f;
pose proof(Writer args Site(conj eq_refl eq_refl))as Fn
end.
intros st0 r t0 At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock st0=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
lazymatch type of A with extra.OPT_MMAP _ ?args=_=>
assert(Enter:QJ.entry_call st0(strlit "get_account")args b ls rt)by(exists vs;auto)end.
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before.
lazymatch type of E with context[evaluate(?p,?st)]=>set(en:=st)in E;destruct(evaluate(p,en))as[o z]eqn:Tail in E end.
injection E as <- <-.
pose proof(YP _ _ _ _ B(path_mapped _ _ _ _ M At))as Mu.
pose proof(Ydf _(YbP 12)_ Special en z o(proj1 Mu)Tail)as Data.
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
apply(Same u);assumption.
- injection E as <- <-;exact(Same u(empty_locals u)eq_refl eq_refl eq_refl(Fn _ _ _ _ _ _ At Live Enter B Flow)).
Qed.
End QaHz.

Module QdtX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QWK QaAo Qxq Qxl QT Qel QZ Qap QbV Qbu QbQ QTs QFp Qbr Qp1 QatO QQ QjR Qer Qab Q3J Qao Qbv QN Qam Qaw.
Import QaDU QR9 QaHz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).


Theorem Yk62(e y:state 64 F)f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
YcC(before_mark YbU(Yh f0))e Live site f args) ->
Live e ->evaluate(before_mark YbU(Yh f0),e)=(r,y) ->YaU r ->Live y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YfCC o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ Yakl extra YcA3 r _ _ M _ _).
- destruct Kind as[->| ->];[exact(proj2(sender_check 241(or_introl eq_refl)))|exact(proj2(sender_check 242(or_intror eq_refl)))].
- intros f B;unfold Yakl in B;apply andb_true_iff in B as[B Ne].
unfold YRE,cc_bnd in B;unfold extra;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+ apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args[Wr|Ext]Here.
+ refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+ unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
* apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
* apply bool_decide_spec in C;subst f;exact(Yby2 o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here).
- intros q Sp No T;refine(sender_leaf _ e Live q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End QdtX.

Module QWp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QaDU Qart QSD QPW QaEf QaAU QaZ6 QUK QWK Qvg Qas Qxq QT Qkb Qel QeJ QZ Qap QbV Qbu QbQ QaD QhE Qbr QpV QdN Qkl QQ QbS QeV QqM Qab Qao QJ Qac Qag QN QG Qaw.
Import QY Qaf6 QaIP QaeR QyJ Qgx QXl Qact Qy8.
Import Qam Qaa Qai QU Qhk Qa6 QcZN QblF Qan Qaj QyH Qaz QaBn.
Import QR9 QdtX.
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
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Definition YeQ ev u a(x:S):=
(Ykc s x bs tx msg fence first ev u a /\(Links ev x /\Tables x /\Yk1 s x ev msg)) /\Yab x ev /\Y7 x.

Definition YD2(en:S):Prop:=
exists target,Ya en(strlit "addr")target /\YdQ en bs tx target.

Definition Yaa6(h:S)f0 ev:Prop:=
forall u a site args x p ls rt val z,
YG ev ->w2n u+104<=w2n ev ->Yel ev u a ->
YJ site(strlit "ext_code_of")args ->reached(before_mark YbU(Yh f0))h site x ->
YeQ ev u a x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
YD2(set_locals ls(dec_clock x)) ->YeQ ev u a z.

Lemma YMu input ctxt s0 k sys h f0 ev lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yah bs tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaa6 h f0 ev.
Proof.
intros D start main Sys Handler U P Time Sponge KeyGap After Order Layout
rec a site args x p ls rt val z Fr Gap Clear Here At
((Wa & Lx & (Idx & O & L) & Saved) & Bf & Ga)Enter Run(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct(YglL input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Sponge KeyGap After Fr Gap Clear Layout Order Addr Mode
(Yc9n s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl
(conj(conj Wa Lx)(conj Bf Ga)))
(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Idx eq_refl eq_refl eq_refl)Run)
as(((Wz & Lz) & Bg) & Iz & High & Paid).
destruct(Paid O(remaining_frame x en tx eq_refl L))as(Low & Rest).
exact(conj(conj Wz(conj Lz(conj(conj Iz Rest)(YpA s x z ev msg Saved(conj Low High)))))Bg).
Qed.

Definition YgzI(h:S)f0 ev:Prop:=
exists u a site f args x p ls rt val z,
YG ev /\w2n u+104<=w2n ev /\
Yel ev u a /\Yen ev u a /\cellP s ev u a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive") /\YJ site f args /\
reached(before_mark YbU(Yh f0))h site x /\YeQ ev u a x /\
QJ.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~YEg(set_locals ls(dec_clock x))ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\
(f=strlit "ext_code_of" ->~YD2(set_locals ls(dec_clock x))) /\(f=strlit "get_account" ->sender_site site=true) /\
~YeQ ev u a z.

Lemma YaCT start h pre f0 r ev root stack rec tail l kb:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
evaluate(before_mark YbU(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->Yab s ev ->Y7 s ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 h f0 ev ->Tables s ->~(Tables pre /\ Yk1 s pre ev msg /\ YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
YgzI h f0 ev.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M N X(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live)Init Safe Seed Bad.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
apply NNPP;intro None0;apply Bad.
assert(Every:forall u a,YG ev ->w2n u+104<=w2n ev ->Yel ev u a ->
Yen ev u a ->cellP s ev u a(memory s a) ->YeQ ev u a pre).
{ intros u a Fr Gap Cls Hand Cell.
refine(Yk62 s bs tx msg fence first ev u a Fr Gap Cls Hand(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
- destruct(YVc start x z s ev u bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev u site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev u args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ destruct Name as[Name|Name];[apply Ymf in Name;cbn in Name|];intuition congruence. }
apply NNPP;intro Lost;apply None0.
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
assert(Cold:f=strlit "warm_address" ->~YEg(set_locals ls(dec_clock x))ev).
{ intros -> Key;apply Lost.
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev u a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
destruct Key as(addr & Arg & _).
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia. }
assert(Site:f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ intros ->.
assert(Handler:exists op,(op=241 \/op=242) /\Yaz op=f0).
{ destruct Kind as[->| ->];[exists 241;split;[now left|reflexivity]|exists 242;split;[now right|reflexivity]]. }
destruct Handler as(op & Op & Fn);rewrite <-Fn in Visit.
refine(YaHw op h x site args Op Mh Visit Here _).
destruct(wmark(Ygx op)site)eqn:Mk;[|reflexivity].
exfalso;apply(Cold eq_refl);apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(Ya4C op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena(proj1 X)Init)site x args p ls rt Visit Here Mk Enter). }
assert(Ext:f=strlit "ext_code_of" ->~YD2(set_locals ls(dec_clock x))).
{ intros -> Arg;apply Lost;exact(Safe u a site args x p ls rt val z Fr Gap Cls Here Visit I0 Enter Body Arg). }
exists u,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
- split.
2:{ exact(proj2(rjbL_data s s h ev u(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ change(scratchStart<=w2n ev)in Pf;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Own:YdW s ev(ev+n2w 88)%w).
{ destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(Y4g s root stack ev rec tail l hp _ N X Hp Hi Own High)as(Cls & _ & Cell).
destruct(YDs s root stack ev rec tail l hp N X Hp Hi _ Own High)as(_ & Hand & _).
destruct(Every rec _ Fr Gap Cls Hand Cell)as((_ & (DataPre & _) & Tx & Saved) & _).
refine(conj Tx(conj Saved(conj _ DataPre))).
intros u a Fr0 Gap1 Cls0 Hand0 Cell0;exact(proj1(proj1(Every u a Fr0 Gap1 Cls0 Hand0 Cell0))).
Qed.
End Loss.
End QWp.

Module QJ3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QaAl Qkh QaCJ QDj QaBY Qf3 QaJg Qaf6 QWp Qbrr Qvg Qas QY QT QU Qan QZ Qap QTN Qaj QaD Qhk QQ Qa6 Qab Qai QJ QaW Qaa QN QkW QG Qet Qad.
Import Qbn QaA Qjc Qbm QbW Qaf3 Qar QaT Qbb QaO QaI Qa9 Qcd.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Theorem Yasl input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->YdQ en bs tx target ->
C en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga)Run.
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(YfL en bs tx target Read Mode)as(Kp & Kb).
destruct(Yaiy input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Visit U P Time Sponge Order Ix Addr Mode Fr Linked Sp ltac:(lia)Run)as(Iz & Lz).
destruct(Y4R input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T(proj1 Cell)RM Sponge target Kp Kb Addr)as(R & High).
destruct(proj2(Yd7F input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W & Rest).
pose proof(Ysn en z _(proj1 M)Run)as Keys.
pose proof(YJO en z sp ret M Sp Run)as Sz.
split.
- split.
+ split;[exact(YpL o en z _ _ _ _ _ Reg R)|].
refine(YaoA en z ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+ split.
2:{ refine(conj(conj Iz Rest)(YpA o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa,ak;exact Lz];split.
* intros L I;exact(YavV input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
* intros ws item key I.
destruct Layout as(w & row & L & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(YaOf input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+ refine(Yio en z ev(Keys _(or_intror(or_intror(or_intror eq_refl))))_ Bf).
intros i Off;unfold Yj;apply High;pose proof Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold Ymm in Off.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Ga as(hp & fp & top & (H & Fp & St) & Base & Hi & L & Le & Up & _ & Af & As).
rewrite Sp in St;injection St as <-.
destruct(proj1(proj1 Iz))as(stop & _ & _ & _ & Hz & Al & Lim & _).
destruct(Yarg en z(w2n hp)ret(proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)
as(next & Ptr & Grow & _).
unfold Yo in Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists stop,fp,sp;split.
* split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
* exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.

Lemma Yog {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
YdG s bs pl rows n bo arr tx log builder msg fence first ->w2n key+27<=w2n bs+80 ->YdQ s bs tx key.
Proof.
intros((hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) & _ & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybp;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaP s base)specs items ->List.In spec specs ->
Yaj s base(record_offset spec)(Yv q) ->YaM s hp q ->Yas q=20 ->Y5y hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybg s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(Ya6 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaC])old YaC b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
End QJ3.

Module QbS9.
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
Import Qi7 QjY QaLU QGw QbOH QHw QcZK Qaw7 QJ3 Qaf6 Qiw QcA QT QU Q7G Qan QZ Qnl Qhk QQ Qex Qa6 QbS Qab Qai QjK Qao QJ Qac Qaa QN Qa3 QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition Y08:=Eval cbv[Qex.site destruct_alive]in Qex.site[nested]destruct_alive.

Theorem YcOh input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot opcode h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped h ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yxz o ev msg bs ->w2n YF<=w2n bs ->Yah bs tx ->
lreach opcode h site x ->YJ site f args ->List.In f(List.tl(List.tl YLi)) ->lower<=clock x ->
exists z key,mapped z /\YdG z bs pl rows n bo arr tx log builder msg fence first /\
Ya z(strlit "beneficiary")(ev+n2w 240)%w /\Ya z(strlit "originator")key /\
YcL bs key /\reached opcode h Y08 z /\lreach Y08 z site x.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here In Time.
destruct(Yith h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f
M Eq B Loc Floor At Here(or_intror In))as(y & key & My & I & Addr & Orig & Key & Path & Next).
unfold destruct_alive in Next,Path.
apply Yhi in Next;destruct Next as[[-> _]|(p & ls & rt & v & u & En & Call & Sh & Shape & Later)].
{ destruct Here as[Bad _];destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate Bad. }
set(z:=set_var(strlit "alive")v(set_locals(locals y)u))in *.
assert(PathZ:reached opcode h Y08 z).
{ exact(reached_child _ _ _ _ _ _ Path(YwQ _ _ _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ En Call Sh Shape))). }
assert(Bound:lower<=clock u)by(exact(N.le_trans _ _ _ Time(Y4b _ _ _ _(Yac _ _ _ _ Later)))).
pose proof(YeP _ _ _ _(strlit "is_account_alive")_ _ _ _ Path(conj eq_refl eq_refl)En)as Into.
pose proof En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 My),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
destruct(YaJ _ _ _(proj1 B))as(((Pf & Rf & _) & _) & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(Yfpa input ctxt initial k c u v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Order Hi Fit eq_refl
(Yh2 y c _ _ _ _ _ _ _ _ _ _ _ _ I eq_refl eq_refl eq_refl))as Iu.
exists z,key;split;[exact(path_mapped _ _ _ _ M PathZ)|].
refine(conj(Yh2 u z _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)
(conj _(conj _(conj Key(conj PathZ Later))))).
- exact(YaVQ y u(strlit "alive") (strlit "beneficiary")v _ ltac:(discriminate)Addr).
- exact(YaVQ y u(strlit "alive") (strlit "originator")v _ ltac:(discriminate)Orig).
Qed.

Lemma YfPi input ctxt initial k(x z:S)key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot site x ->YJ site(strlit "get_account")[Var Local(strlit "originator")] ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped x ->YdG x bs pl rows n bo arr tx log builder msg fence first ->
Ya x(strlit "originator")key ->YcL bs key ->
w2n YF<=w2n bs ->Yah bs tx ->
QJ.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
YdG z bs pl rows n bo arr tx log builder msg fence first /\Yf4 z /\Yfe x z tx msg.
Proof.
intros D boot Visit Here U P M I Orig Key Floor Order En Call Time.
pose proof(YeP _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Orig;rewrite Orig in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(Yh2 x c bs pl rows n bo arr tx log builder msg fence first I eq_refl eq_refl eq_refl)as Ic.
assert(Mode:YdQ c bs tx key).
{ destruct Key as[Low|Hi];[exact(Yog c bs pl rows n bo arr tx log builder msg fence first key Ic Low)|now left]. }
destruct Ic as(R & Cache & Ix).
split;[exact(Yaar input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor R Cache Ix Order eq_refl Mode Call)|].
destruct(YfL c bs tx key Ix Mode)as(Tx & Bl).
destruct(YaSV input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx Bl eq_refl R)as(Post & Records).
split;[|exact(Ygn x c z tx msg(Ygl x c tx msg eq_refl)Records)].
destruct Post as(hp & _ & _ & _ & Hp & Al & Lim & BT & TF & FM & MF & FH & _).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.
End QbS9.

Module Qbce.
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
Import Qbe QjY QGw QNy QHw QbS9 QaCM QPb Qaf6 QaKb QaPe QdP QcA QT Qah QU Qtr Qce QxC Q7G Qan QaK Qap QbV QW9 QaE Qnl Qhk QeP QBT QQ Qex Qa6 QbS Qab Qai QjK QRb Qao QJ QaO4 Qac Qag Qi8 Qaa Qbf QN Qa3 QG Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition Yap9:=Eval cbv[Qex.site Y08]in Qex.site[nested]Y08.
Definition YbPt(p:prog 64):=match p with
|Seq(Call _ f _)_=>bool_decide(f=strlit "get_account")
|_=>false end.
Definition YbkI f:=arithmetic_reader 8 f ||
Ydv(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f.
Definition YdVN:=Eval vm_compute in match first_mark_before_call YbPt(strlit "get_account")
Yap9 with Some p=>p|None=>Skip end.
Local Example second_checked:contextual_prefix_check(fun _=>false)YbPt YbkI Yap9=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Ycps {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yk5 x z ->YdG x bs pl rows n bo arr tx log builder msg fence first ->
YdG z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(G & D & B & W)(R & C & I).
pose proof R as(hp & _ & _ & _ & H & A & Cap & BT & TF & FM & MF & FH & _).
assert(Hz:Yo z hp)by(unfold Yo;now rewrite G).
assert(Keep:forall p,w2n p+8<=w2n hp ->memory z p=memory x p)by(intros p E;apply W;exact(N.le_trans _ _ _ E Cap)).
split;[exact(YTM x z _ _ _ _ _ _ _ _ _ _ _ _ hp hp R H Hz A(conj(N.le_refl _)Cap)
ltac:(now rewrite G)ltac:(now rewrite G)D B Keep)|].
split;[exact(YaWJ x z hp hp tx _ C H Hz(N.le_refl _)ltac:(lia)D B Keep)|].
exact(YaDq x z bs pl rows n bo arr tx log builder msg fence first hp hp R I H Hz
(N.le_refl _)D B(fun p _=>Keep p)).
Qed.

Lemma Ye5w(y x:S)ev bs pl rows n bo arr tx log builder msg fence first key site args:
mapped y ->YG ev ->YD y ev ->
YdG y bs pl rows n bo arr tx log builder msg fence first ->
Ya y(strlit "originator")key ->lreach Yap9 y site x ->YJ site(strlit "get_account")args ->
YdG x bs pl rows n bo arr tx log builder msg fence first /\
Ya x(strlit "originator")key /\args=[Var Local(strlit "originator")].
Proof.
intros M Fr Ev I Orig At Here.
set(P:=fun u:S=>YdG u bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t:S,Yl t=Yl s ->P s ->P t).
{ intros s t E Is;exact(Yh2 s t _ _ _ _ _ _ _ _ _ _ _ _ Is
(f_equal(@Yx _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)). }
assert(K:keeps_key(strlit "ev")Yme Yap9=true)by(vm_compute;reflexivity).
assert(Calls:YlA Yap9 y P YbkI).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Hit))as Mu.
apply(Move z(Yl z)eq_refl).
refine(Ycps u z _ _ _ _ _ _ _ _ _ _ _ _ _(Move(Yl u)u eq_refl Pre)).
apply orb_true_iff in Name as[Read|Gas].
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mu)in Lk.
pose proof(YbP 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)K Hit))Ev)as Eu.
exact(Y6K u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(YBI YbPt(strlit "get_account")Yap9
YdVN y x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(Yaj4 _ y P(fun _=>false)YbPt YbkI _ _ _ _(proj1 M)
ltac:(intros p Bad;discriminate)Calls Prefix second_checked(lr0 _ _) (Move y(Yl y)eq_refl I))as Ready.
assert(Keep:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(YiQ(strlit "originator")Yap9 y site x ltac:(vm_compute;reflexivity)At);exact Orig. }
unfold YdVN in Rest.
apply Yew in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]].
- contradiction.
- destruct(QRb.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
split;[exact(Move(Yl mid)mid eq_refl Ready)|exact(conj Keep(eq_sym(proj2 Here)))].
- exfalso;refine(YnX _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.

Theorem YdrS input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot opcode h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped h ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yxz o ev msg bs ->w2n YF<=w2n bs ->Yah bs tx ->
lreach opcode h site x ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
exists key,YcL bs key /\
YdG x bs pl rows n bo arr tx log builder msg fence first /\
Ya x(strlit "originator")key /\args=[Var Local(strlit "originator")].
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock z<=clock x-1)in T;lia. }
destruct(YcOh input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl)Tx)as(y & key & My & I & Addr & Orig & Key & Path & Next).
assert(Ready:YdG x bs pl rows n bo arr tx log builder msg fence first /\
Ya x(strlit "originator")key /\args=[Var Local(strlit "originator")]).
{ unfold Y08 in Next,Path.
apply Yhi in Next;destruct Next as[[-> ->]|(p & l0 & ret & val & u & E & Run & Sh & Shape & Later)].
- exact(conj I(conj Orig(eq_sym(proj2 Here)))).
- set(w:=set_var(strlit "oa")val(set_locals(locals y)u))in *.
assert(Rw:reached opcode h Yap9 w).
{ exact(reached_child _ _ _ _ _ _ Path(YwQ _ _ _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ E Run Sh Shape))). }
assert(Tu:lower<=clock u)by(exact(N.le_trans _ _ _ Tx(Y4b _ _ _ _(Yac _ _ _ _ Later)))).
pose proof(proj1(YfPi input ctxt initial k y u key lower bs pl rows n bo arr tx log builder msg fence first
_ p l0 ret val D(Yn _ _ _ _ _ _ Visit Path) (conj eq_refl eq_refl)U P My I Orig Key Floor Order E Run Tu))as Iu.
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
assert(Ev:YD w ev).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs Rw)).
exact(proj1(proj1(proj1(proj2(proj2 B))))). }
exact(Ye5w w x ev bs pl rows n bo arr tx log builder msg fence first key site args
(path_mapped _ _ _ _ M Rw)Fr Ev(Yh2 u w _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)
(YaVQ y u(strlit "oa")(strlit "originator")val _ ltac:(discriminate)Orig)Later Here). }
exists key;exact(conj Key Ready).
Qed.

Theorem YisU input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot opcode h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped h ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yxz o ev msg bs ->w2n YF<=w2n bs ->Yah bs tx ->
lreach opcode h site x ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
YdG z bs pl rows n bo arr tx log builder msg fence first /\Yf4 z /\Yfe x z tx msg.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Where:reached QG.entry_call boot site x)by(exact(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ At))).
destruct(YdrS input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Time)as(key & Key & Ix & Ax & ->).
exact(YfPi input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D Where Here U P(path_mapped _ _ _ _ M(Yac _ _ _ _ At))Ix Ax Key Floor Order En Call Time).
Qed.

Theorem Yisq input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Yxz s ev msg bs ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f(List.map strlit["move_ether";"emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YJ site f args ->
Yf4 x ->Yfe s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yf4 z /\Yfe s z tx msg) ->
evaluate(Yz,s)=(None,t) ->Yfe s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Writers Run.
refine(YfO5 input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(YisU input ctxt initial k h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P(path_mapped _ _ _ _ M Hit)Eq
(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order At Here En Call Bound)as(_ & Range & Records).
exact(conj Range(Ygn s x z tx msg Rx Records)).
Qed.
End Qbce.

Module QbzB.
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
Import Qbe QNy QHw Qbce QPb QaKb QaPe QT Qtr Qce QxC Qap QbV QaE Qvz QeP QBT QQ Qab QRb Qao QJ Qac Qag Qi8 QN QdY Qa3 Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Definition move_mark(p:prog 64):=match p with
|Seq(Call _ f _)_=>bool_decide(f=strlit "move_ether")
|_=>false end.
Definition YeTl:=List.map strlit["warm_address";"is_account_alive";"get_account"].
Definition Ycwn f:=YbkI f || bool_decide(f=strlit "to_address_masked") || Ydv YeTl f.
Definition Ygqm:=Eval vm_compute in match first_mark_before_call move_mark(strlit "move_ether")
opcode with Some p=>p|None=>Skip end.
Local Example YeKe:contextual_prefix_check(fun _=>false)move_mark Ycwn opcode=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Ydc9(x z:S)bs pl rows n bo arr tx log builder msg fence first:
Yk5 x z ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->
Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(G & D & B & W)(R & I & Floor & Links).
pose proof R as(hp & _ & _ & _ & H & A & Cap & _).
refine(YrL x z bs pl rows n bo arr tx log builder msg fence first hp hp R I Floor Links _).
constructor;try assumption;try now rewrite G.
- unfold Yo;now rewrite G.
- split;[apply N.le_refl|exact Cap].
- intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
Qed.

Lemma Yhjl(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args:
mapped h ->YD h ev ->YG ev ->
Ybu h bs pl rows n bo arr tx log builder msg fence first ->
(forall q u f argv p ls rt z v,lreach opcode h q u ->YJ q f argv ->
List.In f YeTl ->QJ.entry_call u f argv p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->
Ybu u bs pl rows n bo arr tx log builder msg fence first ->
Ybu z bs pl rows n bo arr tx log builder msg fence first) ->
lreach opcode h site x ->YJ site(strlit "move_ether")args ->
Ybu x bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ev Fr I Writers At Here.
set(P:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t:S,Yl t=Yl s ->P s ->P t).
{ intros s t E;exact(Yeb s t _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)). }
assert(Calls:YlA opcode h P Ycwn).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Hit))as Mu.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs Hit))Ev)as Eu.
apply(Move z(Yl z)eq_refl).
pose proof(Move(Yl u)u eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Other|W].
2:{ exact(Writers q u f argv p ls rt z v Hit H(Ymf _ _ W)En Run Pu). }
refine(Ydc9 u z _ _ _ _ _ _ _ _ _ _ _ _ _ Pu).
apply orb_true_iff in Other as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
exact(YW9 u ev(strlit "to_address_masked")argv 0 p ls rt _ z eq_refl Mu Fr Eu En Run Logic.I). }
apply orb_true_iff in Std as[Read|Gas].
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mu)in Lk.
pose proof(YbP 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- exact(Y6K u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(YBI move_mark(strlit "move_ether")opcode
Ygqm h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(Yaj4 _ h P(fun _=>false)move_mark Ycwn _ _ _ _(proj1 M)
ltac:(intros p Bad;discriminate)Calls Prefix YeKe(lr0 _ _) (Move h(Yl h)eq_refl I))as Ready.
unfold Ygqm in Rest.
apply Yew in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]].
- contradiction.
- destruct(QRb.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
exact(Move(Yl mid)mid eq_refl Ready).
- exfalso;refine(YnX _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QbzB.

Module QdtY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbe Qh1 Qbce QT Qy3 QZ Qap QbV Qbw QaE Qij QTs QQ QjF Q3J QJ QN QeN Qam.
Open Scope N_scope.
Import Parameters.
Import lemmas.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma Yi2l {F}(x z:state 64 F)ev f args p ls rt v a:
mapped x ->YG ev ->YD x ev ->
(YbkI f || bool_decide(f=strlit "to_address_masked"))=true ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
(w2n a+8<=w2n ev \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w) ->memory z a=memory x a.
Proof.
intros M Fr Ev Name En Run Place.
pose proof(proj1 M)as C.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Far:forall i,i<=280 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w).
{ intros i Bound Diff D136 Eq;destruct Place as[Low|[->| ->]].
- rewrite Eq,Off in Low by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia. }
apply orb_true_iff in Name as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
pose proof En as(vs & A & L & _).
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as Eb;subst p.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev _ C Ev Roof Run)as(_ & Mem).
apply Mem;left;destruct Place as[Low|[->| ->]];try rewrite Off by lia;lia. }
apply orb_true_iff in Std as[Read|Gas].
{ destruct En as(vs & _ & Lk & _);rewrite C in Lk.
pose proof(YbP 8 f Read vs p ls rt Lk(set_locals ls(dec_clock x))z _ C Run)as Eq.
now rewrite(f_equal fst Eq:memory z=memory x). }
assert(Slots:forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w).
{ intros i I;apply Far;cbn in I;intuition lia. }
assert(Regular:Ydv Y5Y f=true ->memory z a=memory x a).
{ intro CheckName;set(en:=set_locals ls(dec_clock x))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof En as(vs & A & L & _);rewrite C in L.
pose proof(YvH _ _ Calls f vs p ls rt CheckName L)as Check.
assert(Away:forall i,List.In i Y3P ->a<>(ev+n2w i)%w).
{ intros i I;apply Far;cbn[Y3P List.In]in I;intuition lia. }
pose proof(YAI p en ev _ _ a C Ev(Yyb _ _ Globals) (YvH _ _ Calls)Check Away)as Safe.
exact(YgH p en a C Safe(p,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _ C En)_ z Run). }
apply Ymf in Gas;cbn[List.map List.In]in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Qy3.YaX9)as ->.
destruct(YBw x ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp & Sp).
destruct(YDF(set_locals ls(dec_clock x))z ev sp v Ev Sp Run)as(_ & _ & Words).
apply Words;apply Far;lia.
- exact(Regular eq_refl).
- exact(Regular eq_refl).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YamB)as ->.
destruct credit_writes_checked as(A & G & W).
exact(YF7(set_locals ls(dec_clock x))z ev _ _ _ C Ev A G W credit_cw Run a Slots).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En QTs.charge_lookup)as ->.
destruct state_charge_writes_checked as(A & G & W).
exact(YF7(set_locals ls(dec_clock x))z ev _ _ _ C Ev A G W charge_cw Run a Slots).
Qed.
End QdtY.

Module QayS.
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
Import Qbe QNy QHw Qbce QbzB QPb QaKb QaPe QT Qtr Qce QxC Qap QbV QaE QeP QBT QQ Qab QRb Qao QJ Qac Qi8 QN Qa3.
Import QdtY QaM.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).


Definition emit_mark(p:prog 64):=match p with
|Seq(If _(Call _ f _)_)_=>bool_decide(f=strlit "emit_transfer_log")
|_=>false end.
Definition Yeqh:=strlit "move_ether"::YeTl.
Definition emit_calls f:=YbkI f || bool_decide(f=strlit "to_address_masked") || Ydv Yeqh f.
Definition YafN:=Eval vm_compute in match first_mark_before_call emit_mark(strlit "emit_transfer_log")
opcode with Some p=>p|None=>Skip end.
Local Example emit_checked:contextual_prefix_check(fun _=>false)emit_mark emit_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ydjm(h x:S)ev(P:S->Prop):
mapped h ->YD h ev ->YG ev ->P h ->
(forall s t:S,Yl t=Yl s ->P s ->P t) ->
(forall s t:S,Yk5 s t ->(forall a,w2n a+8<=w2n ev \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w ->memory t a=memory s a) ->P s ->P t) ->
(forall q u f argv p ls rt z v,lreach opcode h q u ->YJ q f argv ->
List.In f Yeqh ->QJ.entry_call u f argv p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->P z) ->
caller_path emit_mark YafN x opcode h ->P x.
Proof.
intros M Ev Fr I Move Operand Writers Prefix.
assert(Calls:YlA opcode h P emit_calls).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Hit))as Mu.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs Hit))Ev)as Eu.
apply(Move z(Yl z)eq_refl).
pose proof(Move(Yl u)u eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Other|W].
2:{ exact(Writers q u f argv p ls rt z v Hit H(Ymf _ _ W)En Run Pu). }
refine(Operand u z _(fun a=>Yi2l u z ev f argv p ls rt v a Mu Fr Eu Other En Run)Pu).
apply orb_true_iff in Other as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
exact(YW9 u ev(strlit "to_address_masked")argv 0 p ls rt _ z eq_refl Mu Fr Eu En Run Logic.I). }
apply orb_true_iff in Std as[Read|Gas].
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mu)in Lk.
pose proof(YbP 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- exact(Y6K u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
pose proof(Yaj4 _ h P(fun _=>false)emit_mark emit_calls _ _ _ _(proj1 M)
ltac:(intros p Bad;discriminate)Calls Prefix emit_checked(lr0 _ _) (Move h(Yl h)eq_refl I))as Ready.
exact(Move(Yl x)x eq_refl Ready).
Qed.

Lemma YBH(h x:S)site args:
lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->
caller_path emit_mark YafN x opcode h.
Proof.
intros At Here.
destruct(YBI emit_mark(strlit "emit_transfer_log")opcode
YafN h x site args eq_refl At Here)as(mid & Prefix & Rest).
unfold YafN in Rest.
apply Yew in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]];[contradiction| |].
2:{ exfalso;refine(YnX _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
apply YFo in Branch;destruct Branch as[[-> _]|(flag & _ & Step)];[contradiction|].
destruct(negb _)in Step.
- destruct(QRb.call_leaf _ _ _ _ _ _ Step Logic.I)as(-> & ->).
exact Prefix.
- exfalso;refine(YnX _ _ _ _ _ _ _ Step Here);vm_compute;reflexivity.
Qed.
End QayS.

Module QaH2.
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
Import Qbe QNy QayS QaKb QT Qtr QxC QeP QaM QQ Qab QRb Qao QJ Qac Qag Qi8 QN Qa3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).


Definition YaUG(p:prog 64):=match p with
|Seq(If _(Call _ f _)_)_=>bool_decide(f=strlit "htab_set")
|_=>false end.
Definition Yenu f:=arithmetic_reader 8 f || bool_decide(f=strlit "emit_transfer_log").
Definition YaUH:=Eval vm_compute in match first_mark_before_call YaUG(strlit "htab_set")
YafN with Some p=>p|None=>Skip end.
Local Example deletion_checked:contextual_prefix_check(fun _=>false)YaUG Yenu YafN=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YazO(h x:S)site args(P:S->Prop):
mapped h ->
(forall s t:S,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) ->
(forall mid,caller_path emit_mark YafN mid opcode h ->P mid) ->
(forall q u argv p ls rt z v,lreach opcode h q u ->YJ q(strlit "emit_transfer_log")argv ->
QJ.entry_call u(strlit "emit_transfer_log")argv p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->P z) ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->P x.
Proof.
intros M Move Prefix Emit At Here.
assert(Calls:YlA opcode h P Yenu).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
apply(Move z(Yl z)eq_refl eq_refl eq_refl).
pose proof(Move(Yl u)u eq_refl eq_refl eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Read|Log].
2:{ apply bool_decide_spec in Log;subst f;exact(Emit q u argv p ls rt z v Hit H En Run Pu). }
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Hit))as Mu.
destruct En as(vs & _ & Lk & _);rewrite(proj1 Mu)in Lk.
pose proof(YbP 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Move u z Eq D B Pu). }
destruct(YBI emit_mark(strlit "htab_set")opcode YafN h x site args eq_refl At Here)as(mid & Cut & Tail).
destruct(YBI YaUG(strlit "htab_set")YafN YaUH mid x site args eq_refl Tail Here)as(last & Path & Rest).
pose proof(Yaj4 _ h P(fun _=>false)YaUG Yenu _ _ _ _(proj1 M)
ltac:(intros p Bad;discriminate)Calls Path deletion_checked(YEt _ _ _ _ _ Cut)
(Move mid(Yl mid)eq_refl eq_refl eq_refl(Prefix mid Cut)))as Ready.
unfold YaUH in Rest.
apply Yew in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]];[contradiction| |].
2:{ exfalso;refine(YnX _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
apply YFo in Branch;destruct Branch as[[-> _]|(flag & _ & Step)];[contradiction|].
destruct(negb _)in Step.
- destruct(QRb.call_leaf _ _ _ _ _ _ Step Logic.I)as(-> & ->).
exact(Move(Yl last)last eq_refl eq_refl eq_refl Ready).
- exfalso;refine(YnX _ _ _ _ _ _ _ Step Here);vm_compute;reflexivity.
Qed.
End QaH2.

Module QdtZ.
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
Import QaIt Qbrp QY QTi Qxo Qyr Qqa QeX QjA QwF Qad Qae.
Open Scope N_scope.


 
Lemma Yip4 {F}(s:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a:
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->Yj s ev 136=Word tab ->
Yrn tab ok on oo ev stride oc ->
Ymt s tab ok on oo oc size stride ->
w2n a+8<=scratchStart ->
(record_word s tx msg a \/w2n hp<=w2n a) ->
YMc s tab stride a.
Proof.
intros(owns & Rt & Res)Ptr Pub(Lo & ON & NK & KT & _)R Low Case keys nodes ord cap K N O C Small.
pose proof R as(keys' & nodes' & ord' & pos & next & root & tag & cap' & (O' & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as <-.
rewrite(proj2 Ns)in N;injection N as <-.
rewrite(proj2 Os)in O;injection O as <-.
change(w2n Yy)with scratchStart in *.
destruct Place as[(Ek & En & Eo & Ec & Hn & _)|(Sk & KE & NO & top & Pt & End & Limit)].
- subst ok on oo oc;unfold Ysv;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
pose proof(Yc7 s hp top Ptr Pt)as Id;subst top.
assert(Seg:Yef s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _(conj eq_refl _))))))));lia. }
destruct(Res ev rec(or_introl eq_refl)_ _ Seg)as(Own & Above).
assert(Outside:w2n a+8<=w2n keys' \/w2n ord'+(cap'+1)*8<=w2n a).
{ destruct Case as[Old|Fresh];[|right;lia].
destruct(YgTP s bs tx msg fence first owns keys' _ Rt Own Above a Old);[left|right];lia. }
unfold Ysv;repeat split;lia.
Qed.
End QdtZ.

Module Qb3u.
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
Import QGw Qay7 QdtZ Qbrp QCq QcA QY QT QU Q9D Qae Qxo Qyr Qqa QZ QQ QeX QN QwF QhU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yip8 {F}(s x t:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key value ret:
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Yj s ev 136=Word tab ->Yrn tab ok on oo ev stride oc ->
Ymt s tab ok on oo oc size stride ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall a,YOS s tab a ->memory x a=memory s a) ->
mapped x ->Yf4 x ->
Ya x(strlit "t")tab ->Ya x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->
Yf4 t /\Yfe x t tx msg /\
(forall a,w2n ev<=w2n a ->memory t a=memory x a).
Proof.
intros Res H Msg Tx Pub Order R Step Dom Keep M(h & P & Lo & Max & A)T K V Run.
destruct(Step hp H)as(z & Z & Le & Cover).
pose proof(Yc7 x h z P Z)as Id;subst z.
assert(Rx:Ymt x tab ok on oo oc size stride).
{ apply(YSZ s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q & Q & Bound & _);pose proof(Yc7 s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ Bound Le)Max)). }
destruct(YF6(w2n h)x t _ M(ex_intro _ h(conj P(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(YYJ x t _ M(ex_intro _ h(conj P A))Run Logic.I)as(q & Q & Al);rewrite Pt in Q;injection Q as <-.
split;[exists top;exact(conj Pt(conj(N.le_trans _ _ _ Lo More)(conj Cap Al)))|].
split.
2:{ intros a High.
apply(YaqO x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- change(w2n Yy)with scratchStart;destruct Order as(Floor & O & N & Kt & Tab);lia.
- destruct Order as(Floor & O & N & Kt & Tab);unfold YEm,Ysv;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YaYT x t tx msg h top P Pt More D Byte).
intros a W.
assert(Bound:w2n a+8<=w2n h)by(apply(Ybxf x tx msg h P);[lia|lia|exact W]).
apply(YaUJ x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->Yj x tab off=Yj s tab off).
{ intros off Small;unfold Yj;apply Keep;left.
pose proof Order as(_ & _ & _ & _ & Room);pose proof(w2n_lt ev).
rewrite Yq by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
refine(Yip4 s ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a
Res H Pub Order R(N.le_trans _ _ _ Bound Max)_ keys nodes ord cap A1 A2 A3 A4 Small).
destruct(Cover a W)as[Old|Fresh];[now left|right;lia].
Qed.
End Qb3u.

Module QaEg.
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
Import QGw Qay7 Qb3u QHw QdP QcA QY QT QBm Qce Qap Qf7 QaE QBT QQ Qh3 Qab Qbq Qao QJ QeX QN Qa3 QcZ Qhz Qad Qam.
Open Scope N_scope.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Opaque evaluate Yi guestAst.

Example deletion_arguments:allcalls(strlit "htab_set")opcode=
[[Yf3 136;Var Local(strlit "originator");panLang.Const(n2w 1)]].
Proof. vm_compute;reflexivity. Qed.

Theorem YaNw {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret:
mapped h ->YD h ev ->YG ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Ycp s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->
forall a,Yxm s tab ev a ->memory x a=memory s a) ->
Yf4 x ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
Yf4 t /\Yfe x t tx msg /\
(forall a,w2n ev<=w2n a ->memory t a=memory x a).
Proof.
intros M Ev Fr Res H Msg Tx(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _)
Step Dom Keep Heap At Here(vs & Args & Look & Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YYK _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(Yfo _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdP.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yf3 136)=Some(ValWord d))in Arg.
rewrite(YeC x ev 136 tab Eu(Yca x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YFd s x y tx msg Step(YLg x y tx msg eq_refl eq_refl eq_refl))as Sy.
destruct(Yip8 s y t ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key(Word val)ret
Res H Msg Tx Pub Order R Sy Dom(fun a D=>Keep tab Pub a(or_intror(or_intror D)))Mu Heap T K V Run)as(Post & KeepR & High).
exact(conj Post(conj(Ygn x y t tx msg(Ygl x y tx msg eq_refl)KeepR)High)).
Qed.
End QaEg.

Module QahK.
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
Import Qbe QT QU Qan Qaj Qnl QQ QbZ Qab Qai QJ Qaa QN QdY QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.

Theorem YbB4 input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,YcL bs key ->
Ya en(strlit "addr")key ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Sep Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Ya4 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yeb en x bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl RM)as Tables.
pose proof(Yb9n input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first key
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P ltac:(lia)Tables Sponge eq_refl Sep B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(Yeb y);assumption.
Qed.
End QahK.

Module Qdt0.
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
Import QaA Qbgi QY QT QU QZ Qap QaE QdL QQ QeR Qac Qag QbW Qmy Qayq Qbf QaG QN Qaq QdY Qar QaO Qad Qeu Qbm QaT QeE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Lemma YlKR {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
List.In item warm ->
mapped s ->Yl en=Yl s ->Yl t=Yl fin ->
Ya en(strlit "t")(Yv item) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
YbS t bs tx ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Post Where M Entry Exit T K V Body Reads(_ & _ & Floor & Links).
assert(In:List.In item((old++fresh)++warm)).
{ apply in_or_app;auto. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Re:Ybb en hp item).
{ pose proof(Yki s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(YjU en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=YR bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YA b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YeZ _ _)(proj2(proj1 Group item In))b len Ob)Cell). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Exit,<-Entry;exact D).
assert(Byte:be t=be s)by(change(be(Yl t)=be(Yl s));rewrite Exit,<-Entry;exact B).
assert(Slots:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec Kind;assert(Small:record_offset spec<=64)by
(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];cbn;lia).
unfold Yj;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
refine(conj Post(conj Reads(conj(Yhg s t tx Floor Slots)_))).
intros spec Member;destruct(Links spec Member)as(h & r & Ph & Slot & Tr).
assert(PeerKeep:forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros b len a Seg Cell.
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya6 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
assert(Ne:Yv item<>Yv q).
{ intro E;apply(YadE(old++fresh)warm q item ND(in_or_app _ _ _(or_intror Iq))Where);symmetry;exact E. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YeZ _ _)Peer b len Seg)Cell).
}
destruct Post as(top & old' & fresh' & warm' & Stop & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx' & _ & Group' & _).
pose proof(Yed s t h r Tr Dom Byte PeerKeep)as New.
destruct(Ybg _ _ _ _ spec Tx' Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old'++fresh')++warm'))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite(Slots spec Member),Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Group' q I))as Ready.
pose proof(Ya6 t h top r q(proj1 New)Ready Same)as Id;subst q.
exists top,r;split;[exact Stop|rewrite Slots by assumption;exact(conj Slot(conj Ready(proj2 New)))].
Qed.

Lemma YlKQ {F}(s t:state 64 F)ev r addr ret bs pl rows n bo arr tx log builder msg fence first:
YG ev ->mapped s ->YD s ev ->Yj s ev 168=Word(Yv r) ->
Yj s msg 152=Word(Yv r) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
YbS t bs tx ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr M Act S168 S152 Addr E Post Reads Tables.
destruct(YbAW s t ev r addr ret Fr M Act S168 Addr E)
as[Frame|(entry & fin & rv & Start & End & T & K & V & SetCall)].
- exact(Yeb s t bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)Tables).
- destruct(proj1 Tables)as(hp & old & fresh & warm & Lay).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(Ybg _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre & item & rest & Eq & ((_ & Slot) & _)).
change(Yj s msg 152=Word(Yv item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YlKR s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ rv
Lay Post _ M Start End T K V SetCall Reads Tables).
rewrite Eq;apply in_elt.
Qed.
End Qdt0.

Module QbDa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QaCM Qdt0 QY QT QU Qan QcK QQ QbS QJ QnA QN QdY Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma YbXQ {F} (x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z:
mapped x ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
w2n YF<=w2n bs ->
Ya x(strlit "beneficiary")(ev+n2w 240)%w ->
QJ.entry_call x(strlit "warm_address")[Var Local(strlit "beneficiary")]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Ybu x bs pl rows n bo arr tx log builder msg fence first ->
Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mx Bx Floor Addr En Run Tables.
destruct(YcOm x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z
Mx Bx Floor Addr En Run)as(_ & _ & (Post & _ & Reads) & _).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct Bx as(N & Ix & LF & LH).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf x bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj x ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj x msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
refine(YlKQ y z ev a(ev+n2w 240)%w v bs pl rows n bo arr tx log builder msg fence first
Fr Mx Act S168 S152 eq_refl Run Post Reads _).
exact(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
Qed.
End QbDa.

Module Qcty.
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
Import Qi7 Qiw QT QU Qan Qvz Qnl QQ QbZ Qai Qao QJ Qag Qaa QN QdY QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S := (state 64 HostMemory).
Lemma YdrU input ctxt initial k(x z:S)key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot site x ->YJ site(strlit "get_account")[Var Local(strlit "originator")] ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped x ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->
Ya x(strlit "originator")key ->YcL bs key ->
w2n YF<=w2n bs ->
QJ.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D boot Visit Here U P M I Orig Key Floor En Call Time.
pose proof(YeP _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Orig;rewrite Orig in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
set(R:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first).
refine(YKR input ctxt initial k(Yh guestFn_get_account)c c z v R D Into
(reached_root _ _)(Yeb x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl I)
_ _ _ _ Call).
- intros u w Frame;exact(Yeb u w bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx HostMemory)Frame)(f_equal(@memaddrs 64 HostMemory)Frame)(f_equal(@be 64 HostMemory)Frame)).
- intros u((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Tables & Indexes & Ord & Links).
exact(YrL u w bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Ord Links).
- intros en last rv At Fr Ad A Opt.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
exact(Yb9n input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first key
D(Qaa.Yn _ _ _ _ _ _ Into At)U P ltac:(lia)A Floor(Ad key eq_refl)Key Opt).
Qed.
End Qcty.

Module Qdt1.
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
Import QjY QahK QbS9 QaCM QbDa Qcty QbzB Qaf6 Qiw QdP QT QU Qan QZ Qnl QQ QbZ Qa6 QbS Qab Qai Qao QJ Qac Qaa QN QdY Qa3 QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem Yitc input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped h ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yxz o ev msg bs ->w2n YF<=w2n bs ->Yah bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu h bs pl rows n bo arr tx log builder msg fence first ->
lreach opcode h site x ->YJ site(strlit "move_ether")args ->
Ybu x bs pl rows n bo arr tx log builder msg fence first /\
exists key,Ya x(strlit "originator")key /\YcL bs key /\
Ya x(strlit "beneficiary")(ev+n2w 240)%w /\YcL bs(ev+n2w 240)%w /\
args=[Var Local(strlit "originator");Var Local(strlit "beneficiary");Var Local(strlit "bal")].
Proof.
intros D boot Sys Hit U P M Eq B Loc Floor Order Time Init At Here.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya4 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
split.
2:{ destruct(YcOh input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here(or_intror(or_introl eq_refl)) (Early _ _ At))
as(y & key & _ & _ & Addr & Orig & Key & _ & Next).
exists key;refine(conj _(conj Key(conj _(conj Sep _)))).
- unfold Ya;rewrite(YiQ(strlit "originator")Y08 y site x ltac:(vm_compute;reflexivity)Next);exact Orig.
- unfold Ya;rewrite(YiQ(strlit "beneficiary")Y08 y site x ltac:(vm_compute;reflexivity)Next);exact Addr.
- pose proof(Yfo _ _ _ _ _ _ At Here)as Arg.
destruct Arg as[<-|[]];reflexivity. }
refine(Yhjl h x ev bs pl rows n bo arr tx log builder msg fence first site args M
(proj1(proj1(proj1(proj2(proj2 B)))))Fr Init _ At Here).
clear At Here x site args.
intros site x f args body ls rt z v At Here Name En Call Tables.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Into)R Call)). }
destruct Name as[<-|[<-|[<-|[]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
exact(YbXQ x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables).
- destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_ & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
exact(YbB4 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl
(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
- destruct(YcOh input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl) (Early _ _ At))
as(y & key & _ & _ & Addr & Orig & Key & _ & Next).
assert(Ax:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(YiQ(strlit "originator")Y08 y site x ltac:(vm_compute;reflexivity)Next);exact Orig. }
assert(Args:args=[Var Local(strlit "originator")]).
{ pose proof(Yfo _ _ _ _ _ _ At Here)as Arg;destruct Arg as[<-|[<-|[]]];reflexivity. }
subst args.
exact(YdrU input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D(Yn _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
Qed.
End Qdt1.

Module QTC.
Import Ast.
Import QT Qbk Qs2 Qba.
Example move_initialized:
Ye0 Yd6 ProofBatch0086.Qs2.YZE ProofBatch0086.Qs2.YaiN(Yh guestFn_move_ether)=false.
Proof. vm_compute;reflexivity. Qed.
End QTC.

Module Qbcf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QT QCT QBZ QU QaD QQ Qa6 Qab QJ QeR QaDR QaG Qaq QdY Qaz Qby Qeu Qng QaT QAy QaJe.
Open Scope N_scope.

Local Abbreviation move_body := (Yh guestFn_move_ether).
Local Abbreviation copy_body := (Yh guestFn_acct_copy).
Local Abbreviation commit := (Yh guestFn_modify_state_commit).

Import Parameters.

Theorem Ya25 {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya en(strlit "addr")address ->Yol tx address ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YA msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(YgWN en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yx3 en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.

Theorem YlBJ {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Yol tx sender ->Yol tx recipient ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\ forall a,YA msg 176 a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout & Indexes & Floor & Links).
pose proof(Ym2 en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,Ya z(strlit "addr")address /\Yol tx address).
{ destruct(YND en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address & Addr & Range).
destruct(Ya25 z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)
as(New & NewIndexes & NewFloor & NewLinks & _ & Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))Message).
Qed.
End Qbcf.

Module QcZO.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import QaA Qbb QY QT QBZ QU Qan Qaj Qnl QaI QQ Qab Qai Qbn QJ QbW QaG Qaq QdY Qar QG QaO Qad Qbm Qcd.
Open Scope N_scope.

Local Abbreviation optional := (Yh guestFn_get_account_optional).

Local Lemma block_read_table_after_record {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp row:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yaj s bs 72(Yv row) ->YaM s hp row ->
w2n bs+80<=w2n(Yv row).
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & Group & _ & Bounds)
Heap Slot Linked.
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
assert(Member:List.In YaC(block_rows++[YaC]))
by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block Member)
as(pre & chosen & post & Old & ((_ & Cell) & _)).
assert(InRow:List.In chosen((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready & Apart).
assert(Same:chosen=row).
{ apply(Ya6 s hp hp chosen row Ready(proj1 Linked));change(Yj s bs 72=Word(Yv chosen))in Cell;
pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:YR bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybp;right;right;right;right;right;auto. }
assert(Head:YV row(Yv row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold YS in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.

Theorem YezX input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start optional s ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
w2n YF<=w2n bs ->Ya s(strlit "addr")addr ->YcL bs addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first /\
forall a,YA msg 176 a ->memory t a=memory s a.
Proof.
intros D start At Releases Saved Low Live Sponge Key KeyRange Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & _).
assert(TxRange:Yol tx addr).
{ destruct KeyRange as[Older|High];[left;lia|right;exact High]. }
refine(YkQu input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr
D At Releases Saved Low Live Sponge Key _ _ Run).
- intros u cap row Ready _ Slot _ Width;left;rewrite Width.
destruct TxRange as[Older|High];[left;left|right;exact High].
pose proof(proj1(proj2(proj2 Ready)) (Build_record_table 8 20 24 32)
(Yv row)(or_introl eq_refl)(proj2 Slot));lia.
- intros u cap row _ Ready Heap Slot Linked Width.
left;rewrite Width.
destruct KeyRange as[Older|High];[left;left|right;exact High].
pose proof(block_read_table_after_record u bs pl rows n bo arr tx log builder msg fence first cap row
(proj1 Ready)Heap Slot Linked);lia.
Qed.
End QcZO.

Module QcZP.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QOm Qbcf QcZO QT QBZ QU Qc5 Qqa Qan Qaj Qvz Qnl QaD QQ QbZ Qa6 QeV Qa22 Qab Qai Qd7 Qaf QJ Qaa QN Qaq QdY QG Qaz Qby Qbo Qam Q1m.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\Yeu get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Theorem YgaV input ctxt initial k en fin value lower a
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YA msg 176 a ->R fin /\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Cell.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\ memory x a=memory en a).
assert(Range:forall addr,YcL bs addr ->Yol tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YaZr en fin P value M(conj Live eq_refl));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables & Word);split.
+ exact(Yeb x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ now rewrite(f_equal fst Same:memory y=memory x).
- intros x((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My((Tables & Idx & Floor & Links) & Word)Frame Upper _ _;split.
+ exact(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ destruct Tables as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & End & Limit & _).
pose proof(Yc7 x hp h(table_heap_before _ _ _ _ Frame)Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame a);[exact Word|unfold YA in Cell;lia].
- intros site args Here x body ls rt r y At(Tables & Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcG x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
assert(Out:R y /\forall p,YA msg 176 p ->memory y p=memory z p).
{ refine(YkPj input ctxt initial k move en z y v bs pl rows n bo arr tx log builder msg fence first
D Root(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)
(Yeb x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)Sponge _ Run).
intros u t val Visit Ready Read.
pose proof(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Visit Whole Read))as Time.
destruct(Yffg en u sender recipient(proj1 M)Visit Sender Recipient)as[From|To].
- exact(YezX input ctxt initial k u t val lower bs pl rows n bo arr tx log builder msg fence first sender
D(Yn _ _ _ _ _ _ Root Visit)Releases Saved Time Ready Sponge From SenderRange Read).
- exact(YezX input ctxt initial k u t val lower bs pl rows n bo arr tx log builder msg fence first recipient
D(Yn _ _ _ _ _ _ Root Visit)Releases Saved Time Ready Sponge To RecipientRange Read). }
exact(conj(proj1 Out)(eq_trans(proj2 Out a Cell)Word)).
- intros u last rv Seen(Ready & Word)Run.
destruct(YlBJ en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New & Upper).
exact(conj New(eq_trans(Upper a Cell)Word)).
Qed.
End QcZP.

Module Qctz.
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
Import Qi7 QdV QaB Qbzv Qa1U Qctx Qcp Qas QT QU Qan Qaj QRr Qg6 QMX QQ QbZ Qsk Qn5 QKg Q0P Qab Qai Qip QJ Qac Qaa Qbf QaG QKO QN QG QaO Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).

Definition YaHr(s t:state 64 F):=RM t /\Yahi s t tx msg.
Lemma YbZE(s t:state 64 F):RM s ->Yl t=Yl s ->YaHr s t.
Proof. intros R E;exact(conj(proj1(YaQw bs pl rows n bo arr tx log builder msg fence first s t R E))(Yb8i s t tx msg E)). Qed.
Lemma YbHj(s u t:state 64 F):YaHr s u ->YaHr u t ->YaHr s t.
Proof. intros(_ & A)(B & C);exact(conj B(YbNw s u t tx msg A C)). Qed.
Lemma YcRy(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YaHr s t.
Proof. intros A B H D E Keep;exact(conj B(Ybjv s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma Yf2a phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->
YaHr s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(Ycw0 bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T & _) & K).
split;[split;[exact T|]|exact K].
exact(YgO5 s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key
R T(or_introl eq_refl) (or_introl eq_refl)M A Run).
Qed.
Local Abbreviation Q:=YaHr.
Local Abbreviation Move:=YbZE.
Local Abbreviation Join:=YbHj.

Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma YiS2(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(YhW s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(Y5F mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(Yanh mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(conj Tz(YgO4 mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.

Lemma Yf2b(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Ymp(Yh guestFn_get_account_optional)).
destruct(YaB(YdR 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(Yf2a true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(YX0 s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(Yf2a false mark marked key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C & _).
pose proof(YX0 mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(YhW u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YiS2 marked last key value AtBlock(proj1 C)BlockZ
(YCw mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.

Theorem YiSV input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YaHr bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YKR input ctxt initial k(Yh guestFn_get_account)s s t ret
(YaHr bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(YbZE bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(YbHj bs pl rows n bo arr tx log builder msg fence first s u v A
(YbZE bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YHi u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(YbHj bs pl rows n bo arr tx log builder msg fence first s u v A
(YcRy bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(YbHj bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(Yf2b bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _
en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(YhW s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(YcRy bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
End Qctz.

Module Qavl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QaA QaTf Qay7 Qctz Qbb QT QU Qax Qan Qcu QbO Qnl Qhk QaI Qa9 QfC Qai Qf1 Qbn Qaf QJ QeR QbW Qcm Qaf3 QaG QN QdY Qar QG QaO Qad Qbm QaT Qcd.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Lemma transfer_low_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YbS s bs tx ->w2n key+27<=w2n bs+80 ->YdQ s bs tx key.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybp;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaP s base)specs items ->List.In spec specs ->
Yaj s base(record_offset spec)(Yv q) ->YaM s hp q ->Yas q=20 ->Y5y hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybg s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(Ya6 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaC])old YaC b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.

Local Abbreviation account:=(Yh guestFn_get_account).
Local Example account_heap_checked:YjK[]account=true /\YhO account=true /\
excludes_site YlV Yl9 account=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ybdb input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start account s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->Ya s(strlit "addr")key ->YcL bs key ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
covered_step s t tx msg.
Proof.
intros D start At U P Run Time Floor Addr Range(R & Ix & _ & Links).
assert(Mode:YdQ s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(YfL s bs tx key Ix Mode)as(Tx & Bl).
destruct(YiSV input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Floor key Tx Bl Addr R)as(_ & Frame).
destruct R as(hp & _ & _ & _ & H & _ & Hi & _).
destruct account_heap_checked as(Marks & Pure & No).
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ At)as C.
destruct(Yhk account s t(w2n hp)ret C Marks Pure No
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(top & Pt & Le & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Y20 s t tx msg hp top H Pt Le Dom Byte(marked_links s tx Links)Frame).
Qed.
End Qavl.

Module Qdt2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qay7 Qa1U Quw QY QT QU Qqa QZ QnD QQ Qgr Qa9 QbW Qjo Qe0 QkQ QaG QcYA QaxT QN Qaq Qar QaO Qad QaT Qcd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Theorem YicJ {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->
mapped s ->Ya s(strlit "t")(Yv r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
record_offset spec<>24 ->record_offset spec<>56 ->YfO s tx ->covered_step s t tx msg.
Proof.
intros R Layout Member Slot Linked Ptr Map T Run Diff24 Diff56 Links.
pose proof(proj1 Map)as Code.
destruct(YgXk s t bs pl rows n bo arr tx log builder msg fence first
hp spec r ret Layout Member Slot Linked Ptr Map T Run)as(Post & Cells & _).
assert(Stop:Yo t hp)
by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(Y20 s t tx msg hp hp Ptr Stop(N.le_refl _)Domain Byte Links _).
refine(YdQm s t bs pl rows n bo arr tx log builder msg fence first Post Domain Byte _ _ _).
- destruct(Yadt s t hp r ret(proj1 Linked)(proj2 Linked)Code T Run)as(Deleted & _).
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,Yo s frontier ->
YaP s tx spec row ->Ybb s frontier row ->
YWK t frontier(Yv row)(Yas row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
pose proof(Yc7 s hp frontier Ptr Heap)as Id;subst frontier.
destruct Bind as((_ & Cell) & _ & _).
assert(Eq:row=r)by(apply(Ya6 s hp hp row r Ready(proj1 Linked));congruence).
now subst row. }
destruct(Ycz6 s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec(Yv r)ret Layout Member Slot Map T Run Contents)as(_ & Keep & _).
destruct Layout as(h & old & fresh & warm & _ & _ & _ & _ & _ & Floor & Top & Fit & _).
unfold Yj;apply(Keep fence(w2n first-w2n fence));[right;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- intros peer Kind;apply Cells;destruct Kind as[->| ->];cbn;lia.
- intros peer Kind cap other Heap Other Row b len a Seg Cell.
pose proof(Yc7 s hp cap Ptr Heap)as Id;subst cap.
assert(InPeer:List.In peer tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
assert(Different:peer<>spec)by(intro Eq;subst spec;destruct Kind as[->| ->];[apply Diff24|apply Diff56];reflexivity).
assert(Apart:Yat(YV other)r).
{ exact(Ya84 s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
apply(Yu7 s t r hp ret(proj1 Linked)Code T Run).
intros(addr & size & Target & CellIn).
pose proof(Apart b len addr size Seg Target)as Disjoint.
unfold YS in Disjoint;unfold YA in *;lia.
Qed.
End Qdt2.

Module QbJ4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import QaA QaTf Qdt2 Qay7 Qbrq QY QT QP5 QaD Qge QQ QPV Qab Qbn QJ QeR Qag QbW QaGw QaG QQ3 Qar QaO Qad Qeu Qng QaT Qcd.
Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation journal_del := (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem Yeko {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbS s bs tx ->YbT s tx ->
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
covered_step s t tx msg.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YVF en s tx(proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(Yayf clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(YLg s t tx msg Early Domain Byte).
- assert(Frame:YwP s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;unfold Ybp;right;right;right;left;right;split;reflexivity. }
destruct(YSg s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YH Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(Yx9 z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Selected:YaM z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h & current & H & Current & Linked).
change(Yj z tx 32=Word(Yv current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya6 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(YFd s z t tx msg _(YFd z last t tx msg _
(YLg last t tx msg(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)))).
+ refine(Y20 s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(Ybxd s z bs pl rows n bo arr tx log builder msg fence first hp log YH
Layout Tables Ptr Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia))).
+ exact(YicJ z last bs pl rows n bo arr tx log builder msg fence first stop storage_outer_row row value
Tables Member Slot Selected Stop M T Eval ltac:(discriminate)ltac:(discriminate)
(marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))).
Qed.
End QbJ4.

Module QNR.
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
Import QDM Qqa Qv3 Qac Qag QaR Qaq Qbo.
Import Qay7 QAs.
Open Scope N_scope.

Definition YKi {F}(s t:state 64 F)bs tx msg fence first :=
covered_step s t tx msg /\Yrk s t bs tx msg fence first.

Lemma YuU {F}(s t:state 64 F)bs tx msg fence first:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
YKi s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(YLg s t tx msg D A B)(YaoI s t bs tx msg fence first D A B)).
Qed.

Lemma YCu {F}(s x t:state 64 F)bs tx msg fence first:
YKi s x bs tx msg fence first ->YKi x t bs tx msg fence first ->
YKi s t bs tx msg fence first.
Proof.
intros(C & R)(E & S);exact(conj(YFd s x t tx msg C E)(Ypv s x t bs tx msg fence first R S)).
Qed.
End QNR.

Module QVT.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import QaA QAs Qb9 QY QT QDp QU Qqa QaD Qge QQ Qgr QPV QOR Qab Qbn QJ QeR QbW Qh5 Q81 Qie QXG QaG QHK QQ3 Qaq Qar QaO Qad Qeu Qng QaT Qcd Qae.
Open Scope N_scope.


Lemma Yb8M {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->YwP s t hp log ->
Yrk s t bs tx msg fence first.
Proof.
intros R H T Al Span Before After BG TG D B Write X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY s bs tx msg fence first base X R RX)as Tables.
assert(J:O log YH).
{ left;unfold base;left;left;unfold Ybp;right;right;right;left;right;split;reflexivity. }
split.
- apply(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
exact(YU5 s t bs tx msg fence first hp stop O log Tables H T Al Span Before After J BG TG D B Write).
- intros b len I L p W.
destruct RX as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Yc7 s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_ & _ & End);unfold YA in W;apply Write;lia.
Qed.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation jset := (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.
Theorem YeZF {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbS s bs tx ->YbT s tx ->
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached commit en jset s ->
(forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yv row) ->Ybb z hp row ->
Ya z(strlit "key")key ->Yas row=20 ->w2n tx+72<=w2n(Yv row) ->
YLE z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
Yrk s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(YyG en s tx(proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(YCk jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\YbS z bs tx).
{ apply(YahA s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;unfold Ybp;right;right;right;left;right;split;reflexivity. }
destruct(YSg s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YH Tables Ptr Stop(proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Yx9 z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Size:Yas row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yv row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaM z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(Yj z tx 16=Word(Yv current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya6 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
refine(Ypv s z t bs tx msg fence first _(Ypv z last t bs tx msg fence first _
(Yu6 last t _ _ _ _ _ End))).
- refine(Yb8M s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Query as[Q|Q].
+ destruct(YaCO z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(Yd4 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
+ destruct(YdKl false z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_ & _ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(Yd4 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End QVT.

Module Qbds.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import QaA QVT QAs Qb9 QY QT QP5 QaD Qge QQ Qgr QPV Qab Qbn QJ QeR QbW Qh5 Qbls QaGw QaG QQ3 Qar QaO Qad Qeu Qng QaT Qcd.
Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation journal_del := (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem YkGj {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbS s bs tx ->YbT s tx ->
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
Yrk s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YVF en s tx(proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(Yayf clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(YaoI s t bs tx msg fence first Early Domain Byte).
- assert(Frame:YwP s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;unfold Ybp;right;right;right;left;right;split;reflexivity. }
destruct(YSg s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YH Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(Yx9 z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Selected:YaM z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h & current & H & Current & Linked).
change(Yj z tx 32=Word(Yv current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya6 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(Ypv s z t bs tx msg fence first
(Yb8M s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)
(Ypv z last t bs tx msg fence first _(Yu6 last t _ _ _ _ _ Exit))).
intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY z bs tx msg fence first base X Tables RX)as Group.
destruct(YbxN z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_outer_row(Yv row)value O(fun b len I=>or_introl I)
Group Member Slot M T Eval)as(Post & Saved & _).
+ intros _ h r H Bind ReadyR.
destruct Bind as((_ & Cell) & _ & _).
change(Yj z tx 32=Word(Yv r))in Cell.
rewrite Slot in Cell;injection Cell as Id.
assert(Eq:r=row)by(exact(Ya6 z h stop r row ReadyR Ready(eq_sym Id))).
subst r;exact(proj2 Selected).
+ split;[exact(Yd4 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Saved ptr len p(or_intror I)W).
Qed.
End Qbds.

Module QaAE.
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
Import Qi7 QaA Qavl QAs Qb9 QT QU Qan Qaj Qnl Qhk QMX QQ QbZ Qsk Qn5 QTy Qab Qai QJ Qh5 Qaa QKX QaG QaR QKO QN Qaq QdY QG Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.



Theorem YbKW input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yrk s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: YFA(Yh guestFn_get_account_optional)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW(Rm & Ro & Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(Y0k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yaa4 en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)
as(Post & Own & Keep).
split;[exact(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros b len I After a Word;apply Keep;split.
- pose proof RX as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _);unfold YA in Word;lia.
- exists b,len;exact(conj(or_intror I)Word).
Qed.

Theorem YcGz input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yrk s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run)
as(Post & Own & Keep).
split;[exact(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros b len I After a Word;apply Keep;split.
- pose proof RX as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _);unfold YA in Word;lia.
- exists b,len;exact(conj(or_intror I)Word).
Qed.

Theorem Yaf3 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->Ya s(strlit "addr")key ->YcL bs key ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Yrk s t bs tx msg fence first.
Proof.
intros D start At U P Run Time Floor Addr Range(R & Ix & _ & Links).
assert(Mode:YdQ s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(YfL s bs tx key Ix Mode)as(Tx & Bl).
exact(YcGz input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Floor key Tx Bl Addr R).
Qed.
End QaAE.

Module Qa06.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import QaTf QbJ4 Qay7 QY QT QaQ9 QaD QQ Qa6 QJz QeR Qac Qag QaG Qaz QaZ4 Qby QaO Qeu Qng QaT QAy.
Import QNR QAs Qbds QVT QaAE.
Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation journal_del := (Yh guestFn_jdel).

Theorem YaqE {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
YKi en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\YbS st bs tx /\YbT st tx /\
(forall spec,List.In spec tx_rows ->YfH st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables & Indexes & Ordered & Linked);split.
- exact(Yz3 u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(YDv u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(Yhg u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(YAf u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yatm en t ret(proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(YuU en t bs tx msg fence first Early Domain Byte).
- destruct(YR3 en caller(YHn)(strlit "jdel")Y4w
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
destruct(Same caller z(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)
(f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(Ym2 en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(YCu en caller t bs tx msg fence first _(YCu caller z t bs tx msg fence first _
(YCu z last t bs tx msg fence first _(YuU last t bs tx msg fence first(f_equal(@Yx F)Exit)
(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit))))).
+ exact(Yh30 en caller YHn(strlit "jdel")Y4w
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+ exact(YuU caller z bs tx msg fence first(f_equal(@Yx F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
+ exact(conj(Yeko en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)
(YkGj en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End Qa06.

Module QbzC.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import QaA QaTf Qay7 Qbrq QY QT QDp QU QaD QQ Qgr QPV Qab Qbn QJ QeR Qag QbW Qie QXG QaG QHK QQ3 Qar QaO Qad Qeu Qng QaT Qcd.
Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation jset := (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.
Theorem YdoW {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbS s bs tx ->YbT s tx ->
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached commit en jset s ->
(forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yv row) ->Ybb z hp row ->
Ya z(strlit "key")key ->Yas row=20 ->w2n tx+72<=w2n(Yv row) ->
YLE z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
covered_step s t tx msg.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(YyG en s tx(proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(YCk jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\YbS z bs tx).
{ apply(YahA s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;unfold Ybp;right;right;right;left;right;split;reflexivity. }
destruct(YSg s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YH Tables Ptr Stop(proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Yx9 z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Size:Yas row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yv row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaM z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(Yj z tx 16=Word(Yv current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya6 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
destruct(Yb9U z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(top & target & Pt & Le & _ & _ & _ & TablesLast & _).
refine(YFd s z t tx msg _(YFd z last t tx msg _
(YLg last t tx msg(f_equal(@Yx F)End)(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)))).
- refine(Y20 s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(Ybxd s z bs pl rows n bo arr tx log builder msg fence first hp log YH
Tables(proj1 Layout)Ptr Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
- destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
refine(Y20 z last tx msg stop top Stop Pt(proj1 Le)D B
(marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))_).
exact(Yc4H z last bs pl rows n bo arr tx log builder msg fence first account_row _ key value rv
(proj1 Layout)TablesLast Member ltac:(discriminate)ltac:(discriminate)Slot MapZ Tab Key Value Eval).
Qed.
End QbzC.

Module QbOJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Qa06 QbzC Qay7 QY QT Qa9A QU QaD QQ Qa6 Qab QJz QJ QeR Qac Qag Qei QaDR QaYM QaG QHK QN Qar Qaz Qby QaO Qad Qeu Qng QaT QAy.
Import QNR QAs Qbds QVT QaAE.
Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation jset := (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.


Theorem YicI {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->
reached jset before(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yv row) ->Ybb z hp row ->
Ya z(strlit "key")key ->Yas row=20 ->w2n tx+72<=w2n(Yv row) ->YLE z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
YKi en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\YbS st bs tx /\YbT st tx /\
(forall spec,List.In spec tx_rows ->YfH st tx spec) /\
YKi en st bs tx msg fence first).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables & Indexes & Ordered & Linked & Cov).
refine(conj(Yz3 u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj(YDv u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _(conj _(YCu en u v bs tx msg fence first Cov(YuU u v bs tx msg fence first Data Dom Byte)))))).
- apply(Yhg u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YAf u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:YwI commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Cov).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(YaDM en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & NewIndexes & NewOrder & NewLinks & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YCu en u v bs tx msg fence first Cov _))))).
exact(conj(YdoW en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)
(YeZF en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y13 u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YCu en u v bs tx msg fence first Cov _))))).
exact(YaqE u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(YYz en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(YuU en en bs tx msg fence first eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.
End QbOJ.

Module Qbif.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QbOJ Qay7 Qbcf QT QCT QBZ QU QaD QQ Qa6 Qab QJ QeR QaG QdY Qaz Qby Qeu Qng QaT QAy QaJe.
Import QNR QAs Qbds QVT QaAE.
Open Scope N_scope.

Local Abbreviation move_body := (Yh guestFn_move_ether).
Local Abbreviation copy_body := (Yh guestFn_acct_copy).
Local Abbreviation commit := (Yh guestFn_modify_state_commit).

Import Parameters.

Theorem YbEH {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya en(strlit "addr")address ->Yol tx address ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
YKi en t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(YicI en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yx3 en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.

Theorem YicQ {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Yol tx sender ->Yol tx recipient ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\ YKi z t bs tx msg fence first.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout & Indexes & Floor & Links).
pose proof(Ym2 en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,Ya z(strlit "addr")address /\Yol tx address).
{ destruct(YND en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address & Addr & Range).
destruct(Ya25 z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)
as(New & NewIndexes & NewFloor & NewLinks & _ & Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))
(YbEH z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)).
Qed.
End Qbif.

Module QcZQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QaTf Qavl Qay7 Qbif Qa1U QT QBZ QU Qc5 Qan Qaj Qvz Qnl QaD QcsP QQ QbZ Qa6 QeV Qa22 Qab Qai Qd7 Qaf QJ Qaa QN QdY QG Qaz Qby Qam Q1m.
Import QNR QAs Qbds QVT QaAE.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\Yeu get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Theorem YfIC input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
R fin /\YKi en fin bs tx msg fence first.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\ YKi en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->Yol tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YaZr en fin P value M(conj Live(YuU en en bs tx msg fence first eq_refl eq_refl eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables & Word);split.
+ exact(Yeb x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ exact(YCu en x y bs tx msg fence first Word(YuU x y bs tx msg fence first Same Domain Byte)).
- intros x((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My((Tables & Idx & Floor & Links) & Word)Frame Upper _ _;split.
+ exact(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ pose proof(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YCu en x y bs tx msg fence first Word(conj _(Yxg x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Old].
refine(Y20 x y tx msg hp top Ptr Pt(proj1 Span)
Dom Byte(marked_links x tx Links)_).
exact(Ybjv x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)
Ptr Dom Byte(fun a _=>Old a)).
- intros site args Here x body ls rt r y At(Tables & Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcG x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
split.
+ exact(Yez8 input ctxt initial k en fin _ lower site args
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low
Sponge Sender Recipient SenderRange RecipientRange Here x _ ls rt _ y At Tables Enter Run Flow).
+ assert(Seen:reached move en account z)by exact(YbQ _ _ _ _ _ _ _ _ _ At Here Enter).
assert(Key:exists key,Ya z(strlit "addr")key /\YcL bs key).
{ destruct(YSL en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(key & Addr & Range0).
refine(YCu en x y bs tx msg fence first Word(YCu x z y bs tx msg fence first(YuU x z bs tx msg fence first eq_refl eq_refl eq_refl)_)).
exact(conj(Ybdb input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Root Seen)Releases Saved Run
(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Seen Whole Run))Sponge Addr Range0
(Yeb x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))
(Yaf3 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Root Seen)Releases Saved Run
(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Seen Whole Run))Sponge Addr Range0
(Yeb x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))).
- intros u last rv Seen(Ready & Word)Run.
destruct(YicQ en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New & Upper).
exact(conj New(YCu en u last bs tx msg fence first Word Upper)).
Qed.
End QcZQ.

Module QciH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QJn QGw QTC QcZP Qht QeH QcA QT Qah QU Qau QZ QaU Qaj Qba Qnl QaD Qzu Qb4 Qbk QQ Qa6 Qai Qc8 Qaf Qs2 QJ QN Qaq QdY QG Qaz Qby QaT.
Import Qay7 QcZQ.
Import Q97 Qn5.
Import QNR.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.


Theorem YjJO input ctxt s0 k lower en v t bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start move en ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
Yf4 t /\Ybu t bs pl rows n bo arr tx log builder msg fence first /\YKi en t bs tx msg fence first /\Yfe en t tx msg /\
(forall p,scratchStart<=w2n p ->YQ3 move en p ->memory t p=memory en p).
Proof.
intros D start U P Pro Whole Cut Live Journal Sender Recipient SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(buf & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
assert(Cell:YA msg 176(msg+n2w 32)%w).
{ unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(YgaV input ctxt s0 k en t v lower _ block pl rows n bo arr tx j builder msg fence first
sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR RR Order Buf Before BeforeTx Log Cap0 Cell)
as((Post & _ & _ & Fields) & Same).
split.
- destruct Post as(hp & _ & _ & _ & H & A & L & BT & TF & FM & MF & FH & _).
exists hp;split;[exact H|split;[change(2701132496<=w2n block)in Sponge;unfold sourceBase;lia|auto]].
- destruct(YfIC input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first
sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR RR Order Buf Before BeforeTx Log Cap0)as(Tables & Cov).
split;[exact Tables|split;[exact Cov|]].
split.
2:{ intros p High Witness.
exact(proj2(YgaR input ctxt s0 k en t v lower p block pl rows n bo arr tx j builder msg fence first
sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR RR Order Buf Before BeforeTx Log Cap0 High Witness)). }
split;[exact Same|intros _;split;apply Fields;cbn[QaT.tx_rows List.In];tauto].
Qed.
End QciH.

Module QbwG.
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
Import QjY QGw Qbce QauF Qdt1 QciH Qaf6 Qvg Quw Qiw QeH Qas QcA QT Qah QU Qan QaK Qba QQ Qa6 Qab Qai Qao QJ Qac Qag Qaa QN QdY Qa3 QG.
Import Qay7.
Import Qn5.
Import QNR.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem destruct_move_site input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Yxz s ev msg bs ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yf4 z /\Ybu z bs pl rows n bo arr tx log builder msg fence first /\YKi x z bs tx msg fence first /\Yfe x z tx msg /\
(forall p,scratchStart<=w2n p ->YQ3 body(set_locals ls(dec_clock x))p ->memory z p=memory x p).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeb s h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(Yitc input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))as Visit.
destruct(YjJO input ctxt initial k lower y v z bs pl rows n bo arr tx log builder msg fence first key(ev+n2w 240)%w
D U P Visit Call Bound(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl SR RR)as(Range & Tables & Cov & Records & High).
exact(conj Range(conj Tables(conj(YCu x y z bs tx msg fence first(YuU x y bs tx msg fence first eq_refl eq_refl eq_refl)Cov)
(conj(Ygn x y z tx msg(Ygl x y tx msg eq_refl)Records)High)))).
Qed.

Theorem Yisr input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Yxz s ev msg bs ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YJ site f args ->
Yf4 x ->Yfe s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yf4 z /\Yfe s z tx msg) ->
evaluate(Yz,s)=(None,t) ->Yfe s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Writers Run.
refine(Yisq input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(destruct_move_site input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound)as(Range & _ & _ & Records & _).
exact(conj Range(Ygn s x z tx msg Rx Records)).
Qed.

Theorem Yitb input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yxz s ev msg bs ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq4 msg tx s ->YfO s tx ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YJ site f args ->
Yf4 x ->Yfe s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yf4 z /\Yfe s z tx msg) ->
evaluate(Yz,s)=(None,t) ->Yfe s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links.
destruct(Y5C base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init & Journal).
exact(Yisr input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal).
Qed.
End QbwG.

Module QcGY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QGw QHw Qbrp Qiw Qlb QcA QT Qah Qax Qce Qqa Qap QaE Qaj Qcu QbO Qct QQ QfC QxN Qab Qf1 Qao QJ Qaa QN Qa3 QG Qad Qcd Qae.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Definition emit_site(q:prog 64):=match q with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.
Local Example heap_checks:forallb(YaE emit_site Qct.writer_family)(functions guestAst)=true /\
YjK[]opcode=true /\YhO opcode=true /\excludes_site YlV Yl9 opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YisK {F}(h x:state 64 F)hp q args:
mapped h ->Yo h hp ->w2n hp<=w2n Yy ->
lreach opcode h q x ->YJ q(strlit "emit_transfer_log")args ->
forall stop,Yo x stop ->w2n hp<=w2n stop.
Proof.
intros M H Hi Trail Here stop Stop.
destruct heap_checks as(Table & Marks & Pure & NoInit).
assert(NoReset:forall p y argv,reached opcode h p y ->YJ p(strlit "mem_init")argv ->False).
{ intros p y argv Visit In;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 M)NoInit Visit)as Off.
destruct p;cbn[YJ]in In;try contradiction;destruct In as[-> _];discriminate Off. }
assert(Mark:emit_site q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(Ym0 opcode h(w2n hp)(proj1 M)NoReset emit_site Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))q x(Yac _ _ _ _ Trail)Mark)as(u & Ptr & Bound).
rewrite(Yc7 x u stop Ptr Stop);exact(proj1 Bound).
Qed.

Lemma Yeok input ctxt s0 k h x z hp ev tx msg q args body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start opcode h ->YG ev ->YD h ev ->
Yo h hp ->w2n hp<=w2n Yy ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
lreach opcode h q x ->YJ q(strlit "emit_transfer_log")args ->
Yf4 x ->
Yiy x ev(fun p=>record_word x tx msg p \/p=(ev+n2w 88)%w) ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Yf4 z /\Yfe x z tx msg.
Proof.
intros D start Root Fr Ev H Max Msg Tx Trail Here Range Layout En Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(Yac _ _ _ _ Trail)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs At))Ev)as Ex.
pose proof(YisK h x hp q args Mh H Max Trail Here)as Floor.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
assert(Fit:forall top,Yo y top ->w2n msg+176<=w2n top /\w2n tx+72<=w2n top).
{ intros top Ptr;specialize(Floor top Ptr);lia. }
assert(Back:forall p,record_word y tx msg p ->record_word x tx msg p).
{ intros p[A|(spec & Kind & [Slot|(top & r & base & len & Hp & Slot & Tr & Seg & Cell)])].
- now left.
- right;exists spec;auto.
- right;exists spec;split;[exact Kind|right].
exists top,r,base,len;exact(conj Hp(conj Slot(conj(Yhs y x top r eq_refl eq_refl eq_refl Tr)(conj Seg Cell)))). }
assert(Ly:Yiy y ev(fun p=>record_word y tx msg p \/p=(ev+n2w 88)%w)).
{ destruct Layout as(l & data & n & cap & Slot & Vec & Low & Gap & Pos & Size & End & Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros p[W|R];apply Clear;auto. }
destruct(YizY input ctxt s0 k y z ev tx msg v D M(Yn _ _ _ _ _ _ Root Into)
Fr Ex Range Fit Ly Call)as(Post & Keep).
exact(conj Post(Ygn x y z tx msg(Ygl x y tx msg eq_refl)Keep)).
Qed.
End QcGY.

Module QcZR.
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
Import QaTf Qay7 Qa1U QT Qax Qcu QbO QQ QfC Qf1 Qac Qcm QN QdY Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Local Abbreviation warm:=(Yh guestFn_warm_address).
Local Abbreviation alive:=(Yh guestFn_is_account_alive).
Local Example checks:forall p,p=warm \/p=alive ->
YjK[]p=true /\YhO p=true /\excludes_site YlV Yl9 p=true.
Proof. intros p[->| ->];vm_compute;repeat split;reflexivity. Qed.

Lemma YdoZ(x y z:S)p v bs pl rows n bo arr tx log builder msg fence first:
p=warm \/p=alive ->mapped x ->Yl y=Yl x ->
Ybu x bs pl rows n bo arr tx log builder msg fence first ->
evaluate(p,y)=(Some(panSem.Return v),z) ->Yahi y z tx msg ->covered_step x z tx msg.
Proof.
intros Name M E((hp & _ & _ & _ & H & _ & Hi & _) & _ & _ & Links)Run Fr.
destruct(checks p Name)as(Marks & Pure & No).
assert(C:code y=Yi)by(change(code(Yl y)=Yi);rewrite E;exact(proj1 M)).
assert(Ptr:Yo y hp)by(change(Yo(Yl y)hp);rewrite E;exact H).
destruct(Yhk p y z(w2n hp)v C Marks Pure No
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(top & Pt & Le & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Y20 x z tx msg hp top H Pt Le
(eq_trans Dom(f_equal(@memaddrs 64 _)E))(eq_trans Byte(f_equal(@be 64 _)E))
(marked_links x tx Links)(YbNw x y z tx msg(Yb8i x y tx msg E)Fr)).
Qed.
End QcZR.

Module QcZS.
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
Import QaTf Qay7 QayS QbzB Qa1U QT Qap QaE QQ Qao QJ Qag QN QdY Qa3 QaM Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).



Lemma YfIA(h x:S)ev bs pl rows n bo arr tx log builder msg fence first addr:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped h ->YD h ev ->YG ev ->R h ->(w2n addr+8<=w2n ev \/addr=(ev+n2w 88)%w \/addr=(ev+n2w 136)%w) ->
(forall q u f argv p ls rt z v,lreach opcode h q u ->YJ q f argv ->
List.In f Yeqh ->QJ.entry_call u f argv p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->
R u ->R z /\covered_step u z tx msg /\memory z addr=memory u addr) ->
caller_path emit_mark YafN x opcode h ->
R x /\covered_step h x tx msg /\memory x addr=memory h addr.
Proof.
intros R M Ev Fr I Place Writers At.
set(P:=fun u:S=>R u /\covered_step h u tx msg /\memory u addr=memory h addr).
refine(Ydjm h x ev P M Ev Fr
(conj I(conj(YLg h h tx msg eq_refl eq_refl eq_refl)eq_refl))_ _ _ At).
- intros s t E(T & A & Word).
pose proof(f_equal(@Yx _)E:Yx t=Yx s)as Data.
pose proof(f_equal(@memaddrs 64 _)E:memaddrs t=memaddrs s)as Dom.
pose proof(f_equal(@be 64 _)E:be t=be s)as Byte.
exact(conj(Yeb s t _ _ _ _ _ _ _ _ _ _ _ _ Data Dom Byte T)
(conj(YFd h s t tx msg A(YLg s t tx msg Data Dom Byte))
(eq_trans(f_equal(fun d=>fst d addr)Data)Word))).
- intros s t Op Keep(T & A & Word).
pose proof(Ydc9 s t bs pl rows n bo arr tx log builder msg fence first Op T)as Post.
split;[exact Post|split;[|exact(eq_trans(Keep addr Place)Word)]].
destruct Op as(G & D & B & W).
destruct T as(Tables & _ & _ & Links).
pose proof Tables as(hp & _ & _ & _ & H & _ & Hi & _).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite G).
refine(YFd h s t tx msg A(Y20 s t tx msg hp hp H Stop(N.le_refl _)D B(marked_links s tx Links)_)).
exact(Ybjv s t bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)
H D B(fun a _ E=>W a(N.le_trans _ _ _ E Hi))).
- intros q u f argv p ls rt z v Hit H Name En Run(T & A & Word).
destruct(Writers q u f argv p ls rt z v Hit H Name En Run T)as(Post & Cov & Keep).
exact(conj Post(conj(YFd h u z tx msg A Cov) (eq_trans Keep Word))).
Qed.
End QcZS.

Module QcZT.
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
Import Qbe Qctz QT QU Qan Qaj QMX QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qaa QUA QaG QKO QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Import ListNotations.
Theorem Yf14 input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true en tx key ->YeJ en bs key ->Ya en(strlit "addr")key ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
YaHr bs pl rows n bo arr tx log builder msg fence first en t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Mid:YaHr bs pl rows n bo arr tx log builder msg fence first en y).
{ pose proof(YbZE bs pl rows n bo arr tx log builder msg fence first en x RM eq_refl)as Ex.
refine(YbHj bs pl rows n bo arr tx log builder msg fence first en x y Ex _).
refine(Yf2b bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_is_account_alive)en Me _
x y key _ At(proj1 Ex) (account_key_phase_frame true en x tx key eq_refl Kp)
(YhW en x bs key eq_refl Kb)eq_refl B).
intros xx yy rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k xx D Where)as(bs' & nib & Found & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in Found;injection Found as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Whole Read)as Tl.
destruct(YwJ input ctxt initial k xx yy lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(YcRy bs pl rows n bo arr tx log builder msg fence first xx yy hp Rm
(YTK input ctxt initial k xx yy lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
}
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(YbHj bs pl rows n bo arr tx log builder msg fence first en y _ Mid _).
pose proof(proj1 Mid)as(hp & _ & _ & _ & Hp & _).
pose proof(YPP y last bs pl rows n bo arr tx log builder msg fence first(proj1 Mid)Data Dom Byte)as Tlast.
lazymatch goal with |- YaHr _ _ _ _ _ _ _ _ _ _ _ _ _ ?fin=>
refine(YbHj bs pl rows n bo arr tx log builder msg fence first y last fin _
(YbZE bs pl rows n bo arr tx log builder msg fence first last fin Tlast eq_refl))end.
refine(YcRy bs pl rows n bo arr tx log builder msg fence first y _ hp(proj1 Mid)
Tlast Hp Dom Byte _).
intros loc _ _;exact(f_equal(fun d=>fst d loc)Data).
Qed.
End QcZT.

Module Qbig.
Import asm.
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
Import QjY Qa1U Qctx QJt Qbgi Qas QY QT QU QVG QcK QZ Qhk QQ QbS QnA QN Qar Qaxt Qaz QaO Qbm Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.



Lemma YaOa {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b rv:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->
YdG t bs pl rows n bo arr tx log builder msg fence first /\Yahi s t tx msg /\
(forall x,w2n Yy<=w2n x ->memory t x=memory s x).
Proof.
intros M(N & Ix & LF & LH)Addr E.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(YfhN s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w rv N Fr
Ix RM M Act S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx E)as(_ & Post & It).
pose proof(YfhJ s t ev bs pl rows n bo arr tx log builder msg fence first(YE bs)a _ rv
Fr RM(proj1(proj2(proj1 LH)))M Act S168 S152 Addr E)as Cache.
refine(conj(conj Post(conj Cache It))(conj _(warm_address_above s t ev a hp _ rv Fr M Act S168 Row Hp Lim Addr E))).
destruct(YbAW s t ev a _ rv Fr M Act S168 Addr E)
as[Frame|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- exact(Yb8i s t tx msg Frame).
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(Ybg _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre & item & rest & Eq & ((_ & Slot) & _)).
change(Yj s msg 152=Word(Yv item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YdQn s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
End Qbig.

Module QbjL.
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
Import Qi7 QbL Qbe QT QU Qaj QQ QbZ Qn5 Qc2 Qab Qaf QL2 QJ QfY Qgh Qaa QaG QN QoD QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Import ListNotations.
Theorem YexP input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true s tx key ->Ya s(strlit "addr")key ->
scratchStart<=w2n addr ->YQ3(Yh guestFn_get_account)s addr ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Floor Witness Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Cs.
destruct(Yahb input ctxt s0 k s t ret D Root Run)as(args & ls & result & z & A & L & Get & HighK).
pose proof Run as Run1;rewrite Yvf in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If YpQ YfY panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-Yvf;exact(reached_root _ _)).
destruct(YI4 _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs & b & ls1 & rt & v & mid & last & A1 & L1 & Visit & Get1 & _ & _ & _).
rewrite A in A1;injection A1 as <-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(YdY _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0 & -> & Lm & _).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(account_key_phase_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qaa.Yn _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(Yczx(Yh guestFn_get_account)s en mid key v addr bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Map Root)Visit Ren Phase Key Floor Witness Get).
Qed.

Lemma YaVW {F}(en t:state 64 F)ret a key bs pl rows n bo arr tx log builder msg fence first:
mapped en ->Yak en bs pl rows n bo arr tx log builder msg fence first ->
account_key_phase true en tx key ->Ya en(strlit "addr")key ->
scratchStart<=w2n a ->YQ3(Yh guestFn_is_account_alive)en a ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros Me RM Kp Addr High Witness Run.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Mid:memory y a=memory en a).
{ exact(Yczx(Yh guestFn_is_account_alive)en x y key _ a bs pl rows n bo arr tx log builder msg fence first
Me At(Ycd en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(account_key_phase_frame true en x tx key eq_refl Kp)eq_refl High Witness B). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Mid).
Qed.
End QbjL.

Module QctA.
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
Import Qi7 QjY QahK QcZR Qavl QcZS Qay7 QbS9 QbwG QaCM QbDa Qcty Qaf6 QcZT Qbig Qiw QdP QT QU Qan QaK QZ Qnl Qhk QQ QbZ Qa6 QbS Qab Qai Qao QJ Qac Qag Qaa QN QdY Qa3 QG Qae.
Import Qax4 QbjL QayS QaM.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YcO5 input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz o ->eval o Yan=Some(ValWord(n2w 255)) ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Yxz o ev msg bs ->w2n YF<=w2n bs ->Yah bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
caller_path emit_mark YafN x opcode h ->
forall addr,Yb6M ev rec l addr ->Ybu x bs pl rows n bo arr tx log builder msg fence first /\covered_step o x tx msg /\memory x addr=memory o addr.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At addr Watch.
destruct(Ydy0 input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High & Place & Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(YfT o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yeb o h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Io)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya4 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
enough(Both:Ybu x bs pl rows n bo arr tx log builder msg fence first /\covered_step h x tx msg /\memory x addr=memory h addr).
{ destruct Both as(Rx & Cov & Kept);split;[exact Rx|split].
- exact(YFd o h x tx msg(YLg o h tx msg(f_equal(@Yx _)Eq)
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq))Cov).
- exact(eq_trans Kept(f_equal(fun u:S=>memory u addr)Eq)). }
refine(YfIA h x ev bs pl rows n bo arr tx log builder msg fence first addr M
(proj1(proj1(proj1(proj2(proj2 B)))))Fr Init Place _ At).
clear At x.
intros site x f args body ls rt z v At Here Name En Call Tables.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Into)R Call)). }
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|Name].
{ destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(conj T(conj(proj1 Cov) (Keep addr High Safe))). }
destruct Name as[<-|[<-|[<-|[]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
split;[exact(YbXQ x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(YaOa y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)as(_ & Frame & Keep).
split;[|exact(Keep addr High)].
exact(YdoZ x y z _ v bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mx eq_refl Tables Call Frame).
- destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_ & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
split.
+ exact(YbB4 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl
(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
+ pose proof(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:YdQ y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _(proj1 Ty) (proj1(proj2 Ty))Low)|now left]. }
destruct(YfL y bs tx _(proj1(proj2 Ty))Mode)as(Tx & Bl).
destruct(Yf14 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty))as(_ & Frame).
split;[|exact(YaVW y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call)].
exact(YdoZ x y z _ v bs pl rows n bo arr tx log builder msg fence first(or_intror eq_refl)Mx eq_refl Tables Call Frame).
- destruct(YcOh input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl) (Early _ _ At))
as(y & key & _ & _ & Addr & Orig & Key & _ & Next).
assert(Ax:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(YiQ(strlit "originator")Y08 y site x ltac:(vm_compute;reflexivity)Next);exact Orig. }
assert(Args:args=[Var Local(strlit "originator")]).
{ pose proof(Yfo _ _ _ _ _ _ At Here)as Arg;destruct Arg as[<-|[<-|[]]];reflexivity. }
subst args.
split.
+ exact(YdrU input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D(Yn _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
+ destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
split.
2:{ pose proof(Yeb x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Mode:YdQ c bs tx key).
{ destruct Key as[Low|Hi];[exact(transfer_low_key c bs pl rows n bo arr tx log builder msg fence first _(proj1 Tc) (proj1(proj2 Tc))Low)|now left]. }
destruct(YfL c bs tx _(proj1(proj2 Tc))Mode)as(Tx & Bl).
exact(YexP input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into) (proj1 Tc)key Tx eq_refl High Safe Call). }
refine(YFd x c z tx msg(YLg x c tx msg eq_refl eq_refl eq_refl)_).
exact(Ybdb input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl Key
(Yeb x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
Qed.

Theorem YizF input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz o ->eval o Yan=Some(ValWord(n2w 255)) ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Yxz o ev msg bs ->w2n YF<=w2n bs ->Yah bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->
forall addr,YdyZ ev l addr ->covered_step o x tx msg /\memory x addr=memory o addr.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At Here addr Watch.
exact(proj2(YcO5 input ctxt initial k main start h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal(YBH h x site args At Here)addr(or_introl Watch))).
Qed.
End QctA.

Module Qdt3.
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
Import QjY QGw QbwG QcGY QbeE QaIt Qbrp QauF Qaf6 QGm Qvg Quw Qas QcA QT Qan QaK Qf7 Qbg QaE QQ Qa6 QbS Qai Qao QJ Qac Qaa QN Qa3 QG Qad Qbl.
Import QctA.
Import Qax4 QY.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yisp input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yxz s ev msg bs ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq4 msg tx s ->YfO s tx ->
Ycp s ev rec ->Yjs s bs tx msg fence first ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
Yf4 x ->Yfe s x tx msg ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yf4 z /\Yfe s z tx msg) ->
evaluate(Yz,s)=(None,t) ->Yfe s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Packet Res Setter.
refine(Yitb input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links _).
intros h site f args x body ls rt v z Hit Eq[<-|[<-|[]]]At Here Hx Rx En Call Bound.
2:{ exact(Setter h site args x body ls rt v z Hit Eq At Here Hx Rx En Call Bound). }
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(YbOk s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
destruct(Y5C base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init & Journal).
pose proof(YizF input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time
Init Journal At Here)as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _(or_introl eq_refl))hp Ptr)as(top & _ & _ & Words).
pose proof(Ydte s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YD h ev)by(unfold YD;rewrite G;exact Ev).
assert(Ph:Yo h hp)by(unfold Yo;rewrite G;exact Ptr).
destruct(Yeok input ctxt initial k h x z hp ev tx msg site args body ls rt v D
(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post & Keep).
exact(conj Post(Ygn s x z tx msg Rx Keep)).
Qed.
End Qdt3.

Module QcZU.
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
Import QjY QGw Qay7 QaEg Qdt3 QauF Q1H Qaf6 Qvg Quw Qas QcA QY QT QBm Qan QaK Qf7 QaE QQ Qa6 QbS Qab Qai Qao QJ Qac QN Qa3 QG.
Import QGm.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YisN input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yxz s ev msg bs ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq4 msg tx s ->YfO s tx ->
Yjs s bs tx msg fence first ev ->
(forall h site args x,reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
Yf4 x ->Yfe s x tx msg ->
covered_step s x tx msg /\ (forall tab,Yj s ev 136=Word tab ->
forall p,Yxm s tab ev p ->memory x p=memory s p)) ->
evaluate(Yz,s)=(None,t) ->Yfe s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Prefix.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(Yisp input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Packet Log _).
intros h site args x body ls rt v z Hit Eq At Here Hx Rx En Call Bound.
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YD h ev)by(unfold YD;rewrite G;exact Ev).
destruct(Prefix h site args x Hit Eq At Here Hx Rx)as(Cov & Cells).
destruct(YaNw s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr Msg Tx Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Post & Keep & _).
exact(conj Post(Ygn s x z tx msg Rx Keep)).
Qed.
End QcZU.

Module QbwH.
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
Import Qbe QaAE QAs QT QU Qan Qaj QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qaa QUA QaG QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Import ListNotations.
Theorem Ybnq input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true en tx key ->YeJ en bs key ->Ya en(strlit "addr")key ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
Yrk en t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Mid:Yrk en y bs tx msg fence first).
{ refine(Ypv en x y bs tx msg fence first(Yu6 en x _ _ _ _ _ eq_refl)_).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Whole B)as Tl.
exact(YbKW input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P B ltac:(lia)Sponge key
(account_key_phase_frame true en x tx key eq_refl Kp)
(YhW en x bs key eq_refl Kb)eq_refl
(YPP en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(Ypv en y _ bs tx msg fence first Mid _).
lazymatch goal with |- Yrk y ?fin _ _ _ _ _ =>
exact(YaoI y fin bs tx msg fence first Data Dom Byte)end.
Qed.
End QbwH.

Module QbwI.
Import asm.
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
Import QaA QjY QAs Qb9 Qbgi QaCK Qas QY QT QU QcK QZ QQ QbS QOR Qac Qh5 QnA QN Qar Qad Qcd Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.



Lemma YbA2 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b rv:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->
Yrk s t bs tx msg fence first.
Proof.
intros M(N & Ix & LF & LH)Addr E.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
destruct(YbAW s t ev a _ rv Fr M Act S168 Addr E)
as[Frame|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- exact(Yu6 s t bs tx msg fence first Frame).
- refine(Ypv s entry t bs tx msg fence first(Yu6 s entry _ _ _ _ _ Start)_).
refine(Ypv entry fin t bs tx msg fence first _(Yu6 fin t _ _ _ _ _ End)).
intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY entry bs tx msg fence first base X(YgR s entry bs tx msg fence first base Start RM)RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Me:mapped entry)by(change(mapped(Yl entry));rewrite Start;exact M).
assert(Pe:Yo entry hp)by(change(Yo(Yl entry)hp);rewrite Start;exact Hp).
assert(Slot:Yj entry msg 152=Word(Yv a))by(change(Yj(Yl entry)msg 152=Word(Yv a));rewrite Start;exact S152).
pose proof(Yhs s entry hp a(f_equal(@memory 64 _)Start)(f_equal(@memaddrs 64 _)Start)(f_equal(@be 64 _)Start)Row)as Re.
assert(Width:w2n(ev+n2w 240)%w+Yas a<=dimword 64)by(now rewrite Bytes).
destruct(YbA3 entry fin bs tx msg fence first a hp(ev+n2w 240)%w(n2w 1)ret O BsR TxR MsgR Me Tables
(or_introl Slot)Re Pe(or_intror(conj Hi Width))T K V SetCall)as(Post & Keep & _).
split;[exact(Yd4 fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End QbwI.

Module QcGZ.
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
Import Qi7 QjY QahK Qavl QbS9 QbwG QaCM QbDa QayS Qcty QbzB Qaf6 QaAE QbwH QAs QbwI Qiw QdP QT QU Qan QaK QZ Qnl Qhk QaM QQ QbZ Qa6 QbS Qab Qai Qao QJ Qac Qag QjA Qaa QN Qaq QdY Qa3 QG Qad Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YeZD input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz o ->eval o Yan=Some(ValWord(n2w 255)) ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Yxz o ev msg bs ->w2n YF<=w2n bs ->Yah bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
caller_path emit_mark YafN x opcode h ->
forall base len,Yef o ev base len ->forall p,YA base len p ->memory x p=memory o p.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At base len Seg p Cell.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(YfT o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yeb o h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Io)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya4 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
destruct(proj1(proj2(proj1(proj2 Bo))))as(owns & Rt & Res).
destruct(Res ev rec(or_introl eq_refl)base len Seg)as(I & Above).
enough(Step:Yrk o x bs tx msg fence first)by exact(proj2(Step owns Rt)base len I Above p Cell).
clear I Above Cell Seg base len p Res owns Rt.
set(Pred:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first).
set(J:=fun u:S=>Pred u /\Yrk o u bs tx msg fence first).
refine(proj2(Ydjm h x ev J M(proj1(proj1(proj1(proj2(proj2 B)))))Fr
(conj Init(Yu6 o h _ _ _ _ _ Eq))_ _ _ At)).
- intros u z E(T & A);split.
* exact(Yeb u z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)T).
* exact(Ypv o u z _ _ _ _ _ A(Yu6 u z _ _ _ _ _ E)).
- intros u z Op _(T & A);split;[exact(Ydc9 u z _ _ _ _ _ _ _ _ _ _ _ _ Op T)|].
destruct Op as(G & Dm & Byte & W).
pose proof(proj1 T)as(hp & _ & _ & _ & H & Al & Cap & _).
refine(Ypv o u z _ _ _ _ _ A(Yxg u z _ _ _ _ _ hp hp _)).
constructor;try assumption;try now rewrite G.
* unfold Yo;now rewrite G.
* split;[apply N.le_refl|exact Cap].
* intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
- clear At x.

intros site x f args body ls rt z v At Here Name En Call(Tables & Prev).
enough(Both:Pred z /\Yrk x z bs tx msg fence first)
by exact(conj(proj1 Both)(Ypv o x z _ _ _ _ _ Prev(proj2 Both))).
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Into)R Call)). }
destruct Name as[<-|Name].
{ destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(conj T(proj2 Cov)). }
destruct Name as[<-|[<-|[<-|[]]]].
+ destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
split;[exact(YbXQ x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
refine(Ypv x y z _ _ _ _ _(Yu6 x y _ _ _ _ _ eq_refl)_).
exact(YbA2 y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call).
+ destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_ & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
split.
* exact(YbB4 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl
(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
* pose proof(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:YdQ y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _(proj1 Ty) (proj1(proj2 Ty))Low)|now left]. }
destruct(YfL y bs tx _(proj1(proj2 Ty))Mode)as(Tx & Bl).
refine(Ypv x y z _ _ _ _ _(Yu6 x y _ _ _ _ _ eq_refl)_).
exact(Ybnq input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty)).
+ destruct(YcOh input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl) (Early _ _ At))
as(y & key & _ & _ & Addr & Orig & Key & _ & Next).
assert(Ax:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(YiQ(strlit "originator")Y08 y site x ltac:(vm_compute;reflexivity)Next);exact Orig. }
assert(Args:args=[Var Local(strlit "originator")]).
{ pose proof(Yfo _ _ _ _ _ _ At Here)as Arg;destruct Arg as[<-|[<-|[]]];reflexivity. }
subst args.
split.
* exact(YdrU input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D(Yn _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
* destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
refine(Ypv x c z _ _ _ _ _(Yu6 x c _ _ _ _ _ eq_refl)_).
exact(Yaf3 input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl Key
(Yeb x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
Qed.
End QcGZ.

Module QcZV.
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
Import QjY QGw QaLS QaLT QaH2 QcZU QctA QaIt QayS Qax4 QauF Q1H Qaf6 Qvg Quw Qas QY QT Qan QaK Qf7 QaE QaM QQ Qa6 QbS Qab Qai QJ Qac QjA Qaa QN Qaq QG.
Import QcGZ.
Import QcA Qcu Qa3 Qao.
Import QGm.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yeoj input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yxz s ev msg bs ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq4 msg tx s ->YfO s tx ->
Yjs s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->Yl h=Yl s ->
caller_path emit_mark YafN mid opcode h ->
forall b len,Yef s ev b len ->forall p,YA b len p ->
memory mid p=memory s p) ->
forall h site args x,reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
Yf4 x /\YaUI s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
destruct(Y5C base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init & Journal).
refine(YazO h x site args(fun u=>Yf4 u /\YaUI s u ev tx msg)Mh
_ _ _ At Here).
- intros u v Data Dom Be(Range & Pre).
split;[apply(Yatx u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(Ydri s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(YcO5 input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top & _ & _ & _ & Hp & Al & Max & BT' & TF' & FM' & MF' & FH' & _).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YcNW s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' & len & Seg & Word)].
+ exact(proj2(proj2(Prefix p Watch))).
+ exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call(_ & Pre).
pose proof(YcO5 input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h u q argv Trail Name))as Prefix.
pose proof(YE1 s u ev l Slot(fun p Watch=>proj2(proj2(Prefix p(or_introl Watch)))))as Header.
pose proof(YbOk s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
exact(YcNX input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first q argv body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Ptr Msg Tx Packet Seed Header
(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor)
(proj1(Prefix _(or_introl(or_introl eq_refl))))Trail Name En Call Pre).
Qed.

Theorem YisO input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yxz s ev msg bs ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq4 msg tx s ->YfO s tx ->
Yjs s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->Yl h=Yl s ->
caller_path emit_mark YafN mid opcode h ->
forall b len,Yef s ev b len ->forall p,YA b len p ->
memory mid p=memory s p) ->
evaluate(Yz,s)=(None,t) ->Yfe s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(YisN input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log _).
intros h site args x Hit Eq At Here Hx Rx.
exact(proj2(Yeoj input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep h site args x Hit Eq At Here)).
Qed.

Theorem YitB input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yxz s ev msg bs ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq4 msg tx s ->YfO s tx ->
Yjs s bs tx msg fence first ev ->
evaluate(Yz,s)=(None,t) ->Yfe s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
refine(YisO input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log _).
intros h mid Hit Eq Path.
destruct(Y5C base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init & Journal).
exact(YeZD input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path).
Qed.
End QcZV.

Module QaH3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh9 QT Qa2 Qy3 Qap QbV Qbw QaE Qij QaV QTs QQ Qbp QjF Q3J QiY QJ QN QeN.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YJz(ev a:word 64):=
forall i,List.In i[0;16;64;72;96;104;184;192] ->a<>(ev+n2w i)%w.

Lemma pop_word {F}(s t:state 64 F)ev r:
mapped s ->YG ev ->YD s ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->
forall a,YJz ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YBw s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp & Sp).
destruct(YDF s t ev sp rv Ev Sp Run)as(_ & _ & Words).
intros a Low;apply Words;apply Low;cbn;auto.
- pose proof(YNo s t tag exn(proj1 M)Run)as Eq;intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma slot_word {F}(s t:state 64 F)f args p ls rt ev r:
Ydv Y5Y f=true ->mapped s ->YD s ev ->YG ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall a,YJz ev a ->memory t a=memory s a.
Proof.
intros Name M Ev Fr Enter Run;set(en:=set_locals ls(dec_clock s))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof Enter as(vs & A & L & _);rewrite(proj1 M)in L.
pose proof(YvH _ _ Calls f vs p ls rt Name L)as Check.
intros a Low;assert(Away:forall i,List.In i Y3P ->a<>(ev+n2w i)%w).
{ intros i I;apply Low;cbn in I|-*;tauto. }
pose proof(YAI p en ev _ _ a(proj1 M)Ev(Yyb _ _ Globals) (YvH _ _ Calls)Check Away)as Safe.
exact(YgH p en a(proj1 M)Safe(p,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.

Lemma Ycbv {F}(x z:state 64 F)ev f args p ls rt r:
mapped x ->YG ev ->YD x ev ->
Ydv(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->forall a,YJz ev a ->memory z a=memory x a.
Proof.
intros M Fr Ev Name En Run Good a Away.
pose proof(proj1 M)as C.
assert(Far:forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w).
{ intros i I;apply Away;cbn in I|-*;tauto. }
apply Ymf in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Qy3.YaX9)as ->.
exact(pop_word(set_locals ls(dec_clock x))z ev r M Fr Ev Run Good a Away).
- exact(slot_word x z(strlit "charge_gas")args p ls rt ev r eq_refl M Ev Fr En Run a Away).
- exact(slot_word x z(strlit "pc_add")args p ls rt ev r eq_refl M Ev Fr En Run a Away).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YamB)as ->.
destruct credit_writes_checked as(A & K & W).
exact(YF7(set_locals ls(dec_clock x))z ev _ _ r C Ev A K W credit_cw Run a Far).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En QTs.charge_lookup)as ->.
destruct state_charge_writes_checked as(A & K & W).
exact(YF7(set_locals ls(dec_clock x))z ev _ _ r C Ev A K W charge_cw Run a Far).
Qed.
End QaH3.

Module QbzD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Qh1 QHw QaEI QaH3 Qiw QY QT Qce QaK QZ Qap QaF QbV QaE QaV QBT Qqw QQ QbZ Qab Qd7 Qcf Qao QJ QaW Qac Qag Qj6 Qis QN Qa3 Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).


Lemma YitU ev a:
YG ev ->Y3a ev a ->YJz ev a /\(w2n a+8<=w2n ev+240 \/w2n ev+260<=w2n a).
Proof.
intros(_ & Roof & _)Loc;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n a=w2n ev+112 \/w2n ev+280<=w2n a)by(destruct Loc as[->|A];[left;apply Off;lia|now right]).
split;[|lia].
intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia.
Qed.

Theorem YitW {F}(h t:state 64 F)ev r lower a:
mapped h ->YD h ev ->YG ev ->Y3a ev a ->
(forall site f args x body ls rt v z,List.In f YLi ->
lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->memory z a=memory x a) ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->memory t a=memory h a.
Proof.
intros M Ev Fr Watch Write Run Good Time.
destruct(YitU ev a Fr Watch)as(Slots & MaskRange).
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs L))Ev). }
refine(YEG opcode h(fun u=>memory u a=memory h a)YO2 YDh M _ _ _ destruct_checked r t eq_refl Run _).
- intros x y _ Eq _ _;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(eq_trans _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
apply orb_true_iff in Check as[Check|Sq].
+ assert(Read:Ylk(fun _=>false)q=true).
{ destruct q;cbn[Ysa]in Check;try discriminate Check;
cbn[Qag.Ylk Qac.Ylk];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf6 _ NoCalls q Read x z o(YcV _ _ _ _ C L)Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+ destruct q;try discriminate Sq.
lazymatch type of Sq with YuS _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Active A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Body)));destruct In as[<-|[]];apply Slots;cbn;tauto.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
refine(eq_trans _ Px).
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YDh in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(YbP 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+ exact(Ycbv x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow a Slots).
+ apply bool_decide_spec in Mask;subst f.
destruct En as(vs & _ & Look & _);set(en:=set_locals ls(dec_clock x))in *.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs body ls rt Look en z ex(proj1 Mx)Body). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(proj2(Ywr en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));lia.
+ apply Ymf in W.
pose proof((proj1(List.forallb_forall _ _))YaqR f W)as Quiet.
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.

Theorem YfPz {F} main(start s t:state 64 F)ev rec lower:
Ya0 s ev rec ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->mapped start ->
YG ev ->w2n rec+104<=w2n ev ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YLi ->lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall a,Y3a ev a ->memory z a=memory x a) ->
evaluate(Yz,s)=(None,t) ->
YD t ev /\Yj t ev 112=Yj s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros St Site Fetch M Fr Gap Time Write Call.
refine(YitV main start s t ev rec St Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap _ Call).
intros h y r Hit Eq Eval Good a Watch.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 St)).
rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s).
refine(YitW h y ev r lower a(path_mapped _ _ _ _ M Hit)Ev Fr Watch _ Eval Good End).
intros site f args x body ls rt v z W L Here En Body Bound.
exact(Write h site f args x body ls rt v z Hit Eq W L Here En Body Bound a Watch).
Qed.
End QbzD.

Module QbJ5.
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
Import Qi7 QjY QbwG QaCM Qbce QbwF QaEI QbzD QbjL QJ3 Qaf6 Qbig Qiw QY QT QU QwI Qau Qan QaK QZ QaE Qaj Qnl Qhk QQ QbZ Qa6 QbS Qn5 Qab Qai Qao QJ Qac Qaa QN QdY Qa3 QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Lemma YfPy input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
reached main start Yz o ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,Y3a ev p ->scratchStart<=w2n p /\w2n ev<=w2n p /\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
YQ3 q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N & ((Exec & Packet & Bank & Slot) & _) & _)Time p Watch.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(Yz,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya4 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(Yy5 boot o lower M(Yad _ _ _ D)U P
(Yn _ _ _ _ _ _ Sys Site)Cut)as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
destruct Exec as(_ & (base & cap & top & _ & _ & T & Le & _) & _).
rewrite Sp in T;injection T as <-.
destruct(YaJ _ _ _ N)as(((Pf & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia)|];lia. }
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(YbFC input ctxt initial k h p lower D U P(Yn _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.

Theorem Yity input ctxt initial k main start(o t:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz o ->eval o Yan=Some(ValWord(n2w 255)) ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Yxz o ev msg bs ->w2n YF<=w2n bs ->Yah bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->
List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,Y3a ev p ->memory z p=memory x p) ->
evaluate(Yz,o)=(None,t) ->
YD t ev /\Yj t ev 112=Yj o ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory o x).
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(YaJ _ _ _(proj1 Bo))as((Fr & Gap & _) & _).
refine(YfPz main start o t ev rec lower(proj1(proj1(proj1(proj1(proj2 Bo)))))Site Fetch Map Fr Gap Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(YfPy input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High & Place & Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(YfT o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(YaOa y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)as(_ & Frame & Keep).
exact(Keep addr High).
- destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:YdQ y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(Yog y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(YfL y bs tx _(proj2(proj2 Ty))Mode)as(Tx & Bl).
exact(YaVW y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(YdrS input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(Yh2 x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
assert(Mode:YdQ c bs tx key).
{ destruct Key as[Low|Hi];[exact(Yog c bs pl rows n bo arr tx log builder msg fence first _ Tc Low)|now left]. }
destruct(YfL c bs tx _(proj2(proj2 Tc))Mode)as(Tx & Bl).
exact(YexP input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into) (proj1 Tc)key Tx eq_refl High Safe Call).
- destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.
End QbJ5.

Module QaKg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QHw QbeE QbzA Qiw QT Qah Qce QZ Qap Qf7 QaE Qaj QQ QxN Qab QfB Qao QJ Qaa QN QdY Qa3 QG.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Lemma Yhmf {F}(s x:state 64 F)ev rec a:
Ycp s ev rec ->YG ev ->Yadw s x ev ->w2n ev<=w2n a ->
Yiy x ev(fun p=>p=a \/p=(ev+n2w 88)%w).
Proof.
intros(tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(l & data & n & cap & Slot & (Ptr & Len & Cap) & Floor & Gap & Pos & Fit & Top & _) & _)
(_ & Roof & _) (Pub & Head)Above.
change scratchEnd with 2965299200 in Roof.
specialize(Head l Slot).
exists l,data,n,cap;split;[exact(eq_trans Pub Slot)|].
split;[unfold YfF;repeat split;rewrite Head by(cbn;auto);assumption|].
refine(conj Floor(conj Gap(conj Pos(conj Fit(conj Top _))))).
intros p Choice Cell.
assert(High:w2n ev<=w2n p).
{ destruct Choice as[->| ->];[exact Above|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
destruct Cell as[(i & I & ->)|Range];[|lia].
assert(Bd:i<=16)by(cbn in I;lia).
rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Ybmm input ctxt s0 k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first q args body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start opcode h ->YG ev ->YD h ev ->
Ycp s ev rec ->Yadw s x ev ->
Ybu x bs pl rows n bo arr tx log builder msg fence first ->
lreach opcode h q x ->YJ q(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall a,w2n ev<=w2n a ->memory z a=memory x a.
Proof.
intros D start Root Fr Ev Packet Header Tables Trail Here En Call a Above.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(Yac _ _ _ _ Trail)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs At))Ev)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct Tables as((top & old & fresh & warm & Ptr & A & Hi & BT & TF & FM & MF & FH & _) & _ & _ & Links).
pose proof Fr as(Pf & _).
assert(High:scratchStart<=w2n a)by lia.
exact(YbqV input ctxt s0 k y z ev top v a D M
(Yn _ _ _ _ _ _ Root Into)Fr Ex Ptr Hi(or_intror High)
(Yhmf s x ev rec a Packet Fr Header Above)Call).
Qed.
End QaKg.

Module QcG0.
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
Import QjY QGw QaLS QaLT QaH2 QcZU QctA QaIt QayS Qax4 QauF Q1H Qaf6 Qvg Quw Qas QY QT Qan QaK Qf7 QaE QaM QQ Qa6 QbS Qab Qai QJ Qac QjA Qaa QN Qaq QG.
Import QcGZ.
Import QcA Qcu Qa3 Qao.
Import QcZV QbJ5 QaKg QaEg.
Import QZ QGm.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yeol input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Yxz s ev msg bs ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq4 msg tx s ->YfO s tx ->
Yjs s bs tx msg fence first ev ->
evaluate(Yz,s)=(None,t) ->Yfe s t tx msg /\
YD t ev /\Yj t ev 112=Yj s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
split;[exact(YitB input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)|].
destruct(Y5C base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init & Journal).
refine(Yity input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(YcO5 input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(Ybmm input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yeoj input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>YeZD input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaNw s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
Qed.
End QcG0.

Module Qcal.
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
Import QJf QjB Qa24 QaWS Qcac Qaqv QT Qa2 QU FirstDirectRows QQ Qsk Q0P Qab Qai QhJ QXN QJ QaW Qcn Qac QNg Qaa QaG QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation original:=(Yh guestFn_get_storage_original).



Theorem YgnE input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb sp watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys Yck before ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
Yll sp(globals mark) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->mapped mark ->
Yak mark bs pl rows n bo arr tx log builder msg fence first ->
YbB mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ mark bs addr ->Ya mark(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->
Yl before=Yl marked ->
evaluate(Yck,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->
memory done_ watch=memory mark watch.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Ptr High Bound Mk Tk Cache Key K Write Next Read End.
assert(PtrB:Yll sp(globals before)).
{ rewrite(f_equal(@globals 64 _)Next:globals before=globals marked).
unfold Yll,scratch_key.
rewrite(YbD(strlit "scratch_ptr")_(@Yms HostMemory(strlit "scratch_ptr"))
(Yh guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)mark marked _(proj1 Mk)Write).
exact Ptr. }
pose proof(YaMy mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cache Key Mk K Write)as Ck.
pose proof(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp & Heap & _ & Lim & _ & WC).
rewrite(YdZ0 input ctxt s0 k sys before hp lower ws item done_ v sp(w2n watch)bs
D Map Base Sys Visit U P Work Heap Lim WC Bs Limit PtrB High Bound Read End watch(N.le_refl _)).
rewrite(f_equal(@memory 64 _)Next:memory before=memory marked).
exact(YazT mark marked bs pl rows n bo arr tx log builder msg fence first value Tk Mk Write watch High).
Qed.

Theorem YcZ9 input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb sp watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys original c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
Yll sp(globals c) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->
Yak c bs pl rows n bo arr tx log builder msg fence first ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ c bs addr ->Ya c(strlit "addr")addr ->
evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->memory t watch=memory c watch.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Ptr High Below R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(YYe original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory t=memory c).
- rewrite(f_equal(@memory 64 _)Exit:memory t=memory done_),<-(f_equal(@memory 64 _)Entry:memory mark=memory c).
pose proof(YaN _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(YgnE input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb sp watch D Map Base Sys(Yn _ _ _ _ _ _ At AtWitness)U P Work Bs Limit
ltac:(rewrite(f_equal(@globals 64 _)Entry:globals mark=globals c);exact Ptr)High Below(path_mapped _ _ _ _ M AtMark)_
(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(YhW c mark bs addr Entry Key)K Write Next Read ltac:(lia)).
exact(Yhy c mark _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry)
(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)).
Qed.
End Qcal.

Module Qdt4.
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
Import list.
Import Qamw QJf QjB QaLP QaAn Qtj Qpa QCE QbOv QaWS QaGd QaDt QbeA QahW QaQ8 Qas QT QzQ QU Qbd Qdl FirstDirectRows Qt5 Qp7 Qij QaD QsK QQ Qa6 Qsk Q0P Qab QJ Qac QNg QN Qa3 Qaz Qby QDy Qav Qaeo Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Ylnd {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ c bs addr ->G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfg c YAo mid /\
evaluate(YAo,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last /\
((forall sp,Yll sp(globals c) ->Yll sp(globals mid)) /\
(forall a,scratchStart<=w2n a ->memory mid a=memory c a)) /\
Ya mid(strlit "addr")addr /\YeJ mid bs addr /\YbB mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yfg Yh guestFn_get_storage body]in Run.
destruct(YvS Yfg c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YDB)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
-
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
assert(Bound:w2n(YE bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Site))as Mx.
destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & b2 & ls2 & rt2 & rv & y & A & D & E & _ & ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_ =>
assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Mark))). }
pose proof(YbZR c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _
M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
split.
+ intros sp Ptr;unfold Yll,scratch_key.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qt5.YaHK)as ->.
change(FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp)).
rewrite(eq_trans(YUD(set_locals ls2(dec_clock x1))y _(proj1 Mx)E(strlit "scratch_ptr")ltac:(cbn;tauto))
(f_equal(fun gs=>FLOOKUP gs(strlit "scratch_ptr"))G1));exact Ptr.
+ intros a High;exact(eq_trans(YcAP x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High)
(U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+ destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(Ya x1(strlit "addr")addr);apply Yav;[discriminate|exact Addr].
+ split.
{ pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YbDe c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(YhW c c1 bs addr eq_refl Key))as Kz.
exact(YcD2 x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(YhW z1 x1 bs addr eq_refl Kz) (YP _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YP _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
* pose proof(Y0N c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(YaSl head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(YcD z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
* refine(YaEv head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcK z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDo c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcK c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End Qdt4.

Module QcZW.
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
Import list.
Import QJf QjB QaAn Qcal Qtj Qdt4 Qpa QahW Qa4i Qas QT QU Qp7 QaD QQ Qa6 Qsk Q0P Qab Qai QJ QaW Qcn QNg Qaa QN Qa3 QG Qaz Qby Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.


Theorem YfLK input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb sp watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
Yll sp(globals c) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ c bs addr ->
G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->lower<=clock t ->memory t watch=memory c watch.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Ptr High Below builder G R Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(Ylnd head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & L & End & Close & (Sp & Mem) & A & Km & Cm & Gm & Rm).
rewrite(f_equal(@memory 64 _)Close:memory t=memory last),<-(Mem watch High).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yaey Yfg c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory last=memory mid).
- rewrite(f_equal(@memory 64 _)Exit:memory last=memory done_),<-(f_equal(@memory 64 _)Entry:memory mark=memory mid).
pose proof(YaN _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(YgnE input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws cache kb sp watch D Map Base Sys(Yn _ _ _ _ _ _ At AtWitness)U P Work Bs Limit
ltac:(rewrite(f_equal(@globals 64 _)Entry:globals mark=globals mid);exact(Sp sp Ptr))High Below(path_mapped _ _ _ _ M AtMark)
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid mark Entry Gm))
(YcD mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(YhW mid mark bs addr Entry Km)K Write Next Read ltac:(lia)).
Qed.
End QcZW.

Module Qan5.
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
Import list.
Import Qbe Q4u QJ3 Qaf6 QaUx Qatz QdP QY QT QU QxC Qy3 QZ Qap QkV Qhk QQ QjK Qag Qi8 QN Qa3 Qav.
Import QxD.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Definition YqB(ev cm kb:word 64):Prop:=
(w2n(cm+n2w 32)%w+8<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) /\
w2n kb+32<=w2n(cm+n2w 32)%w.

Lemma Ya94(s:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log builder msg fence first kb:
YG ev ->w2n kb+32<=w2n bs ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Yxz s ev msg bs ->
exists cm target,Yj s ev 112=Word cm /\Yj s cm 32=Word target /\
YqB ev cm kb /\YdQ s bs tx target.
Proof.
intros(Lo & _ & _)Low Ix(cm & target & Ptr & Cell & Key & Place).
exists cm,target;split;[exact Ptr|split;[exact Cell|split]].
- change(scratchStart<=w2n ev)in Lo.
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Max.
destruct Place as[->|High];unfold YqB;[rewrite Yq by(pose proof(w2n_lt hp);lia)|];lia.
- destruct Key as[Before|High];[exact(Yog s bs pl rows n bo arr tx log builder msg fence first target Ix Before)|now left].
Qed.

Lemma Ya9N {F}(h x:state 64 F)ev cm target kb:
mapped h ->YG ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sload)h YayN x ->
Ya x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit(Top & Away)Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(YsU ev Fr)as(End & Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[Yh guestFn_op_sload body]in L.
apply Yhi in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(Yasw h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1 & D1 & B1 & C1 & M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
apply Yl1 in L;destruct L as[[E0 _]|(v2 & Ev2 & _ & L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as <-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);discriminate E0|].
destruct(YbaI x2 x3 _ _ kb(eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia)E3)as(G3 & D3 & B3 & C3 & L3 & M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yj x3 ev 112=Word cm).
{ unfold Yj;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite M1;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:Yj x3 cm 32=Word target).
{ unfold Yj;rewrite M3 by(now right);change(memory z1(cm+n2w 32)%w=Word target).
rewrite M1;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia]. }
apply Yl1 in L;destruct L as[[E0 _]|(v4 & Val & _ & L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(YazK x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 YHw=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold Ya;lazymatch type of L with lreach ?root _ _ _ =>
rewrite(YiQ(strlit "target")root _ _ _ ltac:(vm_compute;reflexivity)L)end.
lk;reflexivity.
Qed.

Lemma YTV {F}(h x:state 64 F)ev cm target kb:
mapped h ->YG ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sstore)h Yof x ->
Ya x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit(Top & Away)Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(YsU ev Fr)as(End & Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[Yh guestFn_op_sstore body]in L.
apply Yew in L;destruct L as[[E0 _]|[L|(u & Require & L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);discriminate E0|].
assert(Data:Yx u=Yx h).
{ destruct(YbI _ _ _ _ _ Require Logic.I)as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
rewrite C in Look.
exact(YbP 8(strlit "require_not_static")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock h))mid _ C Call). }
pose proof(f_equal fst Data:memory u=memory h)as Mu.
pose proof(f_equal snd Data:globals u=globals h)as Gu.
pose proof(evaluate_code_invariant _ _ _ _ Require)as Cu.
pose proof(proj1(evaluate_invariants _ _ _ _ Require))as Du.
apply Yhi in L;destruct L as[[E0 _]|(b0 & ls0 & rt0 & v0 & z0 & En0 & Run0 & _ & _ & L)];[discriminate E0|].
destruct(Yasw u b0 ls0 rt0 v0 z0 ev(eq_trans Cu C)ltac:(now rewrite Gu)En0 Run0)as(G0 & D0 & B0 & C0 & M0).
set(x0:=set_var(strlit "kv")v0(set_locals(locals u)z0))in L.
apply Yhi in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(Yasw x0 b1 ls1 rt1 v1 z1 ev(eq_trans C0(eq_trans Cu C))
ltac:(change(FLOOKUP(globals z0)(strlit "ev")=Some(ValWord ev));now rewrite G0,Gu)En1 Run1)as(G1 & D1 & B1 & C1 & M1).
change(globals z1=globals z0)in G1;rewrite G0,Gu in G1.
change(memaddrs z1=memaddrs z0)in D1;rewrite D0,Du in D1.
change(code z1=code z0)in C1;rewrite C0,Cu in C1.
assert(Keep:forall a,a<>(ev+n2w 16)%w ->memory z1 a=memory h a).
{ intros a A;rewrite M1 by exact A;change(memory z0 a=memory h a);now rewrite M0,Mu. }
set(x1:=set_var(strlit "new_value")v1(set_locals(locals x0)z1))in L.
apply Yl1 in L;destruct L as[[E0 _]|(v2 & Ev2 & _ & L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as <-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);discriminate E0|].
destruct(YbaI x2 x3 _ _ kb(eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia)E3)as(G3 & D3 & B3 & C3 & L3 & M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yj x3 ev 112=Word cm).
{ unfold Yj;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite Keep;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:Yj x3 cm 32=Word target).
{ unfold Yj;rewrite M3 by(now right);change(memory z1(cm+n2w 32)%w=Word target).
rewrite Keep;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia]. }
apply Yl1 in L;destruct L as[[E0 _]|(v4 & Val & _ & L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(YazK x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 YHw=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold Ya;lazymatch type of L with lreach ?root _ _ _ =>
rewrite(YiQ(strlit "target")root _ _ _ ltac:(vm_compute;reflexivity)L)end.
lk;reflexivity.
Qed.
End Qan5.

Module QaZ7.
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
Import QaA Qf8 QGw QY QZ Qbc QbW QaG Q39 QN Qaq Qaz QaO Qbm QaT.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Lemma YarJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YdA s t(w2n buf)52 ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yfe s t tx msg.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & A & Max & _ & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & Group & _).
pose proof(Yatw s t bs pl rows n bo arr tx log builder msg fence first RM Low High G D B W)as Rt.
refine(YbVm s t bs pl rows n bo arr tx log builder msg fence first Rt D B _ _ _).
- unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya6 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst q.
assert(Buf:YR bs pl rows n bo arr tx log builder fence first buf 64).
{ left;apply active_key_region. }
pose proof(proj2(proj1 Group r I)buf 64 b len Buf Seg)as Away.
unfold YS in Away;unfold YA in Cell;apply W;lia.
Qed.
End QaZ7.

Module QctB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdV QJf QjB QaUw Qa5t Qa9x QaWS Quw QY QU QQ Qa6 Qac QbW QaG QN Qar Qaz QaO Qad Qeu Qbm QaT Qcd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YeFJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YbT s tx ->YfO s tx ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->mapped s ->Ya s(strlit "k")(YE bs) ->
evaluate(YdR 24 "k",s)=(None,t) ->
YbB t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Fields((h & q & P & Q & R) & _)Prefix Order M K Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _ & Group & _).
destruct(Ybg s tx _ _ spec Tx Member)as(pre & item & post & Parts & Slot & Width & _).
set(tab:=Yv item).
set(key:=YE bs).
destruct(YkP s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(Mark:YagF en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
apply(YcD fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
refine(YcKp en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret
(YcD s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Mark _ Me T Key V Body).
apply YaaE.
assert(In:List.In item((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
pose proof(proj2 Slot)as Read;change(Yj s tx 24=Word(Yv item))in Read.
change(Yj s tx 24=Word(Yv q))in Q;rewrite Q in Read;injection Read as Eq.
pose proof(Ya6 s h hp q item(proj1 R)(proj1(proj1 Group item In))Eq)as Id.
subst q;unfold Yo in H,P;rewrite H in P;injection P as <-.
exists hp,item;split;[change(Yo(Yl en)hp);rewrite Entry;exact H|].
split;[reflexivity|split;[exact(YhL s en hp item Entry R)|]].
apply(Ya7R true s hp item key R A).
pose proof(Fields spec _ Member Q)as Floor.
left;rewrite Width;change(record_key_size spec)with 52;unfold key;destruct Order;lia.
Qed.
End QctB.

Module QctC.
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
Import QdV Quw QY QU QEb QZ QaI QYO QQ Qac QbW Qmy QazE Qbf QaG QN Qaq Qar Qatu QaO Qad Qeu Qbm QaT QeE Qcd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




 
Lemma YdZQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YbT s tx ->YfO s tx ->
w2n key+64<=w2n tx ->mapped s ->Ya s(strlit "k")key ->
evaluate(YdR 24 "k",s)=(None,t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\
Yj t msg 32=Yj s msg 32 /\YfO t tx.
Proof.
intros R Fields((hp & item & H & I & Tr) & (h & q & Hq & Q & Tq))Early M K Run.
set(sp:=Build_record_table 24 52 56 32)in *.
set(spec:=Build_record_table 56 20 24 8)in *.
pose proof R as(top & old & fresh & warm & Ptr & _ & Max & _ & TF & FM & MF & FH & _ & Ts & _ & Tx & _ & Group & ND & _).
unfold Yo in H,Hq,Ptr;rewrite H in Ptr,Hq;injection Ptr as <-;injection Hq as <-.
assert(Sp:List.In sp tx_rows)by(unfold sp,tx_rows;cbn[List.In];tauto).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
assert(Bind:forall row r,List.In row tx_rows ->Yj s tx(record_offset row)=Word(Yv r) ->
YaM s hp r ->List.In r fresh /\Yaj s tx(record_offset row)(Yv r) /\
Yas r=record_key_size row).
{ intros row r Mem Slot Ready.
destruct(Ybg _ _ _ _ row Tx Mem)as(pre & actual & rest & E & Sl & Width & _).
assert(In:List.In actual fresh)by(rewrite E;apply in_elt).
assert(InG:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2 Sl)as Read;rewrite Slot in Read;injection Read as Eq.
pose proof(Ya6 s hp hp r actual(proj1 Ready)(proj1(proj1 Group actual InG))Eq)as Id.
subst actual;auto. }
destruct(Bind sp item Sp I Tr)as(It & Sl & Width).
destruct(Bind spec q Member Q Tq)as(Iq & Sq & _).
pose proof(Fields sp _ Sp I)as Floor.
destruct(YeFM s t bs pl rows n bo arr tx log builder msg fence first sp "k" key item hp
R Sp Sl H Tr ltac:(left;left;rewrite Width;cbn;lia)M K Run)as(Post & (stop & target & Hp & Grow & Addr & _ & Tt) & Kept).
split;[exact Post|].
assert(Same:forall i,i<=56 ->Yj t tx i=Yj s tx i).
{ intros i Small;unfold Yj;apply(Kept tx 72);[left;right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- unfold Yj;apply(Kept fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split.
+ exists stop,target;split;[exact Hp|split;[rewrite Same,Addr by(cbn;lia);exact I|exact Tt]].
+ exists stop,q;split;[exact Hp|split;[rewrite Same by(cbn;lia);exact Q|]].
apply(YVi t hp stop q);[|exact(proj1 Grow)].
destruct(YkP s t _ "k" tx(Yv item)key(proj1 M)Ts Sl K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(Yed s t hp q Tq _ _ _).
* change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Exit,<-Entry;exact D.
* change(be(Yl t)=be(Yl s));rewrite Exit,<-Entry;exact B.
* intros b len a Seg Cell.
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Qin:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
rewrite map_app in ND;pose proof(proj1(YNg _ _ ND))as Dist;rewrite map_app in Dist.
pose proof(Yaqj s tx _ _ Tx(proj2(YNg _ _ Dist))sp spec _ _ Sp Member ltac:(discriminate)Sl Sq)as Ne.
pose proof(proj2 Group item q In Qin Ne)as Peer.
destruct(proj1 Tq)as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(YjU en fin hp item key(n2w 1)ret
(proj1(YhL s en hp item Entry Tr))
ltac:(change(Yo(Yl en)hp);rewrite Entry;exact H)Max
ltac:(change(mapped(Yl en));rewrite Entry;exact M)T Key V Body
b len a Low Size End(proj1(YeZ _ _)Peer b len Seg)Cell).
Qed.
End QctC.

Module Qdt5.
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
Import list.
Import Qamw QJf QjB QaZ7 QctB QbOv QahW QctC Quw QaQ8 QY QT QzQ QU Qbd Qdl FirstDirectRows Qt5 QZ Qij QQ Qa6 Qsk Q0P Qac QaG QN Qa3 Qaz Qby QDy QaO Qeu QaT Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YjtT {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb:
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
Yak c bs pl rows n bo arr tx log builder msg fence first ->
YbT c tx ->YfO c tx ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ c bs addr ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfg c YAo mid /\
evaluate(YAo,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last /\
Ya mid(strlit "addr")addr /\YeJ mid bs addr /\
YbB mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
Yak mid bs pl rows n bo arr tx log builder msg fence first /\
Yj mid msg 32=Yj c msg 32 /\YfO mid tx.
Proof.
intros M Addr Sk Order Rc0 Fields Links Cache Key Run.
pose proof(proj1 M)as C.
cbn[Yfg Yh guestFn_get_storage body]in Run.
destruct(YvS Yfg c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YDB)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(Ya x1(strlit "addr")addr);apply Yav;[discriminate|exact Addr].
- pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(YbDe c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(YhW c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YP _ _ _ _ Run1 M).
split;[exact(YcD2 x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
Rx(YhW z1 x1 bs addr eq_refl Kz)Mx(YaS _ _ _)Mark)|].
pose proof(YarJ c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)
G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
assert(Fx:YbT x1 tx).
{ apply(Yhg c x1 tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
pose proof Rc0 as(hp & _ & _ & _ & _ & _ & _ & _ & TF & FM & Top & Fit0 & _).
unfold Yj;apply U1;right;rewrite Yq by(pose proof(w2n_lt hp);lia);destruct Order;lia. }
pose proof(Y0N c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
split;[exact(YeFJ x1 mid bs pl rows n bo arr tx log builder msg fence first ws cache kb Rx Fx Lx
(YcD z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark)|].
destruct(YdZQ x1 mid bs pl rows n bo arr tx log builder msg fence first(YE bs)
Rx Fx Lx(proj2 Order)Mx(YaS _ _ _)Mark)as(Rm & Same & Lm).
exact(conj Rm(conj(eq_trans Same(proj1 Keep))Lm)).
Qed.
End Qdt5.

Module QciI.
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
Import QjB QGw QY QT QaOF Qan QZ Qaj Qlj QQ Qab Qai QXN QJ Qcn QbW Qcm Qaa QazE Qbf QN Qaq Qar QG QaUy QaRN Qamo QaO Qad Qbm Qng QaT QeE QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YdD2 input ctxt s0 k sys s t bs pl rows n bo arr tx log builder msg fence first ws item kb lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->Ya9 start pl ->Yba start ws ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yat(fun b n=>(b=tx /\n=72) \/(b=msg /\n=176))item ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yfe s t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work((h & Ptr & _ & _ & _ & Ready) & _ & _ & hp & old & fresh & warm & Lay & Sep)Gap Run Time.
pose proof Lay as(H & Al & Limit & BT & TF & FM & MF & FH & _ & _ & _ & Tx & _ & Group & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
set(X:=fun b len=>(b=tx /\len=72) \/(b=msg /\len=176) \/
exists r,List.In r fresh /\YV r b len).
assert(Sites:YDG s X).
{ refine(YFb input ctxt s0 k sys s hp ws item lower X D Sys At U Pair H Limit Work Ready _ _).
- intros b len c count[A|[A|(r & In & Seg)]]Other;try solve[apply(Gap b len c count);auto].
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
apply(YCx item r);[intros a sz d l E F;apply(Sep r I a sz d l);[now right|exact F]|exact Seg|exact Other].
- rewrite Run;exact Time. }
destruct Work as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck s D Sys At)as Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(Yhk Yck s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(W:forall b len a,X b len ->YA b len a ->w2n bs<=w2n b ->24<=len ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros b len a I C Lo Size End.
assert(Low:88<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;lia).
pose proof(Order nib Nib)as N;pose proof C as Bounds;unfold YA in Bounds.
apply(YatZ input ctxt s0 k sys s t ret nib hp a lower X D Sys At U Pair H Limit(eq_trans Eq Nib)ltac:(lia)ltac:(lia)).
- exists b,len;repeat first[assumption|split|lia].
- exact Sites.
- exact Run.
- exact Time. }
pose proof(w2n_lt hp)as Max.
split.
- unfold Yj;apply(W msg 176);[right;left;auto|unfold YA;rewrite Yq by lia;lia|lia|lia|lia].
- assert(Pass:forall spec,call_mark spec ->YfH s tx spec ->YfH t tx spec).
{ intros spec Kind(q & r & Hq & Slot & Tr).
unfold Yo in Hq;rewrite H in Hq;injection Hq as <-.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & actual & rest & E & Sl & _).
assert(In:List.In actual fresh)by(rewrite E;apply in_elt).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2 Sl)as Read;rewrite Slot in Read;injection Read as Id.
pose proof(Ya6 s hp hp r actual(proj1 Tr)(proj1(proj1 Group actual I))Id)as Same;subst actual.
exists top,r;split;[exact P|split].
- assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
rewrite <-Slot;unfold Yj;apply(W tx 72);[left;auto|unfold YA;rewrite Yq by lia;lia|lia|lia|lia].
- apply(YVi t hp top r);[|exact(proj1 Span)].
refine(Yed s t hp r Tr Dom Byte _).
intros b len a Seg Cell.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(_ & Size & End).
pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp _ r b len Group I Seg)as Lo.
apply(W b len a);[right;right;exists r;auto|exact Cell|lia|exact Size|exact End]. }
intros(A & B);split;[exact(Pass _(or_introl eq_refl)A)|exact(Pass _(or_intror eq_refl)B)].
Qed.
End QciI.

Module QcZX.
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
Import QJf QjB QGw Qbdr Qdt5 QciI QaWS QahW Qa4i Quw QT QU Qan Qaj QQ Qa6 Qsk Q0P Qab Qai QXN QfO QJ Qcn QfY Qaa QaG QN Qar Qa3 QG Qaz Qby Qeu QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ygi5 input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->Ya9 start pl ->Yba start ws ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yat(fun b n=>(b=tx /\n=72) \/(b=msg /\n=176))item ->
Ya c(strlit "addr")addr ->YeJ c bs addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
YbT c tx ->YfO c tx ->
evaluate(Yfg,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
Yfe c t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work Cache Gap Addr Key Sk Ord Fields Links Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Mc.
assert(R:Yak c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_ & _ & _ & hp & o & f & w & Lay & _);exists hp,o,f,w;exact Lay. }
destruct(YjtT c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb Mc Addr Sk Ord R Fields Links Cache Key Run)
as(mid & last & L & End & Close & A & Km & Cm & Rm & Same & Lm).
refine(Ygn c mid t tx msg(conj Same(fun _=>Lm))_).
refine(Ygn mid last t tx msg _(Ygl last t tx msg Close)).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yaey Yfg c mid last addr v Visit(proj1(path_mapped _ _ _ _ Mc Visit))A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(Ygl mid last tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(YaMy mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(YcD mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(YhW mid mark bs addr Entry Km)Mm K Write)as Ck.
assert(Rk:Yak marked bs pl rows n bo arr tx log builder msg fence first).
{ destruct Ck as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
refine(Ygn mid mark last tx msg(Ygl mid mark tx msg Entry)_).
refine(Ygn mark marked last tx msg(YbDA mark marked bs pl rows n bo arr tx log builder msg fence first value
(Ycd mid mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Rm)Rk Mm Write)_).
refine(Ygn marked before last tx msg(Ygl marked before tx msg Next)_).
refine(Ygn before done_ last tx msg _(Ygl done_ last tx msg Exit)).
refine(YdD2 input ctxt s0 k sys before done_ bs pl rows n bo arr tx log builder msg fence first ws item kb lower v
D Sys(Yn _ _ _ _ _ _ At AtWitness)U Pair Sponge PL Order Work
(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gap Read _).
assert(Bound:clock(snd(evaluate(Yfg,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact(N.le_trans _ _ _ Time Bound).
Qed.
End QcZX.

Module Qdt6.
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
Import QJf QjB QGw Qbdr QciI Qa24 QaWS QT QU Qan Qaj QQ Qsk Q0P Qab Qai QXN QfO QJ Qcn QfY Qaa QaG QN Qar QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YjtN input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys original c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->Ya9 start pl ->Yba start ws ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yat(fun b n=>(b=tx /\n=72) \/(b=msg /\n=176))item ->
Ya c(strlit "addr")addr ->YeJ c bs addr ->
evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
Yfe c t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work Cache Gap Addr Key Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Mc.
assert(R:Yak c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_ & _ & _ & hp & o & f & w & Lay & _);exists hp,o,f,w;exact Lay. }
destruct(YYe original c c t addr v(reached_root _ _) (proj1 Mc)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(Ygl c t tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(YaMy mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(YhW c mark bs addr Entry Key)Mm K Write)as Ck.
assert(Rk:Yak marked bs pl rows n bo arr tx log builder msg fence first).
{ destruct Ck as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
refine(Ygn c mark t tx msg(Ygl c mark tx msg Entry)_).
refine(Ygn mark marked t tx msg(YbDA mark marked bs pl rows n bo arr tx log builder msg fence first value
(Ycd c mark _ _ _ _ _ _ _ _ _ _ _ _ Entry R)Rk Mm Write)_).
refine(Ygn marked before t tx msg(Ygl marked before tx msg Next)_).
refine(Ygn before done_ t tx msg _(Ygl done_ t tx msg Exit)).
refine(YdD2 input ctxt s0 k sys before done_ bs pl rows n bo arr tx log builder msg fence first ws item kb lower v
D Sys(Yn _ _ _ _ _ _ At AtWitness)U Pair Sponge PL Order Work
(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gap Read _).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact(N.le_trans _ _ _ Time Bound).
Qed.
End Qdt6.

Module Qbns.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QJ QT QN Qfo Qei Qa3 Qaa Qaf.
 
Lemma Yf0c {F}(x:state 64 F):Yl(dec_clock x)=Yl x.
Proof. destruct x;reflexivity. Qed.
Lemma frame_set_var {F}(x:state 64 F)k v:Yl(set_var k v x)=Yl x.
Proof. destruct x;reflexivity. Qed.
Lemma YiQh {F}(x:state 64 F)l:Yl(set_locals l x)=Yl x.
Proof. destruct x;reflexivity. Qed.
Section Sites.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Variables(special:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:YwI root start P allow.
Hypothesis Special:forall p,special p=true ->YEH root start P p.


End Sites.

Import QeP.
 
Section LexicalSites.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Variables(special:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:YlA root start P allow.
Hypothesis Special:forall p,special p=true ->Yadq root start P p.


End LexicalSites.

Import Qax Qao.
 
End Qbns.

Module QbDb.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QNy Qbns QeP Qac Qei QN Qa3.
Open Scope N_scope.

 
Section Cut.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Variables(mark:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:YlA root start P allow.
Local Abbreviation clean:= (checked_frame_control(fun _=>false)allow).
Local Abbreviation pre:= (contextual_prefix_check(fun _=>false)mark allow).

Theorem YdDG:pre root=true ->P(Yl start) ->
forall q x,lreach root start q x ->
P(Yl x) \/ exists p y,mark p=true /\lreach p y q x.
Proof.
intros Check Pin q x L.
assert(A:(P(Yl x) /\ (clean q=true \/pre q=true)) \/exists p y,mark p=true /\lreach p y q x).
2:{ tauto. }
induction L as[|q x q' x' L IH Step];[left;auto|].
destruct IH as[(Px & Test)|(p & y & Hit & R)].
2:{ right;exists p,y;split;[exact Hit|econstructor;eassumption]. }
destruct(mark q)eqn:Cut.
{ right;exists q,x;split;[exact Cut|econstructor;[constructor|exact Step]]. }
left.
assert(Full:forall a,clean a=true ->Yadq root start P a).
{ exact(Y0R root start P Code(fun _=>false)allow Env
ltac:(intros p Bad;discriminate)). }
destruct Step;cbn[checked_frame_control contextual_prefix_check]in Test;rewrite Cut in Test;
repeat rewrite Bool.andb_true_iff in Test;try rewrite frame_set_var;try rewrite YiQh;try rewrite Yf0c.
- tauto.
- tauto.
- split;[apply(Full p ltac:(tauto)s u None(lrs _ _ _ _ _ _ L(l_seql _ _ _))H I Px)|tauto].
- destruct(negb _);intuition discriminate.
- intuition discriminate.
- assert(C:clean p=true)by intuition discriminate.
pose proof(Full p C _ _ _(lrs _ _ _ _ _ _ L(l_wbody _ _ _ _ H H0 H1))H2)as Keep.
split;[|left;exact C].
destruct H3 as[->| ->];refine(Keep I _);rewrite Yf0c;exact Px.
- destruct dst as[[[] ?]|];intuition discriminate.
- split;[exact(Env _ _ _ _ _ _ _ L(conj eq_refl eq_refl)ltac:(tauto)H _ val H0 Px)|tauto].
Qed.
End Cut.
End QbDb.

Module QctD.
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
Import list.
Import QjB QGw QaZ7 QcYI QY QZ Qa6 QlT Qbc Qsk QaG Qaz QaO Qeu QaT Qae.
Open Scope N_scope.

Lemma YfaO {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb:
88<=w2n kb ->w2n kb+128<=w2n bs ->Yah bs tx ->
YbB x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ybx x msg ->YbT x tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n Yy ->memory y a=memory x a) \/
YdA x y(w2n kb)32 \/YdA x y(w2n(YE bs))52) ->
Yfe x y tx msg /\Ybx y msg /\YbT y tx /\
(forall addr,YeJ x bs addr ->YeJ y bs addr) /\
YbB y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low High Ord Cache Warm Fields G D B Foot.
assert(W:forall a,w2n a+8<=w2n Yy ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
pose proof(Yamh x y ws cache kb bs pl rows n bo arr tx log builder msg fence first Cache Low High Ord G D B W)as Post.
assert(Rx:Yak x bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
assert(Ry:Yak y bs pl rows n bo arr tx log builder msg fence first).
{ destruct Post as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
pose proof Rx as(hp & _ & _ & _ & H & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Ord)as Gap.
split.
- destruct Foot as[A|[A|A]].
+ apply(Y9V x y bs pl rows n bo arr tx log builder msg fence first hp Rx Ry H D B);intros;apply A;lia.
+ apply(Y9V x y bs pl rows n bo arr tx log builder msg fence first hp Rx Ry H D B);intros;apply A;right;lia.
+ exact(YarJ x y bs pl rows n bo arr tx log builder msg fence first(proj1 Ord)Gap G D B A Rx).
- split;[|split;[|split]].
+ apply(YqU x y msg ltac:(lia));[intros a[Start End];apply W;lia|exact Warm].
+ apply(Yhg x y tx Fields);intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
unfold Yj;apply W;rewrite Yq by lia;lia.
+ intros addr;exact(Yg75 x y bs pl rows n bo arr tx log builder msg fence first addr kb Rx Low High Ord G D B W).
+ exact Post.
Qed.
End QctD.

Module QcG1.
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
Import list.
Import QaA Qamw QlV QJf QjB QGw Qbdr QaZ7 QbOv QcYJ QA6 QgW Qcj QY QT QzQ QsA Qdl FirstDirectRows Qt5 QAK QZ Qap QD8 QQ Qa6 Qgr QlT Qat Qsk Q0P QaC Qac QbA Qmy QaG QN Qaq Qar Qaz Qby QDy QaO Qsz Qa4 Qeu QaT Qav.
Import QxD.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Lemma YhcV {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:
mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeH c fl ev a b ->Ybf c ev msg ->Yah bs tx ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ybx c msg ->YbT c tx ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
Yfe c t tx msg /\Ybx t msg /\YbT t tx /\
(forall addr,YeJ c bs addr ->YeJ t bs addr) /\
YbB t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Warm0 Fields Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
assert(Rx:Yak c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Prefix as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDB in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YaaA c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yh5 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(YbI _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(Yav3 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:Yv b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yv b)).
{ unfold Yj in *;cbn[owner_record record_offset];rewrite Tb;exact(YabN x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)
by exact(Yhy z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(YSu e hp fl ev msg old fresh warm a b _ Wm Gr(Yh5 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yj e msg 160=Word(Yv b))in Field.
pose proof Layout as(_ & _ & _ & _ & TF & FM & MF & FH & _).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Order)as Gap.
assert(WarmOrder:Ybx e msg).
{ apply(YqU c e msg ltac:(lia));[intros ptr Cptr;apply U1;right;unfold YA in Cptr;lia|exact Warm0]. }
assert(Q:YIV(Yv b)(array_order(table_arrays_at b))(YcT(table_arrays_at b))
(YE bs)hp(Yas b)).
{ destruct WarmOrder as(A & B).
unfold Y8 in B;unfold Yj in Field;rewrite Field in B.
change(w2n(Y8(memory e)msg 152)+88<=w2n(Yv b))in B.
left;left;rewrite Wb0;lia. }
rewrite <-Tb in T.
assert(Final:Yl(YcP c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
assert(Post:YbB u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(Y0N c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Order G1 D1 B1 U1)as Cz.
exact(YbDt e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields
(Build_record_table 160 52 56 4)b hp _ _ v2
(YcD z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)
(or_intror(or_introl eq_refl))Field Tb2 Hp Al Lim Q Me T K V Run2).
}
assert(Ru:Yak u2 bs pl rows n bo arr tx log builder msg fence first).
{ destruct Post as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay. }
split.
- refine(Ygn c e _ tx msg(YarJ c e bs pl rows n bo arr tx log builder msg fence first
(proj1 Order)Gap G1 D1 B1 U1 Rx)_).
refine(Ygn e u2 _ tx msg _(Ygl u2 _ tx msg Final)).
assert(Bwarm:List.In b warm)by(rewrite Warm;right;now left).
exact(YbVn e u2 e u2 bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b _ _ v2
Layout Ru(or_intror(or_introl Bwarm))Me eq_refl eq_refl T K V Run2).
- split.
{ apply(YqU e _ msg ltac:(lia));[|exact WarmOrder].
intros ptr Cell.
change(memory(Yl(YcP c u1(strlit "k")))ptr=memory e ptr);rewrite Final.
assert(Own:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
destruct(Bounds _ _ Own)as(Lb & Sz & Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd & Sep).
exact(YjU e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top
(proj1(YeZ _ _)Sep _ _ Own)ltac:(unfold YA in *;lia)). }
split;[|split].
+ apply(Yhg c _ tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
change(Yj(Yl(YcP c u1(strlit "k")))tx(record_offset spec)=Yj c tx(record_offset spec));rewrite Final.
assert(Own:YR bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
destruct(Bounds _ _ Own)as(Lb & Sz & Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd & Sep).
change(Yj u2 tx(record_offset spec)=Yj c tx(record_offset spec));unfold Yj.
rewrite(YjU e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _(tx+n2w(record_offset spec))%w Lb Sz Top
(proj1(YeZ _ _)Sep _ _ Own)ltac:(unfold YA;rewrite Yq by lia;lia)).
apply U1;right;rewrite Yq by lia;lia.
+ intros addr Key.
pose proof(YbDe c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(YhW c c1 bs addr eq_refl Key))as Kz.
apply(YhW u2 _ bs addr Final).
exact(Yhns e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2
Layout ltac:(rewrite Warm;right;now left) (YhW z1 e bs addr eq_refl Kz)Me T K V Run2).
+ exact(YcD u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final Post).
Qed.
End QcG1.

Module QaMY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QJf QjB QGw QNy QbDb Qatz QaBX QaCn QctD QcG1 QT Qa2 QsA Qcr QxC Qt5 Qap Qij QeP QdN QQ Qa6 QlT Qsk Q0P Qab Qao QJ Qac Qag QaG QN Qa3 Qaz Qby Qeu Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem Ye9H {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ybx h msg ->YbT h tx ->
(forall x site args,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->
Yfe h x tx msg /\Ybx x msg /\YbT x tx /\
YbB x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,YeJ h bs addr ->YeJ x bs addr) /\site=Yof) /\
(forall x site args body ls rt v z,lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Yfe h z tx msg) /\
(forall x site f args body ls rt v z,lreach opcode h site x ->YJ site f args ->
(f=strlit "u256_to_be32" \/f=strlit "is_warm_storage_key") ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Yfe h z tx msg /\globals z=globals x).
Proof.
intros M Links Ev Fr Kb K88 Kpl Order PL All Ch Wh Fh.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\Yfe h u tx msg /\
Ybx u msg /\YbT u tx /\YbB u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,YeJ h bs addr ->YeJ u bs addr).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z Eq(E & R & W & Fld & Cu & K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Ygn h u z tx msg R(Ygl u z tx msg Eq))|].
split;[change(Ybx(Yl z)msg);rewrite Eq;exact W|].
split;[change(YbT(Yl z)tx);rewrite Eq;exact Fld|].
split;[exact(YcD u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(YhW u z bs addr Eq(K addr A)). }
assert(Initial:P h)by exact(conj Ev(conj(Ygl h h tx msg eq_refl)(conj Wh(conj Fh(conj Ch(fun addr A=>A)))))).
set(Q:=fun u:state 64 F=>P u /\exists c d,YcZ u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,Yl z=Yl u ->Q u ->Q z).
{ intros u z Eq(Prior & c & d & L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(Yoe u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(Buff:forall q u f argv bdy ls rt z v,lreach opcode h q u ->YJ q f argv ->
prefix_call f=true ->QJ.entry_call u f argv bdy ls rt ->
evaluate(bdy,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->
P z /\(forall c d,YcZ u bs pl rows n bo arr tx log builder msg fence first ev c d ->
exists c' d',YcZ z bs pl rows n bo arr tx log builder msg fence first ev c' d')).
{ intros q u f argv bdy ls rt z v Visit Call Allowed En Run(E & R & W & Fld & Cu & K).
destruct(YIG h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run E(All q u Visit))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(YfaO u z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cu W Fld Gl D B)
as(Rz & Wz & Fz & Kz & Cz).
- destruct Eff as[S|W0];[left|now right].
intros ptr High;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- split.
+ exact(conj(eq_trans(f_equal(fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)
(conj(Ygn h u z tx msg R Rz)(conj Wz(conj Fz(conj Cz(fun addr A=>Kz addr(K addr A))))))).
+ intros c d Lu.
assert(Tables:Yak z bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cz as(_ & _ & _ & top & o & f' & w & Lay & _);exists top,o,f',w;exact Lay. }
exact(YcB9 u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Calls:YlA opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ(Yl u)u eq_refl Pre)as(Pu & c & d & Lu).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as(Pz & Lz).
exact(MoveQ z(Yl z)eq_refl(conj Pz(Lz c d Lu))). }
assert(Whole:YlA opcode h P Y3Z).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
pose proof(Move(Yl u)u eq_refl Pre)as Pu.
unfold Y3Z in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- exact(Move z(Yl z)eq_refl(proj1(Buff q u f argv bdy ls rt z v Visit Call Prefix En Run Pu))).
- apply bool_decide_spec in Warm;subst f.
destruct Pu as(E & R & W & Fld & Cu & K).
pose proof(Ya0o h u Q q argv(proj1 M)(MoveQ h(Yl h)eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ(Yl u)u eq_refl Ready)as(_ & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yv5)as ->.
set(en:=set_locals ls(dec_clock u))in *.
destruct(YhcV en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E(All q u Visit) (Yh5 u en fl ev c d eq_refl Car)L Order
(YcD u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)W Fld Run)
as(Rz & Wz & Fz & Kz & Cz).
apply(Move z(Yl z)eq_refl).
split;[exact(eq_trans(YbD(strlit "ev")_(Ybw _ 8)_ warm_ev en z _(proj1 Mu)Run)E)|].
refine(conj(Ygn h u z tx msg R(Ygn u en z tx msg(Ygl u en tx msg eq_refl)Rz))
(conj Wz(conj Fz(conj Cz _)))).
intros addr A;exact(Kz addr(YhW u en bs addr eq_refl(K addr A))). }
split.
2:{ split.
2:{ intros u q f argv bdy ls rt v z Visit Call Kind En Run.
set(cut:=fun p=>forallb(fun stmt=>negb(YZD f stmt))(subs p)).
assert(Test:contextual_prefix_check(fun _=>false)cut prefix_call opcode=true).
{ unfold cut;destruct Kind as[->| ->];vm_compute;reflexivity. }
destruct(YdDG opcode h Q(proj1 M)cut prefix_call Calls Test
(MoveQ h(Yl h)eq_refl Qh)q u Visit)as[End|(p & y & Hit & Tail)].
2:{ exfalso;exact(YnX _ _ _ _ _ _ Hit Tail Call). }
pose proof(proj1(MoveQ(Yl u)u eq_refl End))as Pu.
assert(Allowed:prefix_call f=true)by(destruct Kind as[->| ->];reflexivity).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as((_ & Post & _) & _).
split;[exact Post|].
exact(proj1(YIG h u z ev kb bs q f argv bdy ls rt v M Kb
Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run(proj1 Pu) (All q u Visit))). }
intros u q argv bdy ls rt v z Visit Call En Run.
pose proof(Ya0o h u Q q argv(proj1 M)(MoveQ h(Yl h)eq_refl Qh)Calls Visit Call)as Ready.
pose proof(Whole q u(strlit "warm_storage_key")argv bdy ls rt Visit Call eq_refl En z v Run(proj1 Ready))as Post.
exact(proj1(proj2(Move(Yl z)z eq_refl Post))). }
intros x site args At Here.
destruct(Yblf h x P site args(proj1 M)(Move h(Yl h)eq_refl Initial)Whole At Here)as(End & Shape).
destruct(Move(Yl x)x eq_refl End)as(_ & Rx & Wx & Fx & Cx & Kx).
exact(conj Rx(conj Wx(conj Fx(conj Cx(conj Kx Shape))))).
Qed.
End QaMY.

Module QcG2.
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
Import QJf QjB QGw Qdt6 Qan5 QaMY QaYO Qiw QY QT Qan Qap QdN QQ Qa6 QlT Qsk Q0P Qab Qai Qao QJ Qcn Qaa QN Qar Qa3 QG Qaz Qby Qeu QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ye9L input ctxt s0 k lower sys h x t bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Yat(fun base len=>(base=tx /\len=72) \/(base=msg /\len=176))cache ->
Ybx h msg ->YbT h tx ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
Yfe h t tx msg.
Proof.
intros D start main Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache Sep Warm Fields At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(proj1(Ye9H h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl Order PL All Cache Warm Fields)x site args At Here)
as(Rx & _ & _ & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YTV h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 M)At)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
refine(Ygn h x t tx msg Rx _).
refine(Ygn x c t tx msg(Ygl x c tx msg eq_refl)_).
exact(YjtN input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first target ws cache kb lower v
D Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge PL Nib Work
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep Addr
(YhW x c bs target eq_refl(Keys target Key))Run Time).
Qed.
End QcG2.

Module QbTa.
Import QaQ5.
Import Qcs Qdj.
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
Import QaA QJf QjB QGw QcZb Qh0 QcZX Qan5 QvN Qctj Qtj Qpa Q8L Qatz QaBW QcG2 Qa4k QaYO QCE Q8u Qb91 Quw Qiw Qbb Qas QY QT QU Qan Qp7 Qap Qg6 QaD QaI QdN QQ Qa6 Qsk Qa9 Q0P Qab Qai Qbn Qao QJ Qcn QeR Qac QbW Qaa Qaf3 QaG QN Qar Qa3 QG Qaz Qby QaO Qad Qeu Qbm Qcd QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Lemma YbgU {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YcB s bs ->
(w2n key+27<=w2n bs+80 \/ (w2n Yy<=w2n key /\ w2n key+20<=dimword 64)) ->
YeJ s bs key.
Proof.
intros RM Index[Low|High];[right|left;exact(conj Index High)].
destruct RM as(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct Index as(hb & b & Hb & Sb & Rb & Wb).
unfold Yo in Hb;rewrite H in Hb;injection Hb as <-.
assert(O:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybp;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaP s base)specs items ->List.In spec specs ->
Yaj s base(record_offset spec)(Yv q) ->YaM s hp q ->Yas q=20 ->Y5y hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybg s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(Ya6 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaC])old YaC b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem Ydak input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
(w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target /\ w2n target+20<=dimword 64)) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
YbS x bs tx ->YfO h tx ->(G t /\R t) /\YbS t bs tx /\Yfe h t tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix Marks.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YLI h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(Yalu head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b Yof read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YTV h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YKU u target read_args op ol ort(YcV _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0 & _ & _ & _ & _ & _ & Lim0 & BT0 & TF0 & FM0 & MF0 & FH0 & _).
pose proof(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(Ydja input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low
(YhW u e bs target eq_refl(Keys target Key))
(YcD u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcK u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Gz & Rz).
pose proof(YgX h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(Yb47 input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(YhW u e bs target eq_refl(Keys target Key))
(YcD u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcK u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & First).
pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(YbgU z bs pl rows n bo arr tx log builder msg fence first target RMz
(proj2(YdD x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YaAz x target args p ls rt(YcV _ _ _ _(proj1 M)At)Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split.
{ exact(Ydi9 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(YhW z c bs target Close Kz)
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YzO pl bs msg next ltac:(lia)ltac:(lia)LocZ)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time). }
split.
{
exact(YftN input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(YhW z c bs target Close Kz)
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
(YdD x c bs tx eq_refl Ix)Run Time). }
pose proof(YhW z c bs target Close Kz)as Kc.
pose proof(proj2(proj1(proj2 Gh)))as Fh.
pose proof(Ye9L input ctxt s0 k lower sys h u z bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target Yof read_args _ ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache
ltac:(intros base len r l I;apply(Sep base len r l);tauto) (proj1(proj1(proj2 Gh)))Fh
Visit Called Enter Read Tz)as Orig.
assert(Prev:Yfe h c tx msg)by exact(Ygn h z c tx msg Orig(Ygl z c tx msg Close)).
refine(Ygn h c t tx msg Prev _).
refine(Ygi5 input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first target ws next kb lower v
D Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge PL Nib Work
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
_ Ax Kc(All _ _ At)Order _(proj2 Prev Marks)Run Time).
- intros base len r l I;apply(GapZ base len r l);tauto.
- change(YbT(Yl x)tx);rewrite Close;exact(proj2(proj1(proj2 Gz))).
Qed.
End QbTa.

Module QaGe.
Import Qcs Qdj Qar QaLN.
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
Import list.
Import QJf QjB Qan5 QcZa Qctj Qtj Qpa Qatz Qa4k QaYO QCE Q8u Qiw QdP Qas QY QT QU QR6 Qtr Qan Qp7 Qap QaD QBT QdN QQ Qa6 Qsk Q0P Qab Qai Qao QJ Qcn QeR Qi8 Qaa Q6C QN Qa3 QG Qcaf Qaz Qby QdZ Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma YTt {F}(h x:state 64 F)ev cm target kb site args p ls rt:
mapped h ->YG ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach opcode h site x ->YJ site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
p=Yh guestFn_set_storage /\
Ya(set_locals ls(dec_clock x))(strlit "addr")target /\
Ya(set_locals ls(dec_clock x))(strlit "key")kb.
Proof.
intros M Fr Ev Kb Fit Safe Ptr Cell At Here En.
assert(T:Ya x(strlit "target")target).
{ destruct(YBI Yb46(strlit "set_storage")opcode
Yof h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(YTV h mid ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell
(YEt _ _ _ _ _ Prefix))as T.
unfold Ya;rewrite(YiQ(strlit "target")Yof _ _ _ ltac:(vm_compute;reflexivity)Rest);exact T. }
assert(K:Ya x(strlit "key")kb).
{ destruct(YBI YdjE(strlit "set_storage")opcode
(Dec(strlit "key")One(Var Global Yd2)YcqF)h x site args eq_refl At Here)as(mid & Prefix & Rest).
destruct evm_startup_checks as(_ & _ & Closed & _).
pose proof(proj2(YpJ _ _ Closed _ _ _ _(proj1 M)(proj2(proj2 Yg9v))
(YEt _ _ _ _ _ Prefix)))as G.
apply Yl1 in Rest;destruct Rest as[[-> _]|(v & E & _ & Next)];[contradiction|].
change(FLOOKUP(globals mid)Yd2=Some v)in E;rewrite G in E;unfold Yd2 in E;rewrite Kb in E;injection E as <-.
unfold Ya;rewrite(YiQ(strlit "key")YcqF _ _ _ ltac:(vm_compute;reflexivity)Next).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(Yfo _ _ _ _ _ _ At Here)as Args.
change(List.In args[YcbO])in Args;destruct Args as[<-|[]].
destruct En as(vs & A & Look & _).
unfold Ya in T,K;cbn[YcbO OPT_MMAP eval]in A;rewrite T,K in A.
destruct(FLOOKUP(locals x)(strlit "new_value"))as[value|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YcV _ _ _ _(proj1 M)At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
repeat split;reflexivity.
Qed.

Theorem Ybub input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yat(YH5 pl)cache ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(YbS x bs tx ->YbS t bs tx).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Yalu head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YTV h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 M)At)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(Ydja input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(YhW x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- intros Ix.
exact(YftY input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(YhW x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(YdD x c bs tx eq_refl Ix)Run Time).
Qed.
End QaGe.

Module QctE.
Import QaQ5.
Import Qcs Qdj.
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
Import QJf QjB QcZc QcZW Qh0 Qan5 QvN Qtj Qpa Q8L Qatz QbTa QaBW QaGe Qa4k QaYO QCE Q8u Qiw Qas QY QT QU Qan Qp7 Qap QaD QdN QQ Qa6 Qsk Q0P Qab Qai Qcf Qao QJ Qcn QeR Qac QNg Qaa QN Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YdEO input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
(w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target /\ w2n target+20<=dimword 64)) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
YbS x bs tx ->base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yll sp(globals x) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->
Ya0 x ev rec ->Ya0 t ev rec /\memory t watch=memory x watch.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix Base Bs HighPtr High Below Live.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YLI h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(Ybub input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YzO pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia)Loc)Gh Rh Visit Called Enter Read Tz)
as((Gz & Rz) & _).
destruct(Yalu head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b Yof read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YTV h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YKU u target read_args op ol ort(YcV _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(YgX h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(Yb47 input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(YhW u e bs target eq_refl(Keys target Key))
(YcD u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcK u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & _).
pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(YbgU z bs pl rows n bo arr tx log builder msg fence first target RMz
(proj2(YdD x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YaAz x target args p ls rt(YcV _ _ _ _(proj1 M)At)Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split.
- exact(YfLJ input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb ev rec D Map Base Sys(Yn _ _ _ _ _ _ Hit Body)
U P Work Bs ltac:(lia)Fr(YhF x c ev rec eq_refl Live)
Ax(All _ _ At)Order PL Gap After O BA Low
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(YhW z c bs target Close Kz)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
- exact(YfLK input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb sp watch D Map Base Sys(Yn _ _ _ _ _ _ Hit Body)
U P Work Bs ltac:(lia)HighPtr High Below Ax(All _ _ At)Order PL Gap After O BA Low
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(YhW z c bs target Close Kz)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
Qed.
End QctE.

Module QciJ.
Import Qcs Qdj.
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
Import QbS3 Qtj Qpa QCE Qas QT QU Qan Qp7 QaD QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qac Qaa QN QG QaDn QaSr QdZ.
Import QaSB QbXX QaAn Qcf Qap.
Import QaC7.
Import Qap0 QNg.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation body:=(Yh guestFn_set_storage).

Theorem Ydao input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
account_key_phase true s tx target ->YeJ s bs target ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin,(YDZ s ->YDZ en) /\(forall ev rec,YG ev ->Ya0 s ev rec ->Ya0 en ev rec) /\(forall sp watch,Yll sp(globals s) ->w2n sp<=w2n watch ->scratchStart<=w2n watch ->memory en watch=memory s watch) /\
mapped en /\G en /\R en /\Ya en(strlit "addr")target /\
Ya en(strlit "key")kb /\Ya en(strlit "outer")address /\
evaluate(Yawd,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(Y9k s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcK x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YbnT input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg Read ltac:(lia))as(Ga & Ra).
exists en,fin;split;[exact Width|split].
{ intros ev rec Fr Live.
apply(YpM after en ev rec Frame).
exact(YcZN input ctxt s0 k account after target v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec
D Map(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))
(account_key_phase_frame true s account tx target Entry Phase)Arg Fr
(YpM s account ev rec Entry Live)U P Read ltac:(lia)). }
split.
{ intros sp watch Ptr Below High.
rewrite(f_equal(@memory 64 _)Frame:memory en=memory after),<-(f_equal(@memory 64 _)Entry:memory account=memory s).
exact(YaXu input ctxt s0 k account after target v watch sp lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))
(account_key_phase_frame true s account tx target Entry Phase)Arg
ltac:(rewrite(f_equal(@globals 64 _)Entry:globals account=globals s);exact Ptr)Below High U P Read ltac:(lia)). }
refine(conj _(conj(MoveG after en Frame Ga)(conj(MoveR after en Frame Ra)
(conj Ad(conj K(conj _(conj Tail Exit))))))).
- pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))].
- destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot).
Qed.
End QciJ.

Module QctF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaSB QaRR QcY8 QaC7 QT QU Qap QaD QsK QQ Qab Qcf QJ QxQ Qim QNM QF6 QazE QN Qaq Qar Qx2 QGf Qad QeE Qcd QbJv Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import ListNotations.

Theorem journal_word {F}(s t:state 64 F)hp log inner key value ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YaM s hp inner ->
w2n log+YH<=w2n(Yv inner) ->w2n log+YH<=w2n hp ->

FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")(Yv inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Lim Row Far Room J Cap T K V Run.
pose proof(w2n_lt hp)as Dim.
destruct(Ybl9 _ s s t hp log inner key value ret Row M H Lim ltac:(lia)J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & count & At & Ev & Fr & _ & Te & Ke & Ve & Al & Span & _ & Ge & De & Be & Jf).
set(top:=Yaa hp(n2w(Yas inner)))in *.
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:YaM en top inner).
{ apply(YVi en hp top inner);[|exact(proj1 Span)].
apply(Yed s en hp inner Row De Be).
intros b len a Seg C.
pose proof(Yil s hp inner b len Row Seg).
pose proof(YHK s hp log inner Row Far log YH b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YA,YS in *;lia. }
intros a High;rewrite(f_equal(@memory 64 _)Fr:memory t=memory fin).
change scratchStart with(w2n Yy)in High.
rewrite(YJ9 en fin top inner key value rv(proj1 R)Hen(proj2 Span)
(path_mapped _ _ _ _ M At)Te Ke Ve Ev a High).
apply Jf;lia.
Qed.

Theorem YcE0 {F}(s t:state 64 F)hp log target key ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YaM s hp target ->
w2n log+YH<=w2n(Yv target) ->w2n log+YH<=w2n hp ->
YDZ s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "inner")(Yv target) ->Ya s(strlit "key")key ->
evaluate(YGT,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit Tr Far Room Width J Cap T K Run.
destruct(YfwZ s t hp target key ret Width M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=Yaa hp(n2w 32))in *.
assert(He:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Re:YaM en h target).
{ apply(Yqf en hp h target);[apply(Yed s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;left;pose proof(YAV s hp target b len Tr Seg);unfold YA in W;lia. }
intros a High;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin).
rewrite(journal_word en fin h log target key hp rv Me He(proj2 Span)Re Far ltac:(lia)Je C Tab Key Val Ev a High).
apply Old;right;change scratchStart with(w2n Yy)in High;lia.
Qed.
End QctF.

Module Qdt7.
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
Import QaRR QT Qah Qap QFC Qbw QMk Qgt Qoe QQ QH4 Qat Qcf QJ Qac Qbs QN Qad QbU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.


Theorem Yau0 {F}(s t:state 64 F)name hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yb34 name,s)=(None,t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit Run.
destruct(YcW s t(Some name)_ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
pose proof(Yfdo(dec_clock s)vs ls rt body(proj1 M)Lookup)as Lex.
pose proof(table_decl)as D.
unfold lookup_code in Lookup;rewrite(proj1 M),D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
intros a High;change(memory(Yl t)a=memory s a);rewrite Frame.
change(Yh guestFn_htab_new)with(DecCall(strlit "t")One(strlit "alloc")[panLang.Const(n2w 88)]table_fields)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(av & pc & ll & sh & val & u & last & A & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;injection A as <-.
assert(C:code en=Yi)by exact(proj1 M).
unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdK st u(n2w 88)val C eq_refl Call)as(p & Ptr & Room & Lim & -> & Mem & G)end.
change(Yo s p)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n hp+88<=w2n(Yaa hp(n2w 88)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in * end.
pose proof(proj1(YP _ _ _ _ Call M))as Cu.
assert(W:YeI table_fields bound a).
{ apply(Yfdm bound hp a);[exact Cu|reflexivity| |change scratchStart with(w2n Yy)in High;lia].
intros key shape Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold YH3;unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE.
repeat match goal with |-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key shape Known). }
change(memory last a=memory s a).
rewrite(YgH table_fields bound a Cu W(table_fields,bound)(reached_root _ _)ltac:(vm_compute;reflexivity)_ _ Tail).
change(memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qdt7.

Module QcG3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qdt7 QctF QaSB QU Qap QaD Qu7 QQ QH4 QD5 Qcf Qac QNM QF6 QN Qaq Qar QBY Qad QeE Qcd.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Lemma Yfa7 {F}(s t:state 64 F)tx hp log kb target registry addr:
mapped s ->Ym1 s tx hp log kb target registry ->w2n log+YH<=w2n hp ->
Ya s(strlit "outer")(Yv target) ->
Ya s(strlit "addr")addr ->evaluate(Yo3,s)=(None,t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M(_ & _ & Base & Al & H & Fit & J & Cap & (Tr & Far & _) & _)Bound T K Run.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(YaCy mid t target hp addr(strlit "outer")(strlit "addr")(strlit "inner")
(YP _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YP _ _ _ _ Alloc M)).
assert(He:Yo en h)by(change(Yo(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Re:YaM en h target).
{ apply(Yqf en hp h target);[apply(Yed s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YAV s hp target b len Tr Seg);unfold YA in W;lia. }
intros a High;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin).
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,G by(cbn;tauto);exact J).
assert(Cen:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite Gl,G by(cbn;tauto);exact Cap).
rewrite(journal_word en fin h log target addr hp rv Me He(proj2 Span)Re Far ltac:(lia)Jen Cen Tab Key Val Ev a High).
rewrite(f_equal(@memory 64 _)Entry:memory en=memory mid).
exact(Yau0 s mid(strlit "inner")hp M H Fit Alloc a High).
Qed.
End QcG3.

Module QbGH.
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
Import QaB Qctg QeH QY QT Qah QU QaMR QcD QJl QMO QJB QZ Qoi QxD Qba QaD QaI QQ QH4 QD5 Qab QcgI QJ Qac QV0 Qie Qim QNM QF6 Qbf QaG QN Qaq QwO Qar QhU QLc QCw QBY Qad QeE Qcd Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Permutation.
Import lemmas.
Theorem Yg2I {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
YaM s hp outer ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yat(fun b n=>b=log /\n=YH)outer ->
w2n Yy<=w2n key ->w2n key+Yas outer<=dimword 64 ->
mapped s ->Ya s(strlit "t")(Yv outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\Yv row=Yv outer /\
Yas row=Yas outer /\YaM t top row /\(forall b n,w2n b+n<=w2n hp ->Yat(fun c len=>c=b /\len=n)outer ->Yat(fun c len=>c=b /\len=n)row) /\
(forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->YS b n log YH ->
Yat(fun c len=>c=b /\len=n)outer ->YA b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away High KeyFit M T K V Run.
destruct(YWF _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yil s hp outer b len Row Seg);pose proof(Away log YH b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YS in *;lia. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(R:YaM en next outer)by exact(Yqf en hp next outer(Yed s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YF6(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(YYJ en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(After:exists r,Yv r=Yv outer /\Yas r=Yas outer /\YaM fin top r /\(forall b n,w2n b+n<=w2n hp ->Yat(fun c len=>c=b /\len=n)outer ->Yat(fun c len=>c=b /\len=n)r)).
{ destruct(Yc2S en fin next outer key(Word value)rv R P A(proj2 Grow)High KeyFit Me Te Ke Ve SetRun)as[Same|(ns & ord & ht & Ht & _ & Moved)].
+ exists outer;exact(conj eq_refl(conj eq_refl(conj(Yqf fin next top outer Same More)(fun b n _ D=>D)))).
+ unfold Yo in Ht,Pt;rewrite Pt in Ht;injection Ht as <-.
exists(relocated_row outer next ns ord);refine(conj eq_refl(conj eq_refl(conj Moved _)));intros b len Below D.
apply(Yc5i fin outer next ns ord top b len(proj1 Moved));[lia|exact(D _ _ _ _(conj eq_refl eq_refl)(or_introl(conj eq_refl eq_refl)))]. }
destruct After as(r & Id & Width & Done & Disjoint);exists top,r;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|].
refine(conj Aq(conj _(conj Id(conj Width(conj(YhL fin t top r Frame Done)(conj Disjoint _))))));[lia|].
intros b len x Low Size Top ApartLog Outer Cell.
change(memory(Yl t)x=memory s x);rewrite Frame;transitivity(memory en x).
- apply(YF4 en fin next outer key value rv x(proj1 R)P(proj2 Grow)Me Te Ke Ve SetRun).
exists b,len;refine(conj Low(conj Size(conj _(conj _ Cell))));[lia|].
exact(proj1(YeZ _ _)Outer b len(conj eq_refl eq_refl)).
- apply Mem;unfold YA in Cell;unfold YS in ApartLog;lia.
Qed.


Theorem Yg2J {F}(s t:state 64 F)hp log target key val ret owns peers:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->w2n Yy<=w2n key ->w2n key+Yas target<=dimword 64 ->
Ya s(strlit "t")(Yv target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
YcS s hp owns(target::peers) ->
(forall q,List.In q peers ->Yv target<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log YH ->evaluate((Yh guestFn_jset),s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
Yv row=Yv target /\Yas row=Yas target /\
YaM t top row /\YcS t top owns(row::peers) /\
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr High KeyFit T K V Group Ne Bounds Log Run.
pose proof(proj2(proj1 Group target(or_introl eq_refl)))as Safe.
assert(Away:Yat(fun b n=>b=log /\n=YH)target).
{ intros b n c k[-> ->]D;exact(Safe _ _ _ _ Log D). }
destruct(Bounds _ _ Log)as(_ & _ & End).
destruct(Yg2I s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap Away High KeyFit M T K V Run)
as(top & row & P & A & Grow & Id & Width & Done & Apart & Keep).
assert(Each:forall q b len,List.In q peers ->YV q b len ->
(88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\YS b len log YH /\
Yat(fun c k=>c=b /\k=len)target).
{ intros q b len I Seg.
destruct(proj1 Group q(or_intror I))as((Base & W & Wide & Rep) & Gap).
split;[exact(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)|].
split;[specialize(Gap _ _ _ _ Log Seg);unfold YS in *;tauto|].
intros x n c k[-> ->]D;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len c k Seg D). }
assert(Peers:forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
{ intros q b len a I Seg W;destruct(Each q b len I Seg)as((L & N & E) & Gap & S);exact(Keep b len a L N E Gap S W). }
exists top,row;refine(conj P(conj A(conj Grow(conj Id(conj Width(conj Done(conj _(conj _ Peers)))))))).
- apply YbHw.
+ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Yki s t hp top owns peers
(Ywe s hp owns(target::peers)peers(fun q I=>or_intror I)Group)(proj1 Grow)D B Peers).
+ exact(proj1 Done).
+ intros b n c k O D.
refine(Apart b n(proj2(proj2(Bounds _ _ O)))_ b n c k(conj eq_refl eq_refl)D).
intros x m d l[-> ->]S;exact(Safe _ _ _ _ O S).
+ intros q I _.
assert(Gap:Yat(YV q)row).
{ intros b n c k Seg D;destruct(Each q b n I Seg)as((_ & _ & E) & _ & S).
exact(Apart b n E S b n c k(conj eq_refl eq_refl)D). }
exact(conj Gap(apart_sym q row Gap)).
- intros b len a O Gap W;destruct(Bounds _ _ O)as(L & N & E).
refine(Keep b len a L N E Gap _ W);intros x m c k[-> ->]S;exact(Safe _ _ _ _ O S).
Qed.

Theorem YdVG {F}(s t:state 64 F)hp log target key owns peers:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->w2n Yy<=w2n key ->w2n key+Yas target<=dimword 64 ->
Ya s(strlit "outer")(Yv target) ->Ya s(strlit "addr")key ->
YcS s hp owns(target::peers) ->
(forall q,List.In q peers ->Yv target<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log YH ->evaluate(Yo3,s)=(None,t) ->
exists top row src,Yo t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n Yy /\
Yv row=Yv target /\Yas row=Yas target /\
Yv src=hp /\Yas src=32 /\YaM t top src /\Yd5 t(Yv src) /\
Ya t(strlit "inner")(Yv src) /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
YcS t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->Yv src<>Yv q) /\
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log Run.
unfold Yo3 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YabH,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(Yakj s mid(strlit "inner")hp owns _ M H Base Fit Al Group
(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(YaCy mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(YP _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YP _ _ _ _ Alloc M)).
assert(He:Yo en h)by(change(Yo(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Ge:YcS en h owns(target::src::peers)).
{ eapply(Yki mid en h h owns _(Yaf5 mid h owns(src::target::peers) (target::src::peers)ltac:(intros;cbn;tauto)Peers) (N.le_refl _)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Entry). }
assert(Re:YaM en h target).
{ apply(Yqf en hp h target);[apply(Yed s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YAV s hp target b len Tr Seg);unfold YA in W;lia. }
assert(Ne':forall q,List.In q(src::peers) ->Yv target<>Yv q).
{ intros q[<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(Yg2J en fin h log target key hp rv owns(src::peers)Me He(proj2 Span)
ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Re High KeyFit Tab Key Val Ge Ne'
ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)
as(top & row & P & At & Grow & Id & Size & Done & Gf & Keep & Rest).
assert(Same:forall b len a,YV src b len ->YA b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(Yl t)a=memory(Yl mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:Yaj mid(Yv src)24(n2w 0))by(rewrite Addr;exact(YcsT s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YbqZ mid h src Ready Z)as(Src & Empty & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exists top,row,src;split;[change(Yo(Yl t)top);rewrite Exit;exact P|].
split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]].
split;[exact(Yqf t h top src(Yed mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold Yd5,Yj;rewrite(Same(Yv src)88);[exact Empty|left;auto|].
unfold YA;rewrite Addr,Yq by(pose proof(w2n_lt h);lia);lia.
- split;[unfold Ya;rewrite(QxD.kl _ _(strlit "inner")_ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(QxD.kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+ eapply(Yki fin t top top owns _(Yaf5 fin top owns(row::src::peers) (src::row::peers)ltac:(intros;cbn;tauto)Gf) (N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
* intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
+ split.
* intros q[<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
* split.
-- intros b len a O Gap W;change(memory(Yl t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YA in W;lia))).
-- intros q b len a I Seg W;change(memory(Yl t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq & Wq & Wide & Rep).
pose proof(Ycu s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold YA in W;lia))).
Qed.

Theorem YdVF {F}(s t:state 64 F)hp log target key valuekey ret owns peers:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
YaM s hp target ->w2n Yy<=w2n key ->w2n key+Yas target<=dimword 64 ->
Ya s(strlit "outer")(Yv target) ->Ya s(strlit "addr")key ->
YcS s hp owns(target::peers) ->
(forall q,List.In q peers ->Yv target<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log YH ->Ya s(strlit "key")valuekey ->
eval s YCp=Some(ValWord(n2w 1)) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
exists top row src,Yo t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n Yy /\
Yv row=Yv target /\Yas row=Yas target /\
Yv src=hp /\Yas src=32 /\YaM t top src /\
YcS t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->Yv src<>Yv q) /\
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YV q b len ->YA b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log KV Guard Run.
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yo3,s)=(None,u))in Sel.
destruct(YdVG s u hp log target key owns peers M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log Sel)
as(h & row & src & Ptr & A & Grow & Id & Width & Addr & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,Y3l k ->keeps_key k Ydm Yo3=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_ & Table)Checked;exact(Yao _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(Yd3W u t h log src valuekey ret owns(row::peers) (YP _ _ _ _ Sel M)Ptr(proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready(or_introl Empty)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)Gu Nu
ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Tail)
as(top & updated & Pt & At & Span & Eq & W & Rt & Gt & Keep' & Rest').
exists top,row,updated;split;[exact Pt|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End QbGH.

Module Qcam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaA QaB Qctf QctF QcGE QcG3 QaSB QbS2 QbGH Qa9F QbaY QaOG QaC7 QeH Qas QY Qah QU QJB QLb Qp7 Qap Qba QaD QQ Qcf QbN QbW QaG QN Qar QCw QBY QaO Qad Qbm QaT Qcd Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Import panProps.
Import Parameters.
Theorem YcAU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec:
let builder:=BuilderKeyBuffer buf in
mapped s ->Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
YEU s tx prior log kb address lo items hp outer registry count ->
w2n log+YH<=w2n tx ->(w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)) ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
YDZ s ->YG ev ->Ya0 s ev rec ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->Ya0 t ev rec /\forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M(prev & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & PF & Cover & Choice)After Low Addr K Table Four Fr Stack Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(Room:w2n log+YH<=w2n hp)by lia.
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(Yaa0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
set(rest:=YQX outer active).
assert(Group:YcS s hp owns(outer::(items++rest))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(Yrl _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yv outer<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))]. }
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Yo3,s)=(None,u))in Sel.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _).
assert(SizeOuter:Yas outer=20).
{ destruct(Ybg _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yv outer=Yv q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj s tx 32=Word(Yv q))in Sq;congruence).
rewrite(Ya6 s hp hp outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
assert(Use:w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+Yas outer<=dimword 64))by(now rewrite SizeOuter).
destruct(match Use with
| or_introl Early => YbLf s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro
(YahZ s tx hp log kb outer registry target Live Early)Table Addr Group Diff Bounds Log Sel
| or_intror Hi => YdVG s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro
(proj1 Hi) (proj2 Hi)Table Addr Group Diff Bounds Log Sel
end)
as(h & row & src & PtrU & A & Grow & Id & Width & New & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,Y3l k ->keeps_key k Ydm Yo3=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_ & Closed)Checked;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
split.
2:{ intros watch High.
rewrite <-(Yfa7 s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(YcE0 u t h log src kb ret(YP _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)
_
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read. }
refine(YcEY u t h log src kb ret ev rec(YP _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)Fr
(Yfa6 s u tx hp log kb outer registry target ev rec M Live Room Fr Stack Table Addr Sel)_
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr & Earlier & Far & _).
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[YCp evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcU _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yv r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(Yv r))s)in *.
assert(T:Ya u(strlit "inner")(Yv r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
split.
2:{ intros watch High.
refine(YcE0 u t hp log r kb ret M H Fit(YhL s u hp r eq_refl Tr)Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read. }
refine(YcEY u t hp log r kb ret ev rec M H Fit(YhL s u hp r eq_refl Tr)Far Room Fr(YpM s u ev rec eq_refl Stack)_ J Cap T Ku Tail).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End Qcam.

Module QcZY.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import QdV QaA Qbb Qas QY QT QU QlY QZ Qarm Qg6 QaI QQ Qgr QfY Qac Qapo QaG Qaq Qar QaO Qad QaT Qcd.

Open Scope N_scope.

Definition Ylvj {F}(s:state 64 F)base off bytes key:=
exists hp row,Yo s hp /\Yaj s base off(Yv row) /\
YaM s hp row /\Yas row=bytes /\YbN3 s hp row key.




Section RuntimeMark.
Context {F}(s t en fin:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)
(msg fence first:word 64)(owner:message_table_owner)(spec:record_table)
(record_bytes bytes:N)(key:word 64)(ret:panSem.v 64).
Local Abbreviation R:=(fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation base:=(owner_record owner bs tx msg).
Local Abbreviation Query:=(fun st=>Ylvj st base(record_offset spec)bytes key).



End RuntimeMark.
End QcZY.

Module QaYR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas QdV QaB Qcp QT QU QQ Qn5 QKg Qab QfY QJ Qac QaG QN QaO Qae QaT QaA Qbf Qa0.
Import Qnu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(Ymp(Yh guestFn_get_account_optional)).
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QaR QbA.
Import Parameters.
Import QaDS Qip QNr QRr Qg6 Qaqv QavO Qaq.
Import finite_map.
Import Qaia Ql2.
Section BlockRows.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:builder_region.
Variables msg fence first child:word 64.
Local Abbreviation Tables:=(@Yasf F bs pl rows n bo arr tx log builder msg fence first child).
Theorem Yfvw(s t:state 64 F)key rv:
YG child ->mapped s ->Tables s ->Ya s(strlit "addr")key ->
(((YcB s bs /\w2n Yy<=w2n key /\w2n key+20<=dimword 64) \/ YV0 s bs key) \/YeR s bs 72 20 key) ->
(forall en last,reached block_lookup_tail s after_block_read en ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->Tables en ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->Tables last) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->Tables t.
Proof.
intros Fr M Seed Key Query Witness Run.
destruct(YoL _ _ s t key rv(reached_root _ _) (proj1 M)Key Run)
as[Eq|(en & fin & before & last & v & Site & Frame & K & Record & Next & Kb & Wsite & Read & Exit)].
- exact(YbKU _ _ _ _ _ _ _ _ _ _ _ _ _ s t Eq Seed).
- pose proof(YbKU _ _ _ _ _ _ _ _ _ _ _ _ _ s en Frame Seed)as(R & Links & floor & a & b & Room & Rows).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
destruct(YDx en bs pl rows n bo arr tx log builder msg fence first child floor a b R Rows(proj1 Links)(proj2 Links))as(hp & H & Al & Fit & Rebased).
pose proof(YcgD en fin bs pl rows n bo arr tx log builder msg fence first hp child a b key v Me R H Fr Rebased(proj1 Links)(proj2 Links)K Record)as Preserved.
assert(Rt:Yak fin bs pl rows n bo arr tx log builder msg fence first).
{ destruct Query as[[(Index & High & End)|Heap]|Resident].
- exact(proj1(Y5F en fin bs pl rows n bo arr tx log builder msg fence first key v R
(YmT s en bs Frame Index)High End Me K Record)).
- exact(Yanh en fin bs pl rows n bo arr tx log builder msg fence first key v R
(YCK s en bs key Frame Heap)Me K Record).
- exact(proj1(Ya8M en fin bs pl rows n bo arr tx log builder msg fence first key v Me R(Ynf s en bs 72 20 key Frame Resident)K Record)). }
assert(Lt:Ybf fin child msg).
{ pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Lo & Hi & _).
apply(YhkI en fin child msg fence first Fr Lo Hi);[| |exact Links].
- exact(YazT en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record).
- intros addr Low End;exact(YdjT en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record
fence(w2n first-w2n fence)addr(or_intror(conj eq_refl eq_refl))ltac:(unfold YA;lia)). }
assert(Post:Tables fin)by(split;[exact Rt|split;[exact Lt|exists hp,a,b;auto]]).
assert(Scratch:FLOOKUP(globals before)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ change(FLOOKUP(globals(Yl before))(strlit "scratch_ptr")=FLOOKUP(globals(Yl s))(strlit "scratch_ptr"));rewrite Next,<-Frame.
apply(proj1(YaiP en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record));unfold Ywm;cbn[List.map List.In];tauto. }
exact(YbKU _ _ _ _ _ _ _ _ _ _ _ _ _ last t Exit
(Witness before last Wsite Kb Scratch(YbKU _ _ _ _ _ _ _ _ _ _ _ _ _ fin before Next Post)Read)).
Qed.


End BlockRows.
End QaYR.

Module QaYS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas QdV QaB Qcp QT QU QQ Qn5 QKg Qab QfY QJ Qac QaG QN QaO Qae QaT QaA Qbf Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(Ymp(Yh guestFn_get_account_optional)).
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QaR QbA.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import QG Qai QaDS QKO QV8 Qad QKX Qbf QaR QVu Qcp QazG QeE Qcd Qa4 Qan Qcs Qao Qf9 QbG QZ Qar.
Local Opaque guestAst.
Theorem YhqV input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first child nib sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock last ->
Yasf bs pl rows n bo arr tx log builder msg fence first child en ->
w2n YF<=w2n bs ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YG child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
(forall off,off=168 \/ off=176 ->w2n bs<=w2n(Y8(memory en)child off)) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->
Yasf bs pl rows n bo arr tx log builder msg fence first child last.
Proof.
intros D start Site U P Time(Tables & Links & floor & a & b & Room & Rows)Sponge Nib Below Fr Sp Cap Order Run.
destruct(YDx en bs pl rows n bo arr tx log builder msg fence first child floor a b Tables Rows(proj1 Links)(proj2 Links))as(hp & Ptr & Al & Fit & Reb).
pose proof Tables as(h & old & fresh & warm & H & _ & _ & Bs & Tx & Fence & Msg & Top & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(YwJ input ctxt initial k en last lower bs hp nib rv D Site U P Time Ptr Al ltac:(lia)Sponge Nib Below Run)
as(next & Stop & Align & Span & Block & Ts & Dom & Byte & Cells).
pose proof(Y0k en last bs pl rows n bo arr tx log builder msg fence first hp next Tables Ptr Stop Align Span Block Ts Dom Byte Cells)as Rt.
assert(High:forall addr,w2n child<=w2n addr ->memory last addr=memory en addr).
{ intros addr Bound;pose proof(proj1 Fr)as Low.
exact(YadZ input ctxt initial k en last rv nib addr hp sp lower D Site ltac:(lia)Ptr Fit Sp ltac:(lia)U P Time Nib ltac:(change(w2n Yy)with scratchStart in Fit;lia)Run). }
assert(C:forall f,f<=176 ->Y8(memory last)child f=Y8(memory en)child f).
{ intros f Fld;unfold Y8;f_equal;apply High;rewrite Yq by lia;lia. }
assert(MsgCell:forall f,f<=160 ->Y8(memory last)msg f=Y8(memory en)msg f).
{ intros f Fld;unfold Y8;f_equal;apply Cells;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof Reb as(Pa & Pb & Wa & Wb & Ra & Rb & Apart).
assert(Keep:forall r,w2n bs<=w2n(Yv r) ->YaM en hp r ->YaM last hp r).
{ intros r Low R;apply(Yed en last hp r R Dom Byte).
pose proof R as((Base & Width & Wide & Rep) & _);intros p size addr Seg(Lo & Hi).
pose proof(Yfbj en hp r p size R Seg).
pose proof(Ycu en hp _ _ _ _ Rep Base Wide p size Seg)as(_ & _ & End).
apply Cells;lia. }
split;[exact Rt|split].
- unfold Ybf in *;rewrite !C,!MsgCell by lia;exact Links.
- exists hp,a,b;split;[exact Room|]. unfold YeH;rewrite !C by lia.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Keep a ltac:(rewrite Pa;apply Order;auto)Ra)(conj(Keep b ltac:(rewrite Pb;apply Order;auto)Rb)Apart)))))).
Qed.
End QaYS.

Module Qdt8.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY Qjc QT QU QZ QaI QQ QcZY Qmy Qbf QaG Qaq Qar Ql2 Qad Qa4 Qbo QeE Qcd Qae.

Import QS6 Qnu.
Open Scope N_scope.

Theorem Ylvk {F}(s t:state 64 F)hp stop base off bytes key:
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->Yj t base off=Yj s base off ->
(forall row,Yaj s base off(Yv row) ->YaM s hp row ->
forall b len a,YV row b len ->YA b len a ->memory t a=memory s a) ->
YeR s base off bytes key ->YeR t base off bytes key.
Proof.
intros Ptr Next Grow Domain Byte Field Keep(h & row & H & Slot & Ready & Size & Query).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
specialize(Keep row Slot Ready).
exists stop,row;split;[exact Next|split;[split|]].
- rewrite Domain;exact(proj1 Slot).
- rewrite Field;exact(proj2 Slot).
- split.
+ exact(YpT t hp stop row Grow
(Yed s t hp row Ready Domain Byte Keep)).
+ exact(conj Size(YbmD hp stop row key Query Grow)).
Qed.



Theorem Yj8Z {F}(s t:state 64 F)hp selected set_key value ret
base record_bytes off bytes key:
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Ybb s hp selected ->mapped s ->
Ya s(strlit "t")(Yv selected) ->Ya s(strlit "key")set_key ->
Ya s(strlit "value")value ->
88<=w2n base ->24<=record_bytes ->w2n base+record_bytes<=w2n hp ->off+8<=record_bytes ->
Yat(fun b len=>b=base /\len=record_bytes)selected ->
(forall peer,Yaj s base off(Yv peer) ->YaM s hp peer ->
Yat(YV peer)selected) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YeR s base off bytes key ->YeR t base off bytes key.
Proof.
intros Ptr Align Limit Ready Map T K V Low Size Bound Off RecordApart Peers Run Query.
destruct(Yoy s t hp ret Map Ptr Align Limit Run)as(_ & stop & Next & _ & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(YjU s t hp selected set_key value ret Ready Ptr Limit Map T K V Run)as Frame.
refine(Ylvk s t hp stop base off bytes key Ptr Next(proj1 Span)Domain Byte _ _ Query).
- unfold Yj;apply(Frame base record_bytes _ Low Size Bound
((proj1(YeZ _ _))RecordApart base record_bytes(conj eq_refl eq_refl))).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros peer Slot Row b len a Segment Cell.
destruct(proj1 Row)as(Floor & Width & Stride & Contents).
destruct(Ycu s hp _ _ _ _ Contents Floor Stride b len Segment)
as(PeerLow & PeerSize & PeerTop).
exact(Frame b len a PeerLow PeerSize PeerTop
((proj1(YeZ _ _))(Peers peer Slot Row)b len Segment)Cell).
Qed.
End Qdt8.

Module QaA8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdV QaA Qbb QY QT QU QZ QaI QQ Qat QfY Qac QaG QN Qaq Qar QaO Qad Qbm QaT Qcd Qae.

Open Scope N_scope.

Import QlY QNr Qgr Qaf3 QPs.



Import QbW Qnu Qdt8.
Theorem YlBm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr row tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YeR s bs 72 20 addr ->
List.In row tx_rows ->Yj s tx(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeR t bs 72 20 addr.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & r & post & Ef & ((_ & Cell) & _));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready & Away).
assert(O:YR bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(Low & Len & Top).
apply(Yj8Z s t hp r key value ret bs 80 72 20 addr H Al Lim Ready M T K V Low Len Top ltac:(lia));[| |exact Run|exact Idx].
- intros b len b' len' [-> ->]Seg;exact(Away bs 80 b' len' O Seg).
- intros q Slot Row.
assert(Mem:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya6 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yj s bs 72=Word(Yv actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv(old++pre))(map Yv(post++warm))(Yv r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
Theorem Yfe8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YeR s bs 72 20 key ->
List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->
evaluate(YdR(record_offset row)name,s)=(None,t) ->YeR t bs 72 20 key.
Proof.
intros G C Member M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t(record_offset row)name tx(Yv item)key(proj1 M)TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yv item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
apply(Ynf fin t _ _ _ _ Exit).
exact(YlBm en fin bs pl rows n bo arr tx log builder msg fence first key row _ key(n2w 1)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Ynf s en _ _ _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End QaA8.

Module QaWY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas QdV QaB Qcp QT QU QQ Qn5 QKg Qab QfY QJ Qac QaG QN QaO Qae QaT QaA Qbf Qa0.
Import Qnu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(Ymp(Yh guestFn_get_account_optional)).
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QaR QbA.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import QG Qai QaDS QKO QV8 QKX Qbf QaR QVu Qcp QazG QeE Qcd Qa4 Qan Qcs Qao Qf9 QbG QZ Qar.
Local Opaque guestAst.
Import QaYH Qat9 QaYR QaYS QNr Qg6 QaW Qaa Qaj Qau.
Import panProps.
Import QRr QTw Qach Ql2 Qaia.
Import QaA8.
Definition YcZM {F}(s:state 64 F)bs key:=
((YcB s bs /\w2n Yy<=w2n key /\w2n key+20<=dimword 64) \/YV0 s bs key) \/YeR s bs 72 20 key.
Theorem Ygur input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first child key sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->
YG child ->Yasf bs pl rows n bo arr tx log builder msg fence first child s ->
YdIM tx s key ->Ya s(strlit "addr")key ->YcZM s bs key ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
YeF7 t child /\YBQ t child.
Proof.
intros D start Site U P Lower Fr Tables Phase Key Query Sp Cap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(Q:=fun u:state 64 HostMemory.HostMemory=>YcZM u bs key /\FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp)).
apply(YjSW bs pl rows n bo arr tx log builder msg fence first child t).
apply(Ygus bs pl rows n bo arr tx log builder msg fence first child Q s t key ret).
- intros u v Frame[Qu Su];split.
+ destruct Qu as[[(I & Low & End)|Heap]|Repeat];[left;left;exact(conj(YmT u v bs Frame I)(conj Low End))|left;right;exact(YCK u v bs key Frame Heap)|right;exact(Ynf u v bs 72 20 key Frame Repeat)].
+ change(FLOOKUP(globals(Yl v))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Frame;exact Su.
- intros u v Mu(R & _)Ku Mark[Qu Su];split.
+ destruct Qu as[[(I & Low & End)|Heap]|Repeat].
* left;left;split;[|exact(conj Low End)]. exact(Y4G u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R I(or_introl eq_refl)Mu Ku Mark).
* left;right;exact(Yapz u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R Heap(or_introl eq_refl)Mu Ku Mark).
* right;exact(Yfe8 u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R Repeat(or_introl eq_refl)Mu Ku Mark).
+ rewrite(YaeJ u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R(or_introl eq_refl)Mu Ku Mark);[exact Su|unfold Ywm;cbn[List.map List.In];tauto].
- exact(conj Query Sp).
- exact Fr.
- exact Ms.
- exact Tables.
- exact Phase.
- exact Key.
- intros block last v At[Qb Sb]K R Body.
apply(Yfvw bs pl rows n bo arr tx log builder msg fence first child block last key v
Fr(path_mapped _ _ _ _ Ms At)R K Qb);[|exact Body].
intros en fin Visit K' Keep R' Read;pose proof(Yn _ _ _ _ _ _ At Visit)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
destruct(Ygbm input ctxt initial k en after_block_read en D Root(reached_root _ _))as(owner & nib & B & Nib & Below & Sponge).
pose proof R' as(Tables' & Links' & Warm').
pose proof Tables' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bg & _);rewrite Bg in B;injection B as <-.
assert(Order:forall off,off=168 \/ off=176 ->w2n bs<=w2n(Y8(memory en)child off)).
{ intros off O;pose proof(Ye30 en bs pl rows n bo arr tx log builder msg fence first child Tables' Links' off O);lia. }
pose proof(YaN _ _ _ _ Hit)as Time;rewrite Run,Read in Time;cbn[snd]in Time.
exact(YhqV input ctxt initial k en fin v lower bs pl rows n bo arr tx log builder msg fence first child nib sp D
Root U P ltac:(lia)R' Sponge Nib Below Fr(eq_trans Keep Sb)Cap Order Read).
- exact Run.
Qed.
End QaWY.

Module Qdt9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas QdV QaB Qcp QT QU QQ Qn5 QKg Qab QfY QJ Qac QaG QN QaO Qae QaT QaA Qbf Qa0.
Import QcZY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(Ymp(Yh guestFn_get_account_optional)).
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QaR QbA.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import QG Qai QaDS QKO QV8 QKX Qbf QaR QVu Qcp QazG QeE Qcd Qa4 Qan Qcs Qao Qf9 QbG QZ Qar.
Local Opaque guestAst.
Import QaYR QaYS QNr Qg6 QaW Qaa Qaj Qau.
Import panProps.
Import QaWY.
Import finite_map.
Import Q4O QaFD Qjq QOE QC3 QsD QY Qak Qcz QaE.
Import alignment.
Import Qnu QbW Qar Qaq Qbm Qac QKh QaO QU Qa9 QaI Qcd Qbb Qad Qg6.
Lemma YgT0 {F}(s:state 64 F)hp owns members specs items base spec key b len:
YcS s hp owns members ->
(forall r,List.In r items ->List.In r members) ->
List.Forall2(YaP s base)specs items ->List.In spec specs ->
owns b len ->w2n b<=w2n key ->w2n key+24<=w2n b+len ->w2n b+len<=w2n hp ->aligned 3 key ->
(exists h item,Yo s h /\Yaj s base(record_offset spec)(Yv item) /\YaM s h item /\Yas item=20) ->
Yo s hp ->YeR s base(record_offset spec)20 key.
Proof.
intros Group Members Bind Member Own Lo Hi End Al(h & r & H & Slot & R & Bytes)Ptr.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Ybg s base specs items spec Bind Member)as(pre & actual & post & Ord & (Field & _)).
assert(I:List.In actual members)by(apply Members;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Apart).
assert(Eq:r=actual)by(apply(Ya6 s hp hp r actual(proj1 R)Ready);pose proof(proj2 Slot)as A;pose proof(proj2 Field)as B;rewrite A in B;now injection B).
subst actual;apply(YhBg s base(record_offset spec)20 key hp r Ptr Slot R Bytes Al ltac:(lia)ltac:(lia)).
intros q sz c n[-> ->]Seg;specialize(Apart b len c n Own Seg);unfold YS in *;lia.
Qed.
End Qdt9.

Module QaV9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qdt9 Qnu QaR QeR QaT QaO Qbb QaDS QaWY Qa9.
Open Scope N_scope.

 
Theorem YST {F}(s:state 64 F)bs tx msg fence first ca:
(exists owns,YZ s bs tx msg fence first owns /\owns ca 24) ->
aligned 3 ca ->YbS s bs tx ->
YeR s tx 8 20 ca /\YeR s bs 72 20 ca.
Proof.
intros(owns & (hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _ & Group & _ & Bounds) & Own)Al(Acc & Block).
destruct(Bounds ca 24 Own)as(_ & _ & End).
split.
- refine(YgT0 s hp _ _ tx_rows fresh tx(Build_record_table 8 20 24 32)ca ca 24 Group _ T
(or_introl eq_refl)Own(N.le_refl _) (N.le_refl _)End Al Acc Ptr).
intros r I;apply in_or_app;left;apply in_or_app;auto.
- refine(YgT0 s hp _ _ _ old bs YaC ca ca 24 Group _ B _
Own(N.le_refl _) (N.le_refl _)End Al Block Ptr).
+ intros r I;apply in_or_app;left;apply in_or_app;auto.
+ apply in_or_app;right;now left.
Qed.
End QaV9.

Module QhC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qkh QaV9 Qb9 QY Qqa Qnl QXX QeR QbW QS6 Qnu QaG QaR Qar QaO Qad Qbm QaT.
Open Scope N_scope.



 
Definition Yb4 {F}(x:state 64 F)bs tx msg fence first ca:Prop:=
aligned 3 ca /\w2n msg+176<=w2n ca /\
exists owns,YZ x bs tx msg fence first owns /\owns ca 24.

Section Keys.
Context {F:Type}(x y:state 64 F)(bs tx msg fence first ca:word 64).
Local Abbreviation Key:=(fun z=>Yb4 z bs tx msg fence first ca).

Lemma YaUi pl rows n bo arr log builder:
Yak x bs pl rows n bo arr tx log builder msg fence first ->
Yo x ca ->aligned 3 ca ->
(exists owns,YZ y bs tx msg fence first owns /\owns ca 24) ->
Key y.
Proof.
intros(hp & _ & _ & _ & Hp & _ & _ & _ & _ & _ & Mf & Fh & _)Ptr Al R.
pose proof(Yc7 x ca hp Ptr Hp)as Eq;subst hp;split;[exact Al|split;[lia|exact R]].
Qed.

Lemma YQl:YeG x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass(Al & Low & owns & R & Own);destruct(Pass owns R)as(more & T & Grow).
split;[exact Al|split;[exact Low|exists more;exact(conj T(Grow ca 24 Own))]].
Qed.

Lemma Yb2:Yb1 x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass(Al & Low & owns & R & Own);split;[exact Al|split;[exact Low|exists owns;auto]].
Qed.

Lemma Ydpg:Key x ->~YcL bs ca.
Proof.
intros(_ & Low & owns & (hp & _ & _ & _ & _ & _ & Limit & Bt & Tf & Fm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & Own).
destruct(Bounds ca 24 Own)as(_ & _ & End);intros[A|[A _]];lia.
Qed.

Lemma YkJ:Key x ->YbS x bs tx ->
YeR x tx 8 20 ca /\YeR x bs 72 20 ca.
Proof. intros(Al & _ & R)Ix;exact(YST x bs tx msg fence first ca R Al Ix). Qed.

 
Lemma Yajc spec hp row:
Key x ->List.In spec tx_rows ->record_key_size spec=20 ->
Yj x tx(record_offset spec)=panSem.Word(Yv row) ->
Yo x hp ->Ybb x hp row ->YHW hp row ca.
Proof.
intros(Al & _ & owns & (top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _ & Group & _ & Bounds) & Own)
Member Size Slot H Ready.
pose proof(Yc7 x hp top H Ptr)as Eq;subst top.
destruct(Ybg x tx tx_rows fresh spec T Member)as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R & Apart).
assert(Eq:row=actual)by(apply(Ya6 x hp hp row actual Ready R);
pose proof(proj2 Field)as B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_ & _ & End).
refine(YazE hp row ca 3 Al ltac:(lia)End _).
intros b len c n[-> ->]Seg;exact(Apart ca 24 c n Own Seg).
Qed.
End Keys.
End QhC.

Module QbzE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaA QaB Qctf QctF QcGE QcG3 QaSB QbS2 QbGH Qa9F QbaY QaOG QaC7 QeH Qas QY Qah QU QJB QLb Qp7 Qap Qba QaD QQ Qcf QbN QbW QaG QN Qar QCw QBY QaO Qad Qbm QaT Qcd Qae.
Import QhC QaAO.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Import panProps.
Import Parameters.
Lemma YbpU {F}(s:state 64 F)bs tx msg fence first hp outer target:
Yb4 s bs tx msg fence first target ->Yj s tx 32=Word(Yv outer) ->
Yo s hp ->YaM s hp outer ->YKX s hp outer target.
Proof.
intros Key Slot H Row;right.
exact(Yajc s bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer
Key ltac:(cbn[tx_rows List.In];tauto)eq_refl Slot H(proj1 Row)).
Qed.

Theorem YekJ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec:
let builder:=BuilderKeyBuffer buf in
mapped s ->Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
YEU s tx prior log kb address lo items hp outer registry count ->
w2n log+YH<=w2n tx ->Yb4 s bs tx msg fence first target ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
YDZ s ->YG ev ->Ya0 s ev rec ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->Ya0 t ev rec /\forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M(prev & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & PF & Cover & Choice)After Low Addr K Table Four Fr Stack Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(Room:w2n log+YH<=w2n hp)by lia.
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(Yaa0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
set(rest:=YQX outer active).
assert(Group:YcS s hp owns(outer::(items++rest))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(Yrl _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yv outer<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))]. }
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Yo3,s)=(None,u))in Sel.
destruct(YbLf s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro
(YbpU s bs tx msg fence first hp outer target Low(proj2 Slot)H Ro)
Table Addr Group Diff Bounds Log Sel)
as(h & row & src & PtrU & A & Grow & Id & Width & New & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,Y3l k ->keeps_key k Ydm Yo3=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_ & Closed)Checked;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
split.
2:{ intros watch High.
rewrite <-(Yfa7 s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(YcE0 u t h log src kb ret(YP _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)
_
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read. }
refine(YcEY u t h log src kb ret ev rec(YP _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)Fr
(Yfa6 s u tx hp log kb outer registry target ev rec M Live Room Fr Stack Table Addr Sel)_
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr & Earlier & Far & _).
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[YCp evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcU _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yv r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(Yv r))s)in *.
assert(T:Ya u(strlit "inner")(Yv r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
split.
2:{ intros watch High.
refine(YcE0 u t hp log r kb ret M H Fit(YhL s u hp r eq_refl Tr)Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read. }
refine(YcEY u t hp log r kb ret ev rec M H Fit(YhL s u hp r eq_refl Tr)Far Room Fr(YpM s u ev rec eq_refl Stack)_ J Cap T Ku Tail).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End QbzE.

Module QctG.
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
Import QaA QGw Qbnm QbJ0 QbGH Qa9F QbaY QaOG QcA QY QU QJB QLb QEb Qp7 QZ QaD QaWM QQ QbW QazE QaG QN Qaq Qar QCw Qatu QaO Qad Qbm Qng QaT QeE Qae.
Import QhC QbzE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ye5S {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:
mapped s ->Ybs s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
YEU s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Yb4 s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
Yf4 t /\Yfe s t tx msg.
Proof.
intros M(prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice)BLog Low After Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _ & _ & _ & Tx & _ & G & ND & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Finish:forall stop,Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) ->
(forall q b len a,List.In q active ->Yv q<>Yv outer ->
YV q b len ->YA b len a ->memory t a=memory s a) ->
Yf4 t /\Yfe s t tx msg).
{ intros stop Pt Align Grow Keep Peer.
split;[exists stop;refine(conj Pt(conj _(conj(proj2 Grow)Align)));lia|].
split.
- unfold Yj;apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Pass:forall spec,call_mark spec ->YfH s tx spec ->YfH t tx spec).
{ intros spec Kind(h & r & Ph & ReadSlot & Tr).
unfold Yo in Ph;rewrite H in Ph;injection Ph as <-.
exists stop,r;split;[exact Pt|split].
+ assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;rewrite(Keep tx 72);[exact ReadSlot|left;right;split;reflexivity|right;lia|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ apply(YVi t hp stop r);[|lia].
refine(Yed s t hp r Tr D B _).
intros b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q active)by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite ReadSlot in Read;injection Read as Same.
pose proof(Ya6 s hp hp r q(proj1 Tr) (proj1(proj1 G q I))Same)as IdR;subst r.
refine(Peer q b len a I _ Seg Cell).
unfold active in ND;rewrite map_app in ND;pose proof(proj1(YNg _ _ ND))as Dist;rewrite map_app in Dist.
exact(Yaqj s tx _ _ Tx(proj2(YNg _ _ Dist))spec(Build_record_table 32 20 24 8)_ _
Member ltac:(cbn[tx_rows List.In];tauto)ltac:(destruct Kind as[->| ->];cbn;discriminate) (proj1 Binding)Slot). }
intros(A & C);exact(conj(Pass _(or_introl eq_refl)A)(Pass _(or_intror eq_refl)C)). }
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(Yaa0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
set(rest:=YQX outer active).
assert(Group:YcS s hp owns(outer::(items++rest))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(Yrl _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yv outer<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))]. }
assert(Width:Yas outer=20).
{ destruct(Ybg _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yv outer=Yv q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj s tx 32=Word(Yv q))in Sq;congruence).
rewrite(Ya6 s hp hp outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
destruct Query as[Created|[Early|[High End]]].
+ destruct(YbuG s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro(YbpU s bs tx msg fence first hp outer target Created(proj2 Slot)H Ro)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply Yrl;auto.
+ destruct(YbuG s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro(YahZ s tx hp log kb outer registry target Live Early)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply Yrl;auto.
+ destruct(YdVF s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro High ltac:(lia)Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply Yrl;auto.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover(Yv r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya6 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YQX r items).
assert(Group:YcS s hp owns(r::(rest++active))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(Yrl _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yv r<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YaqY s hp kb r Al Tr Earlier)as Q.
destruct(YaOA s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & Aln & Grow & Id & _ & _ & Gt & Keep & Peer).
apply(Finish stop Pt Aln Grow Keep);intros q b len a I0 _;apply Peer;apply List.in_or_app;auto.
Qed.
End QctG.

Module QbOK.
Import Qcs Qdj.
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
Import QaLU QGw QbS3 QaAn Qtj Qpa QctG QbTa QaOG QCE QaC7 Qas QcA QT QU Qan Qp7 Qcu QaD QMX QQ QbZ Qsk Qn5 Q0P Qab Qai QJ QeR Qac QrC Qaa Qaf3 QaG QaR QKO QN Qar QG QCw QaO Qeu QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem Ylh7 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
account_key_phase true s tx target ->YeJ s bs target ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(YDZ s ->YDZ en) /\Yfe s en tx msg /\mapped en /\G en /\R en /\Ya en(strlit "addr")target /\
Ya en(strlit "key")kb /\Ya en(strlit "outer")address /\
YEU en tx prior log kb address lo items hp outer registry count /\
evaluate(Yqn,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(Y9k s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcK x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YbnT input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:Yfe s after tx msg).
{ refine(Ygn s account after tx msg(Ygl s account tx msg Entry)_).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Visit.
refine(proj2(YdQt bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first body s M _
account after target v At(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))
(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg Read)).
intros x y rv AtW Rm Wit.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Where)as(bs' & nib & Found & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in Found;injection Found as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Wit)as Tl.
destruct(YwJ input ctxt s0 k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)ltac:(lia)Nib Before Wit)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(Ybjx bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x y hp Rm
(YTK input ctxt s0 k x y lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first nib rv
D Where U P ltac:(lia)Rm ltac:(lia)Nib Before Wit)H Dom Be Keep). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YahU head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(Ygn s after x tx msg Save(Ygl after x tx msg E))|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem YaCh {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YbT s tx ->YbS s bs tx ->w2n addr+27<=w2n bs+80 ->
account_key_phase true s tx addr /\YeJ s bs addr.
Proof.
intros R Floor Ix Early.
pose proof Ix as((hp & r & H & Slot & Row & Size) & (top & q & P & Cell & Tr & Width)).
pose proof R as(_ & _ & _ & _ & _ & _ & _ & Order & _).
split;[right|exact(YbgU s bs pl rows n bo arr tx log builder msg fence first addr R(proj2 Ix) (or_introl Early))].
- exists hp,r;refine(conj H(conj Slot(conj Row(conj Size _)))).
pose proof(Floor(Build_record_table 8 20 24 32)(Yv r)(or_introl eq_refl)(proj2 Slot))as Sep.
unfold Ya4S,Y5y,YaJ5;left;rewrite Size;lia.
Qed.

Theorem Yk8K input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->YbS y bs tx ->(w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)) ->
Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->
w2n tx+72<=w2n address ->
evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yf4 z /\Yfe y z tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Older Body Bound.
assert(Keys:account_key_phase true y tx target /\YeJ y bs target).
{ destruct Position as[Early|High].
- exact(YaCh y bs pl rows n bo arr tx log builder msg fence first target
(Ypw y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)High)|exact(conj(proj2 Iy)High)]. }
destruct Keys as(Phase & Block).
destruct(Ylh7 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Save & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(Ye5S en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia)After A K T ltac:(right;destruct Position;[left;lia|now right])Update)as(Hf & Post).
split;[apply(Yatx fin z);[now rewrite(f_equal(@globals 64 _)Frame:globals z=globals fin)|exact Hf]|].
exact(Ygn y en z tx msg Save(Ygn en fin z tx msg Post(Ygl fin z tx msg Frame))).
Qed.
End QbOK.

Module QcG4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbP QT QU QTI QdK QQ Qat QNg QN QaX Qav Qi3.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Import Qbh4 QaYP QaFS QJ.
Import ListNotations.

Definition Yhse:=Yda4++List.map strlit["st_be32";"st_be64";"htab_has";"jset";"htab_new";"get_pre_state_account_optional";"get_account_optional"]++YTW.
Definition write_calls:=Eval vm_compute in fold_left Yp4 Yhse storage_seed.
Lemma Yfkx:forallb write_calls YTW=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfkB {F}(x z:state 64 F)sp f args body ls rt v:
mapped x ->List.In f YTW ->Yll sp(globals x) ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Yll sp(globals z).
Proof.
intros M I0 Ptr(vs & _ & Lk & _)Run.
rewrite(proj1 M)in Lk.
pose proof(YoB Yp4(@YtB(Yll sp)F) (@YCI(Yll sp)(YSw sp)F)Yhse storage_seed(Ydbk sp))as Env.
exact(Env f(proj1(forallb_forall _ _)Yfkx f I0)vs body ls rt Lk(dec_clock x)z v M Ptr Run).
Qed.
End QcG4.

Module Qdua.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe QaYP QaFS QbS5 QaH3 Qcag Qiw QT Qap QaF QbV QaV Qbr Qqw QQ QbZ Qab Qd7 Qcf Qao QJ Qac Qag Qis QN Qa3.
Import QaPe QcG4 QNg.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma YlhV {F}(h x z:state 64 F)ev q r watch:
code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YG ev ->
YRd q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaU r ->YJz ev watch ->memory z watch=memory x watch.
Proof.
intros C Ev(Lo & Hi & _)Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylk(fun _=>false)q=true).
{ destruct q;cbn[Ysa]in Check;try discriminate Check;
cbn[Qag.Ylk Qac.Ylk];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf6 _ NoCalls q Read x z r(YcV _ _ _ _ C At)Run)as Eq.
now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with YuS _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run))).
apply Away;destruct In as[<-|[]];cbn;auto 8.
Qed.

Theorem Ylia {F}(h t:state 64 F)ev rec r lower watch sp:
Yll sp(globals h) ->
mapped h ->YG ev ->YJz ev watch ->
(forall site f args x body ls rt v z,List.In f YTW ->
lreach opcode h site x ->YJ site f args ->Ya0 x ev rec ->Yll sp(globals x) ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya0 z ev rec /\memory z watch=memory x watch) ->
Ya0 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ya0 t ev rec /\memory t watch=memory h watch.
Proof.
intros Ptr M Fr Away Write Init Run Good Time.
set(P:=fun x:state 64 F=>Yll sp(globals x) /\Ya0 x ev rec /\memory x watch=memory h watch).
enough(P t)by exact(proj2 H).
refine(YEG opcode h P YRd Yaet M _ _ _ YbQC r t(conj Ptr(conj Init eq_refl))Run _).
- intros x y Mx Eq D B(Sx & St & Old);split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|split];[exact(YhF x y ev rec Eq St)|now rewrite(f_equal fst Eq:memory y=memory x)].
- intros q Check x o z L(Sx & Px & Old)Body Flow.
split;[rewrite(proj1(Ycbw h x z ev q o(proj1 M)(proj1 Px)Fr Check L Body Flow));exact Sx|].
split;[exact(YdYC h x z ev rec q o(proj1 M)(proj1 Px)Fr Check L Body Flow Px)|rewrite <-Old].
exact(YlhV h x z ev q o watch(proj1 M)(proj1 Px)Fr Check L Body Flow Away).
- intros site f args Check Here x body ls rt o z L(Sx & Px & Old)En Body Flow.
unfold P;rewrite <-Old.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold Yaet in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(YbP 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[rewrite(f_equal snd Eq:globals z=globals x);exact Sx|].
split;[exact(YhF x z ev rec Eq Px)|now rewrite(f_equal fst Eq:memory z=memory x)].
+ split;[rewrite(proj1(Y6K x z ev f args body ls rt o Mx Fr(proj1 Px)Gas En Body Flow));exact Sx|].
split;[|exact(Ycbv x z ev f args body ls rt o Mx Fr(proj1 Px)Gas En Body Flow watch Away)].
exact(Ydam x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+ apply Ymf in W.
pose proof((proj1(List.forallb_forall _ _))YbQD f W)as Quiet.
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[exact(YfkB x z sp f args body ls rt v Mx W Sx En Body)|].
exact(Write site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qdua.

Module QbTb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbS5 QaH3 QaKG Qdua Qaqw QY QT Qt5 QZ Qap Qij QaV QQ Qbc Qcf Qao QJ QN Qa3 Qaz Qby.
Import QNg.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).


Theorem Ycby {F}(h t:state 64 F)ev rec r lower kb bs watch sp:
Yll sp(globals h) ->
YJz ev watch ->scratchStart<=w2n watch ->
mapped h ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,List.In f Yah2 ->
lreach opcode h site x ->YJ site f args ->Ya0 x ev rec ->Yll sp(globals x) ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya0 z ev rec /\memory z watch=memory x watch) ->
Ya0 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ya0 t ev rec /\memory t watch=memory h watch.
Proof.
intros Ptr Away High M Fr Key Fit Room Sk Write Init Run Good Time.
refine(Ylia h t ev rec r lower watch sp Ptr M Fr Away _ Init Run Good Time).
intros site f args x body ls rt v z W L Here Px Sx En Body Bound.
assert(NoWrap:w2n(YE bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x /\ (YdA x z(w2n kb)32 \/YdA x z(w2n(YE bs))52) \/ Ya0 z ev rec /\memory z watch=memory x watch).
{ destruct W as[<-|[<-|I]].
- destruct(Ywn guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G & Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(YcV _ _ _ _(proj1 M)L)as C.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C(Sk site x L)NoWrap Body)as(G & _ & _ & _ & Frame & _).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Px Sx En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
split.
2:{ destruct Effect as[KB|SK];[apply KB|apply SK];right;lia. }
refine(Ybzm x z ev rec G _ Px);intros j J.
destruct Fr as(Lo & Hi & _);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply Yq;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold Yj;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End QbTb.

Module Qcan.
Import QaQ5.
Import Qcs Qdj.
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
Import QbC8 QjB QGw QaLP Qh0 QaZ7 Qan5 QPb QaAn Qtj Qpa Qbez Q8L QaMY QbTa QaBX QaFS QaCn QaGe QcG2 Qa4k QCE Q8u Quw QbJ2 Qas QY QT Qce Qan Qp7 Qap QaD QBT QdN QQ Qa6 Qsk Qab Qai Qao QJ Qcn QeR Qaa QN Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YcCa input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
(w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target /\ w2n target+20<=dimword 64)) ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
YfO h tx ->
G h ->R h items ->
YbS h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->YJ site0(strlit "set_storage")args0 ->G x0 /\R x0 items /\YbS x0 bs tx /\Yfe h x0 tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u /\R u items /\YbS u bs tx /\Yfe h u tx msg).

pose(RM:=Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(Ycbz h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _(conj Gh(conj Rh(conj Ih(Ygl h h tx msg eq_refl))))Run Time At0 Here0).
- intros x y Eq(Gx & Rx & Ix & Cx).
exact(conj(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj(YdD x y bs tx Eq Ix)(Ygn h x y tx msg Cx(Ygl x y tx msg Eq))))).
- intros x y Mx Op(Gx & Rx & Ix & Cx).
pose proof(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy;split;[exact Gy|].
split;[exact(Yx7 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
+ exact(YaLd x y bs pl rows n bo arr tx log builder msg fence first kb
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia)Order Gl Dm B(or_introl W)).
+ pose proof(RM x Gx)as(hp & _ & _ & _ & H & _ & Lim & _).
refine(Ygn h x y tx msg Cx(Y9V x y bs pl rows n bo arr tx log builder msg fence first hp
(RM x Gx)(RM y Gy)H Dm B _)).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z Split At Here(Gx & Rx & Ix & Cx)En Body Bound.
assert(Keep:(G z /\ R z items) /\(YbS x bs tx ->YbS z bs tx) ->Yfe h z tx msg ->Inv z)
by(intros((A & B) & F)C;exact(conj A(conj B(conj(F Ix)C)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
destruct(YIG h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(Yaeq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
refine(YaLd x z bs pl rows n bo arr tx log builder msg fence first kb
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia)Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
refine(Ygn h x z tx msg Cx _).
pose proof(RM x Gx)as(cursor & _ & _ & _ & H & _ & Lim0 & _).
destruct Eff as[S|[W|W]].
+ apply(Y9V x z bs pl rows n bo arr tx log builder msg fence first cursor(RM x Gx)(RM z Gz)H Dom Byte).
intros ptr A B;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
+ apply(Y9V x z bs pl rows n bo arr tx log builder msg fence first cursor(RM x Gx)(RM z Gz)H Dom Byte).
intros;apply W;right;lia.
+ exact(YarJ x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
+ apply Keep.
* destruct(proj2(YabD head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post & Iwarm & _);exact(conj Post Iwarm).
* exact(proj1(proj2(Ye9H h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M
Links Ev Fr Kb K88 Kpl Order PL All Cache(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))))x site args p ls rt v z At Here En Body).
+ apply Keep.
* exact(Ybub input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YzO pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia)Loc)Gh Rh At Here En Body Bound).
* exact(Ye9L input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto)
(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))At Here En Body Bound).
+ destruct(Ydak input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Body Bound Ix Marks)as((A & B) & Iz & Cz).
exact(conj A(conj B(conj Iz Cz))).
Qed.
End Qcan.

Module QbGI.
Import QaQ5 Qlj.
Import Qcs Qdj.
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

Import extra.
Import QTS Qbid QJf QjB QGw Qh0 QctE Qan5 QciJ QEj QaAn QvN QaSB Qcal Qtj Qpa Qcam QbOK Q8L Qatz QaBW QaH3 QaGe Qa4k QaBG QaOG QaYO QaRR QbTb Qcan QCE Q8u QaDt Quw QaC7 Qiw Qas QY QT Qah QU QR6 QeO Qel FirstDirectRows QQH Qt5 QaDp QaBA Qan Qp7 QaK Qap QaE QuH Qij QaD QacC QaV QdN QQ Qbp Qsk Qn5 Q0P Qab Qai QaH Qcf Qaf Qc1 QJ QaW Qcn QeR Qac Qag QiU Qaa Q6C QN QEZ Qa3 QG Qay Qaz Qby QhH QdZ Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Lemma sstore_route:exists n,YfR(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YgkB {F} main(start a out:state 64 F)ev rec watch:
reached main start Yz a ->
eval a Yan=Some(ValWord(n2w 85)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->Yen ev rec watch ->
(forall h y r,reached main start(Yh guestFn_op_sstore)h ->
Yl h=Yl a ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yaf r ->
Ya0 y ev rec /\memory y watch=memory h watch) ->
evaluate(Yz,a)=(None,out) ->YD out ev /\memory out watch=memory a watch.
Proof.
intros Site Fetch M Fe Gap Hand Body Call.
set(en_d:=YaY a(n2w 85)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yl y=Yl x ->
Ya0 x ev rec /\memory x watch=memory a watch ->
Ya0 y ev rec /\memory y watch=memory a watch).
{ intros x y SF(St & Mem);split;[exact(YhF x y ev rec(f_equal(@Yx _)SF)St)|].
now rewrite(f_equal(@memory 64 _)SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->
Ya0 z ev rec /\memory z watch=memory a watch).
2:{ destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as((V & _) & Equal);exact(conj V Equal).
- destruct(Transfer z _ Run eq_refl)as((Ev & Cur & Empty & _) & Az).
pose proof(YP _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Act & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Ynl entry u ev rec err v[strlit "ev"]ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Act)as(Keys & Keep2).
split;[unfold YD;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ev|].
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Keep2 watch Hand);exact Az. }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval eq_refl).
Qed.

Theorem Ybuc input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YfO s tx ->YbS s bs tx ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
YqB ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
(w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)) ->Yba start ws ->w2n pl+64<=w2n ws ->Yb7 s ws bs ->YjX pl bs msg cache ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
YJz ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->Yen ev rec watch ->
YD t ev /\memory t watch=memory s watch.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level Hand.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(YgkB main sys s t ev rec watch Path Fetch Ms Fr Gap Hand _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Ybq h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(YjS input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(ArgsKeys:forall x,Yl x=Yl s ->Ybq h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
YbS x bs tx ->account_key_phase true x tx target /\YeJ x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(YaCh x bs pl rows n bo arr tx log builder msg fence first target
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)
(proj2(proj1(proj2 Gx)))Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh(YdD s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)
by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(Ycby h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YabD h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(Ya0p x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YalL(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(Yalu h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(YTV h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 Mh)At)T Here En)as(-> & Addr).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(Yb48 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Fr(YpM x c ev rec eq_refl Px)
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Yci h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhW x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+ exact(YcZ9 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Sx High BelowSp
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Yci h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhW x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
-
assert(Ix:YbS x bs tx).
{ destruct(YLI h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YaiO h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Yof u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdD s h bs tx Eq Reads)Visit Called)as(_ & _ & Iu).
apply(YdD end0 x bs tx Close).
exact(proj2(Ybub input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YdEO input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(YnS s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(YcCa input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep
Position PW(YnS s h ws bs Eq Placed)Loc(proj2(Ygl s h tx msg Eq)Marks)Gh Rh
(YdD s h bs tx Eq Reads)Eval End At Here)as(Gx & Rx & Ix & _).
destruct(YTt h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yci h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcK x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target /\YeJ c bs target).
{ pose proof(YdD x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(YaCh c bs pl rows n bo arr tx log builder msg fence first target
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc)
(proj2(proj1(proj2 Gc)))Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase & Block).
destruct(Ydao input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YCn c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(YahU h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
destruct(YcAU en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right])A K T
(WidthLookup(WidthQuery(YaLf x args ls rt(YcV _ _ _ _(proj1 Mh)At)En)))Fr
(YpM mid en ev rec Frame(KeepQuery ev rec Fr(YpM x c ev rec eq_refl Px)))Update)as(St & Words).
split;[exact(YpM fin z ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End QbGI.

Module Qdub.
Import QaQ5.
Import Qcs Qdj.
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
Import Qbid QjB QGw Qh0 QbC9 Qan5 QaAn Qtj Qpa QbOK Q8L Qatz QaMY QbTa QaBW QaFS QaGe QcG2 Qa4k QaBG Qcan QCE Q8u Quw Qiw Qas QcA QY QT Qan Qp7 Qap Qcu QaD QaV QdN QQ Qa6 Qsk Qab Qai QJ Qcn QeR Qac Qaa QN Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem Ylh4 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
(w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target /\ w2n target+20<=dimword 64)) ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
YfO h tx ->
G h ->R h items ->
YbS h bs tx ->w2n tx+72<=w2n address ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Yf4 t /\Yfe h t tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Older Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
assert(Range:forall y,G y ->Yf4 y).
{ intros y Gy;pose proof(RM y Gy)as(hp & _ & _ & _ & H & Al & Lim & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Lim.
exists hp;split;[exact H|split;[change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia|auto]]. }
pose proof(proj2(Ye9H h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M
Links Ev Fr Kb K88 Kpl Order PL All Cache(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))))as(Warm & Prefix).
refine(Yapj h t ev(fun u=>Yf4 u /\Yfe h u tx msg)r lower M Ev Fr _ _
(conj(Range h Gh)(Ygl h h tx msg eq_refl))Run Good Time).
- intros x y Mx(Gl & Dom & Byte & W) (Hx & Cx).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Lim.
split;[apply(Yatx x y);[now rewrite Gl|exact Hx]|].
exact(Ygn h x y tx msg Cx(Yb2H x y tx msg ltac:(lia)ltac:(lia)Hx Dom Byte
ltac:(now rewrite Gl)W)).
- intros site f args x p ls rt v z In At Here(Hx & Cx)En Body Bound.
cbn[YTW List.map List.In]in In.
assert(Split:(f=strlit "u256_to_be32" \/ f=strlit "is_warm_storage_key") \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage")by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto 8).
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ destruct(Prefix x site f args p ls rt v z At Here Allowed En Body)as(Post & Gl).
split;[apply(Yatx x z);[now rewrite Gl|exact Hx]|exact Post].
+ split.
* destruct(proj2(YabD head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post & Iwarm & _);exact(Range z(proj1 Post)).
* exact(Warm x site args p ls rt v z At Here En Body).
+ split.
* apply(Range z);exact(proj1(proj1(Ybub input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YzO pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia)Loc)Gh Rh At Here En Body Bound))).
* exact(Ye9L input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto)
(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))At Here En Body Bound).
+ assert(Ix:YbS x bs tx).
{ destruct(YLI h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YaiO head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache Yof u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(YdD end0 x bs tx Close).
exact(proj2(Ybub input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YzO pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
destruct(Ydak input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Body Bound Ix Marks)as((A & B) & Iz & Cz).
exact(conj(Range z A)Cz).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YTt h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(YcCa input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At Here)as(Gx & R0 & Ix & _).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YCn y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(YdD x y bs tx eq_refl Ix)as Iy.
pose proof(Yk8K input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr KeyArg Older Body Bound)as Post.
exact(conj(proj1 Post)(Ygn h x z tx msg Cx(Ygn x y z tx msg(Ygl x y tx msg eq_refl)(proj2 Post)))).
Qed.
End Qdub.

Module QcG5.
Import Qlj.
Import Qcs Qdj.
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

Import extra.
Import Qi7 QJf QGw Qan5 QEj QvN Qaf6 Qtj Qpa QcGV Qdub QCE Qvg Quw Qas QY QT Qah QR6 Qfq QQH QaDp QaBA Qan QaK Qap QuH QaD Qhk QacC QdN QQ Q0P Qab Qai Qaf Qc1 QJ QaW QeR Qag Qaa Q6C QN Qa3 QG Qaz Qby QdZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Ye9I input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Yxz s ev msg bs ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->w2n log<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->YfO s tx ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
Yfe s t tx msg.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as <-.
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
destruct(Ya94 s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)
as(cm & target & Ptr & Cell & Safe & Lookup).
pose proof(proj2(YfL s bs tx target(proj2(proj2 Ix))Lookup))as Account.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(Yg9w main sys s t ev rec tx msg(proj1(proj1 Live))Path Fetch Ms Fr Gap
(Ycz s ev rec(proj1 Live))ltac:(lia)ltac:(lia)_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(YjS input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybq h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:YfO h tx)by(exact(proj2(Ygl s h tx msg Eq)Marks)).
destruct(Ylh4 input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF
(fun p u A=>Sk p u(Yac _ _ _ _ A))Safe Ptr Cell
(YhW s h bs target Eq Account)Ch Sep Position PW(YnS s h ws bs Eq Placed)Location Hm
HereG
(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows)
(YdD s h bs tx Eq(proj2(proj2 Ix)))Older Eval Good End)as(Range & Records).
exact(conj(Ygn s h y tx msg(Ygl s h tx msg Eq)Records)Range).
Qed.
End QcG5.

Module Qduc.
Import Qcs Qdj.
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

Import extra.
Import QGw QbGI Qan5 QEj Qaf6 Qtj QcG5 Qvg Quw Qas QY QT QR6 Qel Qfq Qan QaK QZ Qap QaE QaD Qhk QdN QQ Qai QJ QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YlhX input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Yxz s ev msg bs ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->w2n log<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->YfO s tx ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
Yfe s t tx msg /\YD t ev /\Yj t ev 112=Yj s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Call.
split;[exact(Ye9I input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Call)|].
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
destruct(Ya94 s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)
as(cm & target & Ptr & Cell & Safe & Lookup).
destruct Loc as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
assert(Watch:forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->YD t ev /\memory t x=memory s x).
2:{ destruct(Watch _(or_introl eq_refl))as(A & W);exact(conj A(conj W(fun x H=>proj2(Watch x(or_intror H))))). }
intros x Where.
pose proof(proj1 Live)as Sx.
pose proof(Ycz s ev rec Sx)as Lo.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(Ybuc input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache x D M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL GapK After O BA LowF Marks
(proj2(proj2 Ix))Fr Gap Live R K Safe Ptr Cell Position Work PW Placed Location Prefix Sep Rows Gs Fetch Call _ ltac:(lia)ltac:(lia)Hd).
intros i I;apply Ne;cbn in I;lia.
Qed.
End Qduc.

Module QbGJ.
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
Import QaRQ QEj QFj QaKE Qbrr Qto QaTb QaS8 QaSw QaS7 QT Qah QR6 QeO Qel Qfq QQH QaDp QaBA QaK Qap Qawa QuH QacC QaV Qsg QhE QdN QQ Qbp Qab Qai QaH Qaf Qc1 QJ QaW Qac Qaa Q6C QN QG Qay Qk5 Que QhH.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.


Theorem Ybf5 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YMI start(Yl s)bs pl rows n bo arr tx log builder msg fence first ->
eval s Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,s)=(None,t) ->
Yls ev rec watch ->w2n rec<=w2n watch ->Yen ev rec watch ->
cellP s ev rec watch(memory s watch) ->memory t watch=memory s watch.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Class High Hand Initial.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & _ & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YJf input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YTs main sys s t _ _ _ sload_route Fn Path Fetch Ms Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 84)))).
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(YbHv start h bs pl rows n bo arr tx log builder msg fence first ev kb a b
Ms Ready(proj1(proj1(proj1 Live)))Fr Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi(proj2(All _ _ Path))Order Head)as Entry.
pose proof(YaMH input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YaEi start _ rec lower M Base
(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YaE1 start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>Yaum input ctxt s0 k x(w2n rec)D
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(Ycz s ev rec(proj1 Live))(YaE2 input ctxt s0 k sys x z sp lower v bs(w2n rec)
D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End
(Ycz s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YaHR input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
set(en:=YaY s(n2w 84)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec watch(memory s watch)).
{ intros z r Eval Good.
refine(Yx6 en z _ _ _(fun x=>cellP x ev rec watch(memory s watch))r sload_route
(YwS _ _ Fn)eq_refl Ms(fun x y=>cellP_data x y ev rec watch(memory s watch))_ Eval Good).
intros u o B0 Flow.
refine(YldR h u bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o watch
Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi
_ Order Frames Live B0 Flow Class High Initial).
intros p u0 At;exact(proj2(All p u0(Yn _ _ _ _ _ _ Body At))). }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t(n2w(84))kk(proj1 Ms)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(YP _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Act & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Act)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 watch Hand);exact Az.
Qed.
End QbGJ.

Module Qbt9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcH Qto Qvg Qas QY QR6 QdL Qac QN Qaq.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.




Lemma layout_head_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YMI start(Yl s)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros Key(ws & item & L & Work & _ & Placed & Loc & Prefix & Gap & _)k H.
change(FLOOKUP(globals s)Yd2=Some(ValWord k))in H.
rewrite Key in H;injection H as <-.
exists ws,item;split;[exact Work|split;[|]].
2: { destruct Prefix as(Live & Clear & Buf & hp & old & fresh & warm & Lay & Sep).
split;[exact(Yqb s(Yl s)ws item Live eq_refl eq_refl eq_refl)|].
split;[exact Clear|split;[exact Buf|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Lay as(P & Al & Lim & _).
exact(Yqk s(Yl s)bs pl rows n bo arr tx log _ msg fence first hp hp old fresh warm Lay
P Al(conj(N.le_refl _)Lim)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
intros b len[(-> & ->)|Seg].
- destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Ptr & Bound & _).
destruct Prefix as((_ & _ & _ & _ & _ & _ & (_ & Slot) & _ & Span & _) & _).
unfold Yj in Slot;rewrite Slot in Ptr;injection Ptr as <-;left;lia.
- pose proof(Gap bs 80 b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YS in *;tauto.
Qed.
End Qbt9.

Module Qb3v.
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
Import QGw QbC9 QcA QT QU QeO QaK Qap Qcu QaV QQ Qbp QaH Qcf QJ Qac Qag Qni QiU QN QEZ Qay.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Lemma linked_dispatch {F} main(start a out:state 64 F)ev rec op tx msg:
List.In op Yz4 ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->
let Q:=fun y=>Yfe a y tx msg /\Yf4 y /\Ya0 y ev rec in
(forall h y r,reached main start(Yh(Ytm op))h ->
Yl h=Yl a ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
Q y) ->
evaluate(Yz,a)=(None,out) ->Yfe a out tx msg.
Proof.
intros Byte Site Fetch M Fe Gap Low Tx Msg Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(I & R & St).
split;[exact(Ygn a x y tx msg I(Ygl x y tx msg SF))|].
split;[apply(Yatx x y);[now rewrite(f_equal globals SF:globals y=globals x)|exact R]|].
exact(YhF x y ev rec(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret(YEX op Byte)(YEW op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn(YEX op Byte)(YEW op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj1(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz & Range & Ez & Cz & Bz & Sz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YsT entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
refine(Ygn a z out tx msg Qz _).
refine(Ygn z u out tx msg _(Ygl u out tx msg End)).
refine(Yb2H z u tx msg Tx Msg Range D B _ _).
+ apply Keys;cbn;tauto.
+ intros loc Hi;apply Words;lia.
Qed.
End Qb3v.

Module Qdud.
Import Qcr QNy.
Import QbDb QxC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QJf QjB QGw QPb QaAD QaUx QaA7 QctD Qaqw QcG1 Qas QT Qa2 QsA Qt5 Qy3 QZ Qap Qij QeP QdN QQ Qa6 QlT Qbc Qsk Q0P Qab QhY Qao QJ Qac QN Qar Qa3 Qaz Qby Qeu Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Section Prelude.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64) (a b:table_instance).
Variables ws:word 64.
Variable cache:table_instance.
Hypothesis M:mapped h.
Hypothesis Links:YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b.
Hypothesis Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YG ev.
Hypothesis Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb).
Hypothesis K88:88<=w2n kb.
Hypothesis Kpl:w2n kb+128<=w2n pl.
Hypothesis Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)).
Hypothesis Order:Yah bs tx.
Hypothesis PL:w2n pl+64<=w2n bs.

Local Abbreviation Cx:=(fun x:state 64 F=>YbB x ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Lemma Yg70(x y:state 64 F)site f args body ls rt v:
lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->YGd f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
Cx x ->Ybx x msg ->YbT x tx ->
FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\
Yfe x y tx msg /\Ybx y msg /\YbT y tx /\
(forall addr,YeJ x bs addr ->YeJ y bs addr) /\Cx y.
Proof.
intros At Here Allow En Run Ex Sx Cache Warm Fields.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold YGd in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
pose proof(YXX h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YahP h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
split;[exact(eq_trans(YbD(strlit "ev")_(Ybw _ 8)_ warm_ev c y _ C Run)Ex)|].
destruct(YhcV c y bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb
Mx Fr Ex Sx(Yh5 x c fl ev a' b' eq_refl Car)L Order
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Warm Fields Run)
as(Keep & Wy & Fy & Key & Cy).
exact(conj(Ygn x c y tx msg(Ygl x c tx msg eq_refl)Keep)
(conj Wy(conj Fy(conj(fun addr K=>Key addr(YhW x c bs addr eq_refl K))Cy)))). }
assert(Foot:globals y=globals x /\
((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/
YdA x y(w2n kb)32 \/YdA x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YW9 x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A & _ & _ & W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Ywn guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A & W).
split;[exact A|right;now left].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
destruct(YKH c y v(YE bs)C Sx ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Qy3.charge_lookup)as ->.
destruct(YI8 c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W);split;[now rewrite Gl|].
exact(YfaO x y bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cache Warm Fields Gl D B W).
Qed.

Theorem Yld3(x:state 64 F)site fn args:
(forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Cx h ->Ybx h msg ->YbT h tx ->
lreach(Yh guestFn_op_sload)h site x ->YJ site fn args ->(YGd fn=true \/fn=strlit "get_storage") ->
Yfe h x tx msg /\Ybx x msg /\YbT x tx /\Cx x /\
(forall addr,YeJ h bs addr ->YeJ x bs addr).
Proof.
intros All Ch Wh Fh At Here AllowedSite.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\Yfe h u tx msg /\
Ybx u msg /\YbT u tx /\Cx u /\
forall addr,YeJ h bs addr ->YeJ u bs addr).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z Eq(E & R & W & Fld & Cu & K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Ygn h u z tx msg R(Ygl u z tx msg Eq))|].
split;[change(Ybx(Yl z)msg);rewrite Eq;exact W|].
split;[change(YbT(Yl z)tx);rewrite Eq;exact Fld|].
split;[exact(YcD u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(YhW u z bs addr Eq(K addr A)). }
assert(Initial:P h)by exact(conj Ev(conj(Ygl h h tx msg eq_refl)(conj Wh(conj Fh(conj Ch(fun addr A=>A)))))).
assert(Calls:YlA(Yh guestFn_op_sload)h P YGd).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E & Ru & Wu & Fu & Cu & K).
destruct(Yg70 u z q f argv bdy ls rt v Visit Call Allowed En Run E(All q u Visit)Cu Wu Fu)
as(Ez & Rz & Wz & Fz & Kz & Cz).
apply(Move z(Yl z)eq_refl).
exact(conj Ez(conj(Ygn h u z tx msg Ru Rz)(conj Wz(conj Fz(conj Cz(fun addr A=>Kz addr(K addr A))))))). }
assert(End:P(Yl x)).
{ destruct AllowedSite as[AllowedSite| ->].
2:{ exact(proj1(Ya9L h x P site args(proj1 M)(Move h(Yl h)eq_refl Initial)Calls At Here)). }
set(cut:=fun p=>forallb(fun q=>negb(YZD fn q))(subs p)).
assert(Test:contextual_prefix_check(fun _=>false)cut YGd(Yh guestFn_op_sload)=true).
{ unfold cut;apply existsb_exists in AllowedSite as(g & In & E);apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
destruct(YdDG(Yh guestFn_op_sload)h P(proj1 M)
cut YGd Calls Test(Move h(Yl h)eq_refl Initial)site x At)
as[End|(p & y & Hit & Tail)];[exact End|exfalso;exact(YnX _ _ _ _ _ _ Hit Tail Here)]. }
destruct(Move(Yl x)x eq_refl End)as(_ & Rx & Wx & Fx & Cache & Kx).
exact(conj Rx(conj Wx(conj Fx(conj Cache Kx)))).
Qed.
End Prelude.
End Qdud.

Module Qdue.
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
Import panLang.
Import Qd6 Qbe QJf QjB QGw QbC9 QcZX Qan5 QaLQ Qxu QEj QaVh QaUx Qdud QaIr Qbwx QctD Qaqw Quw Qiw QcA QY QT Qau Qan Qap Qcu QfE QaV QeP QdN QQ QbZ Qa6 QlT QEi QeV Qsk Q0P Qab Qai Qd7 Qcf Qao QJ Qcn Qag Qaa QN Qar Qa3 QG QBl Qaz Qby Qeu QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yleo input ctxt s0 k lower sys h t bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->
(forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Qar.Yat(fun base len=>(base=tx /\len=72) \/(base=msg /\len=176))cache ->
Ybx h msg ->YbT h tx ->YfO h tx ->
w2n rec+104<=w2n ev ->YhM h ev rec ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yfe h t tx msg /\Yf4 t /\Ya0 t ev rec.
Proof.
intros D start main Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache Sep Warm Fields Marks Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YaK3 h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank & Meter & Sites).
pose proof(proj1 Links)as(hp & _ & _ & _ & HeadHp & Al & Lim & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Lim.
assert(Range:Yf4 h).
{ exists hp;split;[exact HeadHp|split;[change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia|auto]]. }
set(Q:=fun y=>Yfe h y tx msg /\Yf4 y).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Keep & Hp).
split;[refine(Ygn h x y tx msg Keep _)|apply(Yatx x y);[now rewrite(f_equal snd Eq:globals y=globals x)|exact Hp]].
split;[unfold Yj;now rewrite(f_equal fst Eq:memory y=memory x)|exact(Y3O x y tx Eq Dom Byte)]. }
assert(Post:Q t);[|exact(conj(proj1 Post)(conj(proj2 Post)(proj1(proj1 Bank))))].
refine(YZa(Yh guestFn_op_sload)h Q Move YLG _ M sload_checked r t
(conj(Ygl h h tx msg eq_refl)Range)Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit(Pre & Hx)En Body Flow.
pose proof(Yac _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Early:YGd f=true \/f=strlit "get_storage" ->
Yfe h x tx msg /\Ybx x msg /\YbT x tx /\
YbB x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,YeJ h bs addr ->YeJ x bs addr)).
{ exact(Yld3 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL x site f args
(fun q u L=>All q u(Yac _ _ _ _ L))Cache Warm Fields Visit Here). }
split.
2:{ pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Enter))as Root.
pose proof(Qau.Yad _ _ _ D)as Base.
assert(PostHeap:Ya4R 0 body(set_locals ls(dec_clock x))).
{ destruct(Ydy6 _ _ _ _ _ _ _ Here En(proj1 Mx))as[SafeBody|Writer].
- exact(Yvw QG.entry_call start 0(proj1 Map)Base(YuT start Map Base)
(body,set_locals ls(dec_clock x))Root SafeBody).
- exact(YdPe QG.entry_call start 0(proj1 Map)Base(YuT start Map Base)
_ _ _ _(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit At))Writer). }
refine(PostHeap _ _ Body _(N.le_0_l _)Hx).
destruct o as[[]|];exact Logic.I || contradiction. }
refine(Ygn h x z tx msg Pre _).
unfold YLG in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YCm _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_ & Keys & LowW).
exact(Yb2H x z tx msg ltac:(lia)ltac:(lia)Hx Dom Byte(Keys(strlit "heap_ptr")ltac:(cbn;tauto))LowW).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(YbP 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[unfold Yj;now rewrite(f_equal fst Eq:memory z=memory x)|exact(Y3O x z tx Eq Dom Byte)].
- apply bool_decide_spec in Ch;subst f.
destruct(Early(or_introl eq_refl))as(_ & Wx & Fx & Cx & _).
destruct(Ywn guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb ltac:(lia)Visit Here En Body Flow)as(Gl & Words).
exact(proj1(YfaO x z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 ltac:(lia)
Order Cx Wx Fx Gl Dom Byte(or_intror(or_introl Words)))).
- apply bool_decide_spec in Ch.
assert(Quiet:Yeu f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ destruct(Early(or_intror eq_refl))as(_ & Wx & Fx & Cx & Keys).
pose proof(proj2(Ya9L h x(fun _=>True)site args(proj1 M)Logic.I
ltac:(unfold QeP.YlA;intros;exact Logic.I)Visit Here))as Shape;subst site.
pose proof(Ya9N h x ev cm target kb M Fr Ev Kb ltac:(lia)Safe Ptr Cell Visit)as T.
destruct(YaRR x target args body ls rt(proj1 Mx)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
refine(Ygn x c z tx msg(Ygl x c tx msg eq_refl)_).
exact(Ygi5 input ctxt s0 k sys c z bs pl rows n bo arr tx log builder msg fence first target ws cache kb lower v
D Sys(Yn _ _ _ _ _ _ Hit Enter)U P Sponge PL Nib Work
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep Addr
(YhW x c bs target eq_refl(Keys target Key)) (All _ _ At)Order Fx
(Y3O x c tx eq_refl eq_refl eq_refl(proj2 Pre Marks))Body ltac:(lia)).
+ assert(Allowed:YGd f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Early(or_introl Allowed))as(_ & Wx & Fx & Cx & _).
exact(proj1(proj2(Yg70 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL x z site f args body ls rt v
Visit Here Allowed En Body(proj1 Current) (All _ _ At)Cx Wx Fx))).
Qed.
End Qdue.

Module Qcao.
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

Import extra.
Import Qi7 QaRQ QJf QGw Qb3v Qan5 QEj Qaf6 QaKE Qto Qbt9 Qdue Qvg Quw QaTb QaS8 QaSw QaS7 Qas QY QT Qah QR6 Qfq QQH QaDp QaBA Qan QaK Qap QuH Qhk QacC QdN QQ QlT Q0P Qab Qai Qaf Qc1 QJ QaW Qac Qag Qaa Q6C QN QG Qaz Qby Qeu QdZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Yg72 input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Yxz s ev msg bs ->YbT s tx ->Ybx s msg ->YfO s tx ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
Yfe s t tx msg.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as <-.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
destruct Layout as(ws & cache & items & Work & _ & _ & _ & Prefix & Sep & _).
destruct(Ya94 s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)
as(cm & target & Ptr & Cell & Safe & Lookup).
pose proof(proj2(YfL s bs tx target(proj2(proj2 Ix))Lookup))as Account.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(linked_dispatch main sys s t ev rec 84 tx msg ltac:(cbn;auto 9)Path Fetch Ms Fr Gap
(Ycz s ev rec(proj1 Live))ltac:(lia)ltac:(lia)_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(YbHv start h bs pl rows n bo arr tx log builder msg fence first ev kb a b
Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 ltac:(lia) (Sk _ _(reached_root _ _))Order
ltac:(rewrite Eq;exact Head))as Entry.
pose proof(YaMH input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YaEi start _ rec lower M Base
(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YaE1 start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>Yaum input ctxt s0 k x(w2n rec)D
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(Ycz s ev rec(proj1 Live))(YaE2 input ctxt s0 k sys x z sp lower v bs(w2n rec)
D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End
(Ycz s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YaHR input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Hw:Ybx h msg)by(change(Ybx(Yl h)msg);rewrite Eq;exact Warm).
assert(Hf:YbT h tx)by(change(YbT(Yl h)tx);rewrite Eq;exact Fields).
assert(Hm:YfO h tx)by(exact(proj2(Ygl s h tx msg Eq)Marks)).
destruct(Yleo input ctxt s0 k lower sys h y bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target rec r
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL Sk Safe Ptr Cell
(YhW s h bs target Eq Account)Ch
ltac:(intros base len c count[A|A]Seg;apply(Sep base len c count);tauto)Hw Hf Hm Gap Stack Frames Eval Good End)
as(Records & Range & Startup).
exact(conj(Ygn s h y tx msg(Ygl s h tx msg Eq)Records)(conj Range Startup)).
Qed.
End Qcao.

Module Qduf.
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

Import extra.
Import QGw QEj Qaf6 Qto QbGJ Qbt9 Qcao Qvg Quw Qas QY QT QR6 Qel Qfq Qan QaK QZ Qap QaE Qhk QhE QdN QQ QlT Qai QJ QN QG Qk5 Qeu QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ylea input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Yxz s ev msg bs ->YbT s tx ->Ybx s msg ->YfO s tx ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
Yfe s t tx msg /\YD t ev /\Yj t ev 112=Yj s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Call.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
split;[exact(Yg72 input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb
D M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Call)|].
pose proof(YaWd input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call)as((StackT & _) & _).
split;[exact(proj1(proj1 StackT))|].
assert(Watch:forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->memory t x=memory s x).
2:{ exact(conj(Watch _(or_introl eq_refl))(fun x H=>Watch x(or_intror H))). }
intros x Where.
pose proof(proj1 Live)as Sx.
pose proof(Ycz s ev rec Sx)as Lo.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yls ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(Ybf5 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Cls RxBound Hd Cell).
Qed.
End Qduf.

Module Qb3w.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QjY QcGX Qbnj QPb Qas QU QbQ QaV QxX QQ Qab Qrq Qd9 QJ Qac Qag QN Qet.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Lemma YdiG {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh f es q r:
arithmetic_reader 5 f=true ->
mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yaf r ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(YaaU s t ev /\Yk5 s t) /\(Yab s ev ->Yab t ev) \/
exists u last w,reached body start q u /\mapped u /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(YaaU s u ev /\Yk5 s u) /\(Yab s ev ->Yab u ev) /\locals u=locals s |+ (key,w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(YhH body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y2J o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(YdPP s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:YaaU s z ev).
{ refine(reader_invocation body start(fun u=>YaaU s u ev)f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(YfT o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YaaV s z t Ft Heap)]|]]].
2:{ destruct(YAp s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz & Gz).
apply(Yej s t ev);rewrite(f_equal(@Yx _)Ft:Yx t=Yx z).
unfold Yx;now rewrite Mz,Gz. }
set(u:=set_var key v(set_locals(locals s)z))in *.
destruct(YAp s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz & Gz).
assert(Buf:Yab s ev ->Yab u ev).
{ apply(Yej s z ev);unfold Yx;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:Yw5 s u key f es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YP6 _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(YfT o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma Yakp {F}(s t u:state 64 F)ev:
YaaU s t ev ->YaaU t u ev ->YaaU s u ev.
Proof. intros A B x H;exact(eq_trans(B x H)(A x H)). Qed.

Theorem YbWA {F}(h t:state 64 F)q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
mapped h ->Yab h ev ->Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->Yaf r ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(YaaU h t ev /\Yk5 h t) /\Yab t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\Yab u ev /\Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\(YaaU h u ev /\Yk5 h u) /\
Ya u(strlit "addr")(ev+n2w 240)%w /\Ya u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=> Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(YaaU h t ev /\Yk5 h t) /\Yab t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\Yab u ev /\Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\(YaaU h u ev /\Yk5 h u) /\
Ya u(strlit "addr")(ev+n2w 240)%w /\Ya u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\Yl t=Yl last).
change(Post t).
assert(Back:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Frame[(Fin & (K & H) & Bt)|(u & last & c & A & M & Buf & I & K & D & C & E & Eq)].
- left;split;[exact(YfT h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[|change(Yab(Yl y)ev);rewrite Frame;exact Bt].
split;[|exact(YaaV h x y Frame H)].
intros i Off;rewrite(f_equal(@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj K(conj D(conj C(conj E(eq_trans Frame Eq))))))))). }
assert(P0:Yk5 h h)by(repeat split;intros;reflexivity).
assert(G0:YaaU h h ev)by(intros i I;reflexivity).
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(Ycf1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & (K & H) & Bt)|(u1 & l1 & v1 & S1 & M1 & B1 & (K1 & H1) & Keep1 & L1 & R1 & F1)];[left;exact(conj Done(conj(conj(Yakp h h _ ev G0 K)(YLe h h _ P0 H))(Bt Buf0)))|].
apply(Back _ _ F1).
pose proof(Yakp h h u1 ev G0 K1)as G1.
pose proof(YLe h h u1 P0 H1)as P1.
pose proof(Keep1 Buf0)as Buf1.
destruct(YebK _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (K2 & H2) & Keep2 & A2 & _ & R2 & F2).
apply(Back _ _ F2).
pose proof(Yakp h u1 u2 ev G1 K2)as G2.
pose proof(YLe h u1 u2 P1 H2)as P2.
pose proof(Keep2 Buf1)as Buf2.
destruct(Ycf1 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Good)
as[(Done & (K & H) & Bt)|(u3 & l3 & v3 & S3 & M3 & B3 & (K3 & H3) & Keep3 & L3 & R3 & F3)];[left;exact(conj Done(conj(conj(Yakp h u2 _ ev G2 K)(YLe h u2 _ P2 H))(Bt Buf2)))|].
apply(Back _ _ F3).
pose proof(Yakp h u2 u3 ev G2 K3)as G3.
pose proof(YLe h u2 u3 P2 H3)as P3.
pose proof(Keep3 Buf2)as Buf3.
destruct(Ycf1 _ h u3 l3 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Good)
as[(Done & (K & H) & Bt)|(u4 & l4 & v4 & S4 & M4 & B4 & (K4 & H4) & Keep4 & L4 & R4 & F4)];[left;exact(conj Done(conj(conj(Yakp h u3 _ ev G3 K)(YLe h u3 _ P3 H))(Bt Buf3)))|].
apply(Back _ _ F4).
pose proof(Yakp h u3 u4 ev G3 K4)as G4.
pose proof(YLe h u3 u4 P3 H4)as P4.
pose proof(Keep4 Buf3)as Buf4.
destruct(Ycf1 _ h u4 l4 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Good)
as[(Done & (K & H) & Bt)|(u5 & l5 & v5 & S5 & M5 & B5 & (K5 & H5) & Keep5 & L5 & R5 & F5)];[left;exact(conj Done(conj(conj(Yakp h u4 _ ev G4 K)(YLe h u4 _ P4 H))(Bt Buf4)))|].
apply(Back _ _ F5).
pose proof(Yakp h u4 u5 ev G4 K5)as G5.
pose proof(YLe h u4 u5 P4 H5)as P5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YdiG _ h u5 l5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r Ar6 Ms S5 B5 R5 Good)
as[(Done & (K & H) & Bt)|(u6 & l6 & v6 & S6 & M6 & B6 & (K6 & H6) & Keep6 & L6 & R6 & F6)];[left;exact(conj Done(conj(conj(Yakp h u5 _ ev G5 K)(YLe h u5 _ P5 H))(Bt Buf5)))|].
apply(Back _ _ F6).
pose proof(Yakp h u5 u6 ev G5 K6)as G6.
pose proof(YLe h u5 u6 P5 H6)as P6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YdiG _ h u6 l6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r Ar7 Ms S6 B6 R6 Good)
as[(Done & (K & H) & Bt)|(u7 & l7 & v7 & S7 & M7 & B7 & (K7 & H7) & Keep7 & L7 & R7 & F7)];[left;exact(conj Done(conj(conj(Yakp h u6 _ ev G6 K)(YLe h u6 _ P6 H))(Bt Buf6)))|].
apply(Back _ _ F7).
pose proof(Yakp h u6 u7 ev G6 K7)as G7.
pose proof(YLe h u6 u7 P6 H7)as P7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YdiG _ h u7 l7 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r Ar8 Ms S7 B7 R7 Good)
as[(Done & (K & H) & Bt)|(u8 & l8 & v8 & S8 & M8 & B8 & (K8 & H8) & Keep8 & L8 & R8 & F8)];[left;exact(conj Done(conj(conj(Yakp h u7 _ ev G7 K)(YLe h u7 _ P7 H))(Bt Buf7)))|].
apply(Back _ _ F8).
pose proof(Yakp h u7 u8 ev G7 K8)as G8.
pose proof(YLe h u7 u8 P7 H8)as P8.
pose proof(Keep8 Buf7)as Buf8.
destruct(YebH _ h u8 l8 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S8 B8 R8 Good)
as[(Done & (K & H) & Bt)|(u9 & l9 & v9 & S9 & M9 & B9 & (K9 & H9) & Keep9 & L9 & R9 & F9)];[left;exact(conj Done(conj(conj(Yakp h u8 _ ev G8 K)(YLe h u8 _ P8 H))(Bt Buf8)))|].
apply(Back _ _ F9).
pose proof(Yakp h u8 u9 ev G8 K9)as G9.
pose proof(YLe h u8 u9 P8 H9)as P9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YdiG _ h u9 l9 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r Ar10 Ms S9 B9 R9 Good)
as[(Done & (K & H) & Bt)|(u10 & l10 & v10 & S10 & M10 & B10 & (K10 & H10) & Keep10 & L10 & R10 & F10)];[left;exact(conj Done(conj(conj(Yakp h u9 _ ev G9 K)(YLe h u9 _ P9 H))(Bt Buf9)))|].
apply(Back _ _ F10).
pose proof(Yakp h u9 u10 ev G9 K10)as G10.
pose proof(YLe h u9 u10 P9 H10)as P10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact(conj G10 P10)|]]]]].
split.
- unfold Ya in *.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End Qb3w.

Module QctH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY Qkh Qa1V Qaa3 QavQ Q0R Qb3w QDj QJt Qasz QbOE QoH Qas QeL QY QT QU Qau QcK QZ Qcw QbQ Qaj Qm4 QaV QhE Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai QJ Qac Qbs Qaa QnA QN Qar QG Qcd Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Lemma YfHt {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "acc")c ->evaluate(YFJ,s)=(None,t) ->
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M(N & Ix & LF & LH)Addr C E.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(Yxf s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YcW s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
intros cell HiCell;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
exact(Yd4u en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(Yhs s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.

Theorem YfG3 input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yel ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\Ykc h t bs tx msg fence first ev rec addr \/
Yy2(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\Yab u ev /\Y7 u /\
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\Ykc h u bs tx msg fence first ev rec addr /\
Ya u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Clear Lo Cell Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Zero:YeG h h bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof Clear as(Cls & Unt & Rx & _).
destruct(YbWA h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|split].
- exact(YTG h h t _ _ _ _ _ H Zero).
- exact(YaIN h t ev rec addr _ Fr Unt Cell(proj1(proj1(proj1(proj2 Done))))K). }
assert(W3:Ykc h u3 bs tx msg fence first ev rec addr).
{ split;[exact(YTG h h u3 _ _ _ _ _ H3 Zero)|].
exact(YaIN h u3 ev rec addr _ Fr Unt Cell(proj1(proj1(proj1(proj2 B3))))K3). }
assert(Ch:Yd9(effect_function YcE 2)Ye6=true /\
keeps_local(strlit "addr")Ye6=true /\keeps_local(strlit "acc")Ye6=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ exact(watch_frame h l3 t _ _ _ _ _ _ _ _ F3
(watch_stack Ye6 h u3 l3 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Lf W3)). }
apply(YfT h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOQ h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye6 2 _ Cc M3 B3 E Lf). }
pose proof(watch_stack Ye6 h u3 u4 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Logic.I W3)as W4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first Ye6 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(Yai5 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YFJ u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "acc")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YcIa u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Reg5.
pose proof(YfHt u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as High.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
pose proof(proj2(Yr8 Ye6 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(YcW u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists YFJ,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite <-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
split;[exact(YpL h u4 u5 _ _ _ _ _(proj1 W4)Reg5)|].
apply(YMg u4 u5 ev rec addr _ Fr Gap Rx(proj2 W4)(proj1(proj1 I5))).
intros x A;apply High;change(w2n Yy)with scratchStart;lia.
Qed.
End QctH.

Module QcG6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY Qkh Qaa3 QDM Qas QT QU Qb8 Qa4g Qape Qan Qaj QaD Qhk QrT QQ QbZ Qa6 Qab Qai QJ QeR QfY Qac Qaa QaG QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem Yer3 input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yaw ex ev rec ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
YeG ex ef bs tx msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(YhH _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Idxen:YbS en bs tx)by exact(YdD ex en _ _ eq_refl Idx).
assert(Key:YdQ en bs tx target)by(left;exact(conj High Fit)).
destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(proj1(Y4R input ctxt s0 k en z v1 lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)
(Yei ex en ev rec eq_refl Prefix)RMen Sponge target Kp Kb Kaddr))as CacheZ.
assert(R0:YeG ex ex bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof(YpL ex en z _ _ _ _ _(Yt6 ex ex en _ _ _ _ _ eq_refl R0)CacheZ)as PostZ.
destruct(Ybfg input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YiI ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfC u1 tx(YE bs))by exact(YiI z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yt6 ex last1 ef bs tx msg fence first Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(YhH _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfC en2 tx(YE bs))by exact(YiI u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(Yewf en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)Gap After Me2 Sk Body2)as Keep.
pose proof(YpL ex en2 z2 _ _ _ _ _(Yt6 ex z en2 _ _ _ _ _ eq_refl PostZ)Keep)as Cache2.
apply(Yt6 ex last2 last1 bs tx msg fence first Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(Yt6 ex u2 last2 bs tx msg fence first Final(Yt6 ex z2 u2 bs tx msg fence first eq_refl Cache2)).
Qed.
End QcG6.

Module Qdug.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qkh Qa1V Q0R QctH QaVf QaTN QDj QaIq QbGG QcG6 Qas QT QU Qm7 QhS Qan QZ QbQ Qaj QaD QaV QhE QQ Qa6 QbS Qab Qai QJ QaW Qac Qag Qbs Qaa QN Qa04 QG Qet Qaz Qam Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem Yiab input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yah bs tx ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yel ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\Ykc h t bs tx msg fence first ev rec addr \/
Yy2 fb h ev(strlit "warm_after_charge") /\Yy2 fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h YzS u /\mapped u /\Yab u ev /\Y7 u /\
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\Ykc h u bs tx msg fence first ev rec addr /\
evaluate(YzS,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Clear Lo Cell Run Good Low.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(YfG3 input ctxt s0 k YyH h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ left;exact Done. }
unfold YyH in S,Rx.
destruct(Ykt _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(Y7v x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YGi x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(YcW x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YfHb start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr
C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
destruct(Y7u start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(YfT h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaL in *;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yej y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(YhH _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(Yn _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaN _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(Yer3 input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After
(proj1(proj1(proj1(proj2 Ben))))RM CodeCache Idx Order Kaddr Hi Fit Body)as RegZ.
pose proof(YaVi input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D(Yn _ _ _ _ _ _ Sys CodeSite)U P(N.le_trans _ _ _ Time Ct)Sponge N(proj1(proj2 Ben))
RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
destruct(Ya2A input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys(Yn _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az & Keep & aa & ak & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof Ben as(_ & _ & ((_ & _ & _ & Stack) & _) & Ix & _).
destruct(Ybi5 input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys(Yn _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells & _).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
assert(WatchZ:Ykc h z bs tx msg fence first ev rec addr).
{ split;[exact(YpL h en z _ _ _ _ _(proj1 WatchEn)RegZ)|].
exact(YMg en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 WatchEn)
(proj1(proj1(proj1(proj2 Bz))))HighZ). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(YfT h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|]]].
exact(conj(watch_frame h z u _ _ _ _ _ _ _ _ eq_refl WatchZ)(conj Tail(eq_trans F Ft))).
Qed.
End Qdug.

Module Qduh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY Qa1V Qaa3 QavQ Q0R QDj Q7K Qbnr Qom Qasy QeL QT Qon Qbex QbQ QaV QhE Qbr Ql3 QQ QbS Qer Qab Qcf Qao QJ Qbv Qag QN QkW Qet Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Lemma Yh9t {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r addr:
Yel ev rec addr ->
Ykc h x bs tx msg fence first ev rec addr ->panSem.code x=Yi ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\Yab z ev /\Ykc h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch Cy(N & J & LF & LH)Buf Span En Body Flow.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(YjP _(Yju 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(Yboi x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(Yafh x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(YeK x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
split;[exact(YTG h x z _ _ _ _ _(conj G(conj D(conj B Low))) (proj1 Watch))|].
exact(YMg x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 Watch)
(proj1(proj1(Yak8 x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)))High). }
split;[exact N|split;[exact(Yak8 x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YQG x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma YiaD {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r addr:
Yel ev rec addr ->
Ykc h x bs tx msg fence first ev rec addr ->mapped x ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->
(forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
Yab u ev ->copy_span u ev args) ->
evaluate(YzS,x)=(r,z) ->Yaf r ->
Ya0 z ev rec /\Ykc h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch M B Buf Span Run Good.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\Yab u ev /\Ykc h u bs tx msg fence first ev rec addr).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I & Fp & G);split;[exact(Y2J h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)|].
split;[exact(Yej s t ev E Fp)|split].
- exact(YTG h s t _ _ _ _ _(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))) (proj1 G)).
- exact(cellP_data s t ev rec addr _ E(proj2 G)). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yd9 Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcC copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(Yh9t u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o addr Clear K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy Cells)). }
pose proof(YtX copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(Ykt _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Watch))E Lf)as(I & _ & K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Watch))E Logic.I)as(I & _ & K).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yd9(effect_function YcE 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+ exact(proj1(proj1(proj2(proj2(YOQ h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+ exact(watch_stack copy_pc h y z ev rec 3 r _ _ _ _ _ addr CheckPC My Fr Gap Clear R Lf K).
Qed.
End Qduh.

Module Qcap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjY Qkh Qaa3 Qdug Qa4j Qa5u QDj Q7K Qbnr Qduh QT QU Qke QeO Qel Qan QaK QaE QbQ Qaj Qm4 QaD QaV QhE Qp1 QdN Qeg QQ Qa6 QbS Qbp Qgf Qv3 Qab Qai QaH Qao QJ QaW Qac Qag Qni QiU Qaa QN QEZ QG Qay Qet Qaz QhH Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Theorem YiG2 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YdU h ->Yab h ev ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yel ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->
evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yaf r ->
Ykc h y bs tx msg fence first ev rec addr.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Clear Lo Cell Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(YaN _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(Yiab input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Sys Site Time Order Bh Live Floor U V Before KeyGap After Clear Lo Cell Run Good Ty)
as[(Done & Saved)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & Tail & Frame)].
- exact Saved.
- assert(Span:forall site args v,reached copy_guard u site v ->YJ site(strlit "buffer_read")args ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
Yab v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y49 h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl
(Y6A h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YiaD u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r addr Clear Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(watch_frame h last y _ _ _ _ _ _ _ _ Frame Cl).
Qed.

Theorem YbYK input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YdU s ->Yab s ev ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yan=Some(ValWord(n2w 60)) ->
evaluate(Yz,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yel ev rec addr ->Yen ev rec addr ->cellP s ev rec addr(memory s addr) ->
YeG s t bs tx msg fence first /\memory t addr=memory s addr.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=60).
assert(Byte:List.In op Yz4)by(unfold op;cbn;auto 8).
set(en:=YaY s(n2w op)).
pose proof(Yis _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(Ytm op))h ->
Yl h=Yl s ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
Ykc s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(Yjw s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_ & Ih).
pose proof(Yix s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.

change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yi0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(Yej s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:YdU h).
{ intros child A;change(YxD(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YD(Yl s)child);rewrite <-Eq;exact A. }
assert(E:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite E;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YiG2 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After Clear Lo Ch Run Good)as(Reg & Cy).
split;[|now rewrite E in Cy].
refine(YpL s h y _ _ _ _ _(Yt6 s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Ykc s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main sys en z op _ _ ret(YEX op Byte)(YEW op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main sys en z op _ _ exn(YEX op Byte)(YEW op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z & j & Work & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Action z _ Run Logic.I)as(Reg & _ & _ & Keep).
split;[exact(Yt6 s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg & Lz & _ & Az);pose proof(YP _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
split.
+ refine(Yt6 s u t _ _ _ _ _ End _).
refine(YpL s z u _ _ _ _ _ Reg _).
destruct(YsT entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(YsX z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+ rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qcap.

Module Qdui.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjY QVb Qcap QY QT Qfq Qan QaK QZ QaE QbQ Qaj QaD QQ QbZ Qa6 QbS Qbp Qai QJ QN QG Qaz Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Lemma Yiad input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YdU s ->Yab s ev ->Y7 s ->
eval s Yan=Some(ValWord(n2w 60)) ->
evaluate(Yz,s)=(None,t) ->
YD t ev /\Yj t ev 112=Yj s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main KeyGap After Sys Site U P Time Floor Order Live Copy Buf Arena Fetch Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Live as(N & J & ((Ev & Cur & Empty & St) & L) & Ix).
pose proof(proj1(proj1 J))as Sx.
pose proof(Ycz s ev rec Sx)as Rec.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
destruct(Yub s ev Buf Arena(Copy ev Ev))as(H32 & _ & _ & Align & _).
pose proof(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Site(surjective_pairing(evaluate(main,sys)))Call))as Low.
destruct(Ydgd ReadCopy input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D M Sys Site Time Copy Buf Live Floor U P Fetch Call Low(ex_intro _ _(conj H32 Align)))as(((New & _) & Obs) & _).
split;[exact(proj1 New)|split].
2:{ intros x Above;apply Obs;split;[now right|].
intro E;rewrite E,Yq in Above by(pose proof(w2n_lt ev);lia);lia. }
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia).
unfold Yj.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(proj2(YbYK input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(ev+n2w 112)%w
D Copy Buf Sys Site U P Time Floor Order N Rec J Ix L Fetch Call Before KeyGap After
(conj _(conj _(conj _(conj _ _))))_(conj Sx(conj _ eq_refl)))).
- split;[right;rewrite Off by lia;lia|intros i I;apply Ne;cbn in I;lia].
- split;[apply Ne;lia|rewrite Off by lia;lia].
- rewrite Off by lia;lia.
- apply Ne;lia.
- apply Ne;lia.
- split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;rewrite R32,Off in E by lia;lia].
- destruct St as(base & sp & cap & fp & top & B & Sp & C & Size & Limit & Lw & Fitb & _).
intros base' cap' Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;rewrite Off by lia;lia.
Qed.
End Qdui.

Module QbDc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import ListNotations.
Import Qd6 QaLU QPb Qas QeL Qap Qbr QQ Qer Qcf Qac Qbf QN QBl Qad.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.


Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation E:=(@YFx F bs pl rows n bo arr tx log builder msg fence first).

Lemma YasY(o s t:state 64 F):
Yl t=Yl s ->E o s ->E o t.
Proof.
intros Frame A.
exact(Y0d bs pl rows n bo arr tx log builder msg fence first o s t A
(Yahk bs pl rows n bo arr tx log builder msg fence first s t(proj1 A)Frame)).
Qed.

Lemma Ycyi(o s t:state 64 F):
E o s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k(map strlit["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->E o t.
Proof.
intros A D B K W.
pose proof(proj1 A)as(hp & _ & _ & _ & H & Al & Max & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;change(w2n hp<=scratchStart)in Max;lia).
pose proof(YTM s t bs pl rows n bo arr tx log builder msg fence first hp hp(proj1 A)H
ltac:(unfold Yo;rewrite K by(cbn;tauto);exact H)Al(conj(N.le_refl _)Max)
(K(strlit "bs")ltac:(cbn;tauto)) (K(strlit "ts")ltac:(cbn;tauto))D B Keep)as R.
refine(Y0d bs pl rows n bo arr tx log builder msg fence first o s t A
(Ybjx bs pl rows n bo arr tx log builder msg fence first s t hp(proj1 A)R H D B _)).
intros a _;exact(Keep a).
Qed.

Lemma Ybjy(o s t:state 64 F):Yk5 s t ->E o s ->E o t.
Proof.
intros(G & D & B & W)A;refine(Ycyi o s t A D B _ W);intros;now rewrite G.
Qed.

Lemma YbNA stmt(o s t:state 64 F)ev rec fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->
Ya0 s ev rec ->evaluate(stmt,s)=(r,t) ->YaU r ->E o s ->E o t.
Proof.
intros Static M Fr St Run Flow A.
destruct(Ysx stmt s t ev rec fuel r Static M Fr St Run Flow)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Ycyi o s t A D B _ W);intros key I;apply K;cbn in I|-*;tauto.
Qed.
End Steps.
End QbDc.

Module Qduj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY QaLU QavQ Q0R Qbnj Qxu QLx QbDc Qasz Qbgi QoH Qas QeL QY QU Qau Qga Qcw QbQ Qaj Qm4 QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai QJ Qac Qag Qbs Qaa QN QG Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem Yh9A input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YFx bs pl rows n bo arr tx log builder msg fence first h h ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\YFx bs pl rows n bo arr tx log builder msg fence first h t /\(Ydp h ev ->Yhd h t ev rec) \/
Yy2(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\Yab u ev /\Y7 u /\
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\YFx bs pl rows n bo arr tx log builder msg fence first h u /\(Ydp h ev ->Yhd h u ev rec) /\
Ya u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:Ydp h ev ->Yhd h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(Ycjj h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|];split;[exact(Ybjy bs pl rows n bo arr tx log builder msg fence first h h t H Rows)|intro Al;exact(Yph h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(Ybjy bs pl rows n bo arr tx log builder msg fence first h h u3 H3 Rows)as Rows3.
assert(G3:Ydp h ev ->Yhd h u3 ev rec)
by(intro Al;exact(Yph h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yd9(effect_function Ytc 2)Ye6=true)by(vm_compute;reflexivity).
assert(Ch:Yd9(effect_function YcE 2)Ye6=true /\
keeps_local(strlit "addr")Ye6=true /\keeps_local(strlit "acc")Ye6=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ exact(YasY bs pl rows n bo arr tx log builder msg fence first h l3 t F3(YbNA bs pl rows n bo arr tx log builder msg fence first Ye6 h u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Rows3)). }
intro Al;apply(Ymo h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YFp h u3 l3 ev rec(G3 Al)(YCg Ye6 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(YfT h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOQ h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye6 2 _ Cc M3 B3 E Lf). }
pose proof(YbNA bs pl rows n bo arr tx log builder msg fence first Ye6 h u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first Ye6 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(Yai5 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YFJ u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "acc")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(Yfso u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5)as KeepRecords.
pose proof(Y0d bs pl rows n bo arr tx log builder msg fence first h u4 u5 Rows4(conj RM5 KeepRecords))as Rows5.
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
pose proof(proj2(Yr8 Ye6 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(YcW u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists YFJ,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite <-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(Yph h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YFp h u3 u4 ev rec(G3 Al)(YCg Ye6 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End Qduj.

Module Qduk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QaLU QbDc QhS QLI QbQ Qxp QQ QbS QjM QJ QaS5 QN QdO QG Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Example expand_counter_frame:List.Forall Ybew rollback_counter_keys.
Proof. repeat(apply Forall_cons;[unfold Ybew;split;vm_compute;reflexivity|]);constructor. Qed.

Lemma Yh9J {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args YcX ls rt ->
evaluate(YcX,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
YFx bs pl rows n bo arr tx log builder msg fence first o x ->YFx bs pl rows n bo arr tx log builder msg fence first o t.
Proof.
intros site Cs Root M(N & (Xx & Res & Ox) & (_ & Links) & Handles)Bf Ba Enter Body.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Rows.
refine(Ycyi bs pl rows n bo arr tx log builder msg fence first o x t Rows Dom Be _ Low).
intros key I;apply K;cbn in I|-*;tauto.
Qed.
End Qduk.

Module QciK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdV QaA Qbe QaB QGw Qbdr QDM QaZ7 QaLQ QY QT QU Qbd Qdl Qbg QLH QrT QQ QcQ Qat QOR Qab QbD Qag Q1r QWI QaG Q39 QN Qaz QaO Qam QaT Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Lemma YdlA {F}(s t:state 64 F)tx msg:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yfe s t tx msg.
Proof.
intros E D B;split;[unfold Yj;now rewrite(f_equal fst E:memory t=memory s)|exact(Y3O s t tx E D B)].
Qed.

Theorem Yf3j {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
Yfe s t tx msg.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
set(O:=YR bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
pose proof Prefix as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(YdlA s t tx msg Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSi s en bs tx msg fence first O Prefix Before De Be)as Pre.
assert(Ce:YfC en tx buf)by(apply(Yxr s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around).
pose proof(YgR en entry _ _ _ _ _ _ eq_refl Pre)as Re.
pose proof(Yatw entry z bs pl rows n bo arr tx log builder msg fence first Re Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfC entry tx buf)by(exact(Yxr en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YaCc entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfC u tx buf)by(exact(Yxr z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YgR z u bs tx msg fence first O eq_refl Ck)as Tu.
destruct Cu as(h & item & P & Slot & Row & Size & Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(YbLx u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h(YgR z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write))as Tmid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(Ygn s en t tx msg(YdlA s en tx msg Before De Be)_).
refine(Ygn en entry t tx msg(Ygl en entry tx msg eq_refl)_).
refine(Ygn entry z t tx msg _ _).
+ exact(YarJ entry z bs pl rows n bo arr tx log builder msg fence first Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around Re).
+ refine(Ygn z u t tx msg(Ygl z u tx msg eq_refl)_).
refine(Ygn u mid t tx msg _(YdlA mid t tx msg All D B)).
exact(YdlB u mid bs pl rows n bo arr tx log builder msg fence first(Build_record_table 40 52 56 8) "k" buf
Tu Tmid ltac:(unfold tx_rows;cbn[List.In];tauto) (or_intror eq_refl)Mu Key Write).
Qed.
End QciK.
