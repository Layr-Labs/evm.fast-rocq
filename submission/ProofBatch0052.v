From Candidate Require Import ProofBatch0051 ProofBatch0006 ProofBatch0004 ProofBatch0000 ProofBatch0007 ProofBatch0001 ProofBatch0005 ProofBatch0044 ProofBatch0030 ProofBatch0049 ProofBatch0034 ProofBatch0035 ProofBatch0014 ProofBatch0012 ProofBatch0009 ProofBatch0011 ProofBatch0013 ProofBatch0028 ProofBatch0029 ProofBatch0022 ProofBatch0043 ProofBatch0046 ProofBatch0038 ProofBatch0033 ProofBatch0039 ProofBatch0018 ProofBatch0023 ProofBatch0015 ProofBatch0037 ProofBatch0003 ProofBatch0026 ProofBatch0016 ProofBatch0040 ProofBatch0045 ProofBatch0050 ProofBatch0024 ProofBatch0036 ProofBatch0019 ProofBatch0025 ProofBatch0031 ProofBatch0047 ProofBatch0042 ProofBatch0008 ProofBatch0010 ProofBatch0017 ProofBatch0032 ProofBatch0021.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.

Module QcDf.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QcqB Q1f Qb14 QbcQ QbWA Qay1 QZ QT QaPI QU QaY Qfx Qaw Qae QQ Quu QwB Qnk QaGS QaL.

Open Scope N_scope.
Local Opaque evaluate.

Local Lemma branch_fields_suffix:
exists guard,YdkF=
Seq(If guard(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w 9)])Skip)
(YbeL Yw6).
Proof. eexists;reflexivity. Qed.

Theorem Yjol {F}(s t:state 64 F)hp fp sp arr branch top lo hi kinds live:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "arr2")arr ->YuW s arr 17 lo hi ->hi<dimword 64 ->
Ya s Yw6 branch ->Ya s YbF top ->
live branch ->kinds branch=branch_block ->
YnC s hp lo hi kinds live ->
evaluate(YdkH,s)=(None,t) ->
YnC t hp lo hi kinds live /\
(forall prev,w2n sp<=w2n top ->memory s top=panSem.Word prev ->Ya t YbF prev) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
a<>(branch+n2w 8)%w ->a<>(branch+n2w 16)%w ->
a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Arr Rows Hi Br Top Live Kind(Layout & Graph & Values)Run.
assert(Room:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Size;rewrite Kind in Size;exact Size. }
assert(Floor:w2n hp<=w2n fp).
{ destruct Order as(_ & Low & High & _);change(w2n Yy)with scratchStart in Low;lia. }
assert(Span:YaEN lo hi 160
(theWord(memory s(branch+n2w 160)%w))(theWord(memory s(branch+n2w 168)%w))).
{ exact(Values branch 160 Live ltac:(rewrite Kind;reflexivity)). }
destruct(YfMM s t hp fp sp arr branch lo hi M Arena Order
Arr Rows Hi Br ltac:(lia)Span Run)
as(written & last & Value & Node & Code & Finish & Mem & Leave & Locals & Keep).
assert(New:YnC written hp lo hi kinds live).
{ split;[exact Layout|].
refine(Yhql(memory s)(memory written)(w2n hp)kinds live
branch lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live Kind Graph Values Value _).
intros a Fit P L;apply Keep;[left;lia|exact P|exact L]. }
destruct branch_fields_suffix as(guard & Suffix);rewrite Suffix in Finish.
destruct(Ya3 _ _ _ _ Finish)as(u & Valid & End).
pose proof(YMq _ _ written u Code Valid)as ->.
assert(T:Ya written YbF top)by exact(Locals YbF top ltac:(discriminate)ltac:(discriminate)Top).
destruct(YcQw written last Yw6 hp branch top lo hi
kinds live Node T Live New End)as(Forest & _ & Fields).
split;[unfold YnC;rewrite Mem;exact Forest|].
split.
- intros prev Low Link.
assert(Space:w2n branch+176<=w2n sp).
{ destruct Order as(_ & Heap & Fp & Sp & _);lia. }
assert(LinkW:memory written top=panSem.Word prev).
{ rewrite Keep;[exact Link|now right| |].
all:intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt sp);lia);lia. }
apply Leave;[discriminate|discriminate|].
exact(proj1(Ydvw Yw6 written last top branch prev(w2n sp)
Node T LinkW ltac:(lia)Low End)).
- intros a Position P L V N;rewrite Mem,Fields by assumption.
apply Keep;[destruct Position;[left;lia|now right]|exact V|exact N].
Qed.
End QcDf.

Module QcU1.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaGS QaL Qfh QwB QZ Qtq Qm2 QWW QiC Qc2 Qbd QaF QaY Qnk QU.

Open Scope N_scope.

Local Lemma YjNv(n:word 64)off kind limit:
w2n n+Yde kind<=limit ->limit<=dimword 64 ->
off+8<=Yde kind ->
w2n(n+n2w off)%w=w2n n+off.
Proof. intros;apply Yq;lia. Qed.

Theorem YlSL(before after:YxR)limit kinds live
(branch child:word 64)index lo hi:
YjG limit live kinds ->limit<=dimword 64 ->
holds(Yli kinds live)before ->
holds(YKm lo hi kinds live)before ->
live branch ->kinds branch=branch_block ->index<16 ->Ygq live child ->
after(Qtq.slot_address branch index)=panSem.Word child ->
(forall a,a<>Qtq.slot_address branch index ->after a=before a) ->
holds(Yli kinds live)after /\holds(YKm lo hi kinds live)after.
Proof.
intros(Fit & SeparatedRanges)Limit Graph Values Live Kind Index Child Put Keep.
assert(Width:forall n,live n ->forall off,off+8<=Yde(kinds n) ->
w2n(n+n2w off)%w=w2n n+off).
{ intros n In off H;exact(YjNv n off(kinds n)limit(Fit n In)Limit H). }
assert(At:w2n(Qtq.slot_address branch index)=w2n branch+32+index*8).
{ unfold Qtq.slot_address;rewrite Width;[lia|exact Live|rewrite Kind;cbn[Yde];lia]. }
assert(Different:forall n,live n ->n<>branch ->forall off,off+8<=Yde(kinds n) ->
(n+n2w off)%w<>Qtq.slot_address branch index).
{ intros n In Ne off H Eq;apply(f_equal w2n)in Eq;rewrite(Width n In off H),At in Eq.
destruct(SeparatedRanges n branch In Live Ne)as[Earlier|Later];[lia|rewrite Kind in Later;cbn[Yde]in Later;lia]. }
split.
- intros n In;destruct(Graph n In)as(Tag & Edges);split.
+ rewrite Keep;[exact Tag|intro Eq;apply(f_equal w2n)in Eq;rewrite At in Eq].
destruct(decide(n=branch))as[->|Ne];[lia|].
destruct(SeparatedRanges n branch In Live Ne)as[E|E];[destruct(kinds n);cbn[Yde]in E;lia|].
rewrite Kind in E;cbn[Yde]in E;lia.
+ destruct(kinds n)eqn:K;cbn[YGP]in *;try exact I.
* rewrite Keep;[exact Edges|].
apply Different;[exact In|congruence|rewrite K;reflexivity].
* intros j J;unfold YmR.
destruct(decide(Qtq.slot_address n j=Qtq.slot_address branch index))as[->|Ne].
-- rewrite Put;exact Child.
-- rewrite Keep;[exact(Edges j J)|exact Ne].
- apply(holds_local _ before after);[|exact Values].
intros a(n & off & In & Offset & Seat).
destruct(kinds n)eqn:K;cbn[YRi]in Offset;try discriminate Offset;
injection Offset as <-.
all:destruct Seat as[->| ->];apply Keep.
all:try solve[apply Different;[exact In|congruence|rewrite K;cbn[Yde];lia]].
all:destruct(decide(n=branch))as[->|Ne].
all:try solve[apply Different;[exact In|exact Ne|rewrite K;cbn[Yde];lia]].
all:try solve[congruence].
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Width,At in Eq;
[lia|exact Live|rewrite Kind;cbn[Yde];lia].
Qed.

Definition YlO0:prog 64:=Store child_address(loc "result").

Theorem YfUX {F}(s t:state 64 F)limit kinds live branch child index lo hi:
YjG limit live kinds ->limit<=dimword 64 ->
holds(Yli kinds live)(memory s) ->
holds(YKm lo hi kinds live)(memory s) ->
live branch ->kinds branch=branch_block ->index<16 ->Ygq live child ->
Ya s(strlit "br")branch ->Ya s(strlit "i")(n2w index) ->
Ya s(strlit "result")child ->
evaluate(YlO0,s)=(None,t) ->
holds(Yli kinds live)(memory t) /\
holds(YKm lo hi kinds live)(memory t).
Proof.
intros Layout Limit Graph Values Live Kind Index Child Br I R Put.
destruct(YbE s t child_address(loc "result")_ child
(Ybcy s branch index Br I)R Put)as(_ & Cell & Frame).
exact(YlSL(memory s)(memory t)limit kinds live branch child index lo hi
Layout Limit Graph Values Live Kind Index Child Cell Frame).
Qed.
End QcU1.

Module Qb8A.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QcDf QauV QiC QalL Q1f Qfx Qaw Qae Q51 QcqB QcU1 Qay1 QbmW QaL QwB Qnk QaGS QQ Quu QaJ QaF QZ Qak QY QbN QaY QU Qbd QaC Qtq Qfb QaDh QbbS.

Open Scope N_scope.
Local Opaque evaluate.

Local Lemma advancing_branch_occupancy {F}(s t:state 64 F)top guard:
Ya s YbF top ->
evaluate(If guard(Store(increment YbF(n2w 40))
(Op Add[panLang.Load One(increment YbF(n2w 40));Const(n2w 1)]))Skip,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\
(forall a,a<>(top+n2w 40)%w ->memory t a=memory s a).
Proof.
intros Top Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[test]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(Yuk _ _ _ _ Run)as(value & Value).
destruct(YDM _ _ _ _ Value)as(x & y & _ & _ & ->).
destruct(YbE _ _ _ _ _ _(Ybc s _ _(n2w 40)Top)Value Run)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ Run)as(L & G);exact(conj L(conj G Keep)).
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
Qed.

Definition Ya1p off:Prop:=
off=8 \/off=16 \/off=160 \/off=168.

Theorem YlOS {F}(s t:state 64 F)
(hp fp sp branch top arr:word 64)slot lo hi kinds live:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s YbF top ->Ya s Yw6 branch ->
Ya s(strlit "i")(n2w slot) ->slot<16 ->
memory s(top+n2w 24)%w=panSem.Word arr ->
YuW s arr 17 lo hi ->hi<dimword 64 ->
live branch ->kinds branch=branch_block ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
YnC s hp lo hi kinds live ->
evaluate(YalX,s)=(None,t) ->
YnC t hp lo hi kinds live /\
(forall prev,memory s top=panSem.Word prev ->
Ya t YbF(if slot <? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,Ya1p off ->a<>(branch+n2w off)%w) ->
a<>(top+n2w 32)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Top Br Idx Index Arr Rows Hi Live Kind Above Room Forest Run.
destruct(Ya3 _ _ _ _ Run)as(u & Inc & Test).
destruct(YcU _ _ _ _ Inc)as(index & Step & ->).
pose proof(Ybc s _ _(n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in Step;injection Step as <-.
set(start:=set_var(strlit "i")(ValWord(n2w(slot+1)))s)in *.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(I:Ya start(strlit "i")(n2w(slot+1)))by apply YaS.
assert(T:Ya start YbF top)
by(exact(Yav s(strlit "i")(ValWord(n2w(slot+1)))YbF top ltac:(discriminate)Top)).
assert(B:Ya start Yw6 branch)
by(exact(Yav s(strlit "i")(ValWord(n2w(slot+1)))Yw6 branch ltac:(discriminate)Br)).
rewrite I in Test;cbn[ValWord word_cmp]in Test.
destruct(N.lt_ge_cases slot 15)as[Small|Last].
- assert(Comparison:word_lt(n2w(slot+1):word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false /\
(slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Comparison in Test.
destruct(Ya3 _ _ _ _ Test)as(v & PutSlot & Finish).
pose proof(Ybc start _ _(n2w 32)T)as Addr;unfold increment,YbF in Addr.
destruct(YbE start v _(Var Local(strlit "i"))_ _ Addr I PutSlot)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ PutSlot)as(L & _).
destruct(Ya3 _ _ _ _ Finish)as(z & StepSlot & StepMode).
destruct(YcU _ _ _ _ StepSlot)as(new_slot & _ & ->).
destruct(YcU _ _ _ _ StepMode)as(new_mode & _ & ->).
assert(Old:forall a,w2n a+8<=w2n hp ->memory v a=memory s a).
{ intros a Fit;apply Keep;intros ->;rewrite Yq in Fit by lia.
destruct Order as(_ & Heap & Fp & Sp & _);lia. }
destruct Forest as(Layout & Graph & Values).
split.
+ split;[exact Layout|].
exact(conj(Yaxs _ _ hp _ _ Layout Graph Old)
(Yaxt _ _ hp lo hi _ _ Layout Values Old)).
+ split.
* intros prev _;rewrite(proj2(N.ltb_lt _ _)Small).
unfold Ya,YbF in *;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,L;exact T.
* intros a _ _ D;exact(Keep a D).
- assert(slot=15)by lia;subst slot.
change(15+1)with 16 in Test.
change(evaluate(Ybgz,start)=(None,t))in Test.
destruct(YdH _ _ _ _ _ _ Test)as(src & v & Read & Rest & ->).
rewrite(YPb start top 24 arr src T Arr Read)in Rest.
set(entry:=set_var(strlit "arr2")(ValWord arr)start)in Rest.
assert(A:Ya entry(strlit "arr2")arr)by apply YaS.
assert(T':Ya entry YbF top)
by(exact(Yav start(strlit "arr2")(ValWord arr)YbF top ltac:(discriminate)T)).
assert(B':Ya entry Yw6 branch)
by(exact(Yav start(strlit "arr2")(ValWord arr)Yw6 branch ltac:(discriminate)B)).
destruct(Yjol entry v hp fp sp arr branch top lo hi kinds live
M Arena Order A Rows Hi B' T' Live Kind Forest Rest)as(End & Parent & Keep).
split;[exact End|].
split.
+ intros prev Link;change(Ya(YcP start v(strlit "arr2"))YbF prev).
apply YcI;[discriminate|exact(Parent prev Above Link)].
+ intros a Area Off _;apply Keep;[exact Area|apply Off;now left|apply Off;now right;left|
apply Off;now right;right;left|apply Off;now right;right;right].
Qed.

Theorem YlO1 {F}(s t:state 64 F)
(hp fp sp branch top child arr:word 64)slot lo hi kinds live:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s YbF top ->Ya s(strlit "result")child ->
memory s(top+n2w 16)%w=panSem.Word branch ->
YLn(memory s)top(BranchFrame slot) ->
YaxS s top arr 17 lo hi ->
w2n arr+272<=w2n hp ->
YLV(w2n arr)(w2n arr+272)kinds live ->
hi<dimword 64 ->live branch ->kinds branch=branch_block ->Ygq live child ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
YnC s hp lo hi kinds live ->
evaluate(Yax4,s)=(None,t) ->
YnC t hp lo hi kinds live /\
(forall prev,memory s top=panSem.Word prev ->
Ya t YbF(if slot <? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,Ya1p off ->a<>(branch+n2w off)%w) ->
a<>slot_address branch slot ->
a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->
memory t a=memory s a).
Proof.
intros M Arena Order Top Child Br(Index & Tag & Cursor) (Arr & Rows)
Extent SeparatedRanges Hi Live Kind Valid Low Upper(Layout & Graph & Values)Run.
assert(Floor:w2n hp<=w2n sp).
{ destruct Order as(_ & Heap & Fp & Sp & _);lia. }
destruct(YdH _ _ _ _ _ _ Run)as(b & u & BRead & Body & ->).
rewrite(YPb s top 16 branch b Top Br BRead)in Body.
set(outer:=set_var(strlit "br")(ValWord branch)s)in Body.
assert(T:Ya outer YbF top)
by(exact(Yav s(strlit "br")(ValWord branch)YbF top ltac:(discriminate)Top)).
destruct(YdH _ _ _ _ _ _ Body)as(i & v & Read & Updates & ->).
rewrite(YPb outer top 32(n2w slot)i T Cursor Read)in Updates.
set(entry:=set_var(strlit "i")(ValWord(n2w slot))outer)in Updates.
assert(Ready:Ya entry YbF top /\Ya entry(strlit "i")(n2w slot) /\
Ya entry Yw6 branch /\Ya entry(strlit "result")child).
{ unfold entry,outer,Ya,YbF,Yw6;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Ready as(Te & I & B & Ch).
destruct(Ya3 _ _ _ _ Updates)as(linked & PutChild & Rest).
destruct(Ya3 _ _ _ _ Rest)as(ready & Occ & Advance).
destruct(YfUX entry linked(w2n hp)kinds live branch child slot lo hi
Layout ltac:(pose proof(w2n_lt hp);lia)Graph Values Live Kind Index Valid B I Ch PutChild)
as(Linked & VLinked).
destruct(YbE entry linked child_address(Var Local(strlit "result"))_ child
(Ybcy entry branch slot B I)Ch PutChild)as(_ & _ & KeepChild).
destruct(Ybi _ _ _ _ PutChild)as(L & G).
assert(Tl:Ya linked YbF top)by(unfold Ya;rewrite L;exact Te).
destruct(advancing_branch_occupancy linked ready top _ Tl Occ)as(Lr & Gr & KeepOcc).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room.
change(w2n branch+176<=w2n hp)in Room.
unfold slot_address;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BranchFits:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room;exact Room. }
assert(KeepHeap:forall a,w2n a+8<=w2n hp ->memory ready a=memory linked a).
{ intros a Fit;apply KeepOcc;intros ->;rewrite Yq in Fit by lia;lia. }
assert(Forest:YnC ready hp lo hi kinds live).
{ split;[exact Layout|].
exact(conj(Yaxs _ _ hp _ _ Layout Linked KeepHeap)
(Yaxt _ _ hp lo hi _ _ Layout VLinked KeepHeap)). }
assert(Saved:memory ready(top+n2w 24)%w=panSem.Word arr).
{ rewrite KeepOcc,KeepChild.
- exact Arr.
- change((top+n2w 24)%w<>slot_address branch slot).
intro E;apply(f_equal w2n)in E;rewrite ExactSlot,Yq in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
assert(KeepRow:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+272 ->memory ready a=memory s a).
{ intros a From To;rewrite KeepHeap by lia.
apply KeepChild.
change(a<>(branch+n2w(32+slot*8))%w).
exact(YcFS(w2n arr)(w2n arr+272)(w2n hp)kinds live
branch a(32+slot*8)Layout ltac:(pose proof(w2n_lt hp);lia)Live
ltac:(rewrite Kind;cbn[Yde];lia)SeparatedRanges From To). }
assert(ReadyRows:YuW ready arr 17 lo hi).
{ intros j J;destruct(Rows j J)as(ptr & len & Data & Span).
exists ptr,len;split;[|exact Span].
unfold descriptor in *;rewrite !KeepRow;[exact Data| | | |].
- rewrite(proj2(Yzr arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj2(Yzr arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(Yzr arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(Yzr arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Map:mapped ready)
by(exact(YP _ _ _ _ Occ(YP _ _ _ _ PutChild M))).
assert(Ptrs:YaL ready hp fp sp)by(unfold YaL;rewrite Gr,G;exact Arena).
assert(Locs:forall k w,Ya entry k w ->Ya ready k w).
{ intros k w W;unfold Ya;rewrite Lr,L;exact W. }
destruct(YlOS ready v hp fp sp branch top arr slot lo hi kinds live
Map Ptrs Order(Locs _ _ Te)(Locs _ _ B)(Locs _ _ I)Index Saved ReadyRows Hi Live Kind
Low Upper Forest Advance)as(End & Parent & Last).
split;[exact End|].
split.
- intros prev Link.
assert(Link':memory ready top=panSem.Word prev).
{ rewrite KeepOcc,KeepChild.
- exact Link.
- change(top<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot in E;lia.
- intro E;apply(f_equal w2n)in E;rewrite Yq in E by lia;lia. }
apply YcI;[discriminate|apply YcI;[discriminate|exact(Parent prev Link')]].
- intros a In Off Slot Cursor' Occ'.
change(memory v a=memory s a).
rewrite Last by assumption;rewrite KeepOcc by exact Occ';apply KeepChild;exact Slot.
Qed.
End Qb8A.

Module QbRZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb8A QbvE QiC QbhE QaDh QbaJ Qa32 QbbS Q51 Qfx Qaw Qae Qay1 QwB Qnk QZ QQ Qtq QU.

Open Scope N_scope.

Theorem YkRW {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi slot rest kinds live:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s YbF top ->Ya s Yhp(n2w 0) ->
Ya s(strlit "result")child ->Ygq live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
YnC s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->
separated_record_arrays(memory s)top(BranchFrame slot::rest)kinds live ->
YLA s db arr n lo hi end_db ->
YLV 0(w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
evaluate(Yax4,s)=(None,t) ->
exists parent frames mode,
Ya t YbF parent /\Ya t Yhp(n2w mode) /\
YaL t hp fp sp /\
witness_chain(memory t)(w2n sp)scratchEnd parent frames /\
YnC t hp lo hi kinds live /\
active_witness_records t hp lo hi kinds live parent frames /\
separated_record_arrays(memory t)parent frames kinds live /\
YLA t db arr n lo hi end_db /\
((mode=0 /\exists node,Ya t(strlit "result")node /\Ygq live node) \/
(mode=2 /\exists j,frames=BranchFrame j::rest /\Ya t(strlit "slot")(n2w j))).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix Hi DatabaseEnd Run.
pose proof Record as(ds & saved & Extent & Desc & (branch & Branch & Kind & Br) & Link & Older).
pose proof Desc as(Ds & _).
pose proof Sep as(ds' & saved' & D & L & Ranges & OlderRanges).
rewrite Ds in D;injection D as Eq;subst ds'.
rewrite Link in L;injection L as Eq;subst saved'.
pose proof Chain as(_ & Low & High & Fields & _).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(HP:w2n hp<=w2n sp)by(destruct Order as(_ & Heap & Fp & Sp & _);lia).
assert(Width:w2n branch+176<=w2n hp).
{ pose proof(proj1(proj1 Forest)branch Branch)as Size;rewrite Kind in Size;exact Size. }
destruct(YlO1 s t hp fp sp branch top child ds slot lo hi kinds live
M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(pose proof(w2n_lt hp);lia)
Branch Kind Live Low ltac:(lia)Forest Run)as(New & Parent & Keep).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ unfold slot_address;rewrite Yq by(pose proof(w2n_lt hp);destruct Fields;lia);lia. }
assert(OffsetRoom:forall off,Ya1p off ->off+8<=Yde(kinds branch)).
{ intros off H;unfold Ya1p in H;rewrite Kind;cbn[Yde].
destruct H as[->|[->|[->| ->]]];lia. }
assert(Writes:forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->YcFR kinds live a).
{ intros a Fit Changed.
destruct(decide(a=slot_address branch slot))as[EqSlot|Other].
- exists branch,(32+slot*8);split;[exact Branch|split;[|exact EqSlot]].
destruct Fields as(Index & _);rewrite Kind;cbn[Yde];lia.
- destruct(classical_dec(exists off,Ya1p off /\a=(branch+n2w off)%w))
as[(off & Off & Equal)|Outside].
+ exists branch,off;exact(conj Branch(conj(OffsetRoom off Off)Equal)).
+ exfalso;apply Changed,Keep;[left;lia| |exact Other| |].
* intros off Off Eq;apply Outside;exists off;auto.
* intros ->;rewrite Yq in Fit by lia;lia.
* intros ->;rewrite Yq in Fit by lia;lia. }
assert(Scratch:forall a,active_witness_record_cell(memory s)top(BranchFrame slot::rest)a ->memory t a=memory s a).
{ intros a A.
destruct(Ya1N top(BranchFrame slot::rest)
(memory s)(w2n sp)scratchEnd a Chain Ceiling A)as(Above & _).
apply Keep;[now right| | | |].
- intros off Off ->;rewrite Yq in Above by
(pose proof(OffsetRoom off Off);rewrite Kind in *;cbn[Yde]in *;lia).
pose proof(OffsetRoom off Off)as Room;rewrite Kind in Room;cbn[Yde]in Room;lia.
- intros ->;rewrite ExactSlot in Above;destruct Fields as(I & _);lia.
- exact(YceR _ _ _ _ _ _ _ 32 Chain Ceiling A(or_introl eq_refl)).
- exact(YceR _ _ _ _ _ _ _ 40 Chain Ceiling A(or_intror(or_introl eq_refl))). }
destruct(YdgG s t hp lo hi kinds live top(BranchFrame slot::rest)
Record Sep(proj1 Forest)Writes Scratch)as(After & Separated).
assert(Database:YLA t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(Ya7v s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node & off & In & Space & Eq).
exact(False_rect _(YcFS 0(w2n end_db)(w2n hp)kinds live
node a off(proj1 Forest)ltac:(pose proof(w2n_lt hp);lia)In Space Prefix ltac:(lia)Fit Eq)). }
destruct(YdSB s t hp fp sp scratchEnd branch top child slot rest 0
M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)
as(parent & frames & mode & P & Md & End & Current & _ & Cases).
pose proof(Parent saved Link)as Saved.
assert(ParentEq:parent=(if slot <? 15 then top else saved)).
{ unfold Ya in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
exists parent,frames,mode;split;[exact P|split;[exact Md|split;[exact End|split;[exact Current|split;[exact New|]]]]].
destruct Cases as[(Small & Slot & -> & ->)|(Last & Result & -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in ParentEq;subst parent.
split;[exact(Yfoa _ _ _ _ _ _ _ _ slot(slot+1)After)|].
split;[exact Separated|split;[exact Database|right;split;[reflexivity|exists(slot+1);auto]]].
- assert(LtFalse:(slot <? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in ParentEq;subst parent.
destruct After as(_ & older & _ & _ & _ & Stored & Tail).
assert(Link':memory t top=panSem.Word saved)by(rewrite Scratch;[exact Link|now left]).
rewrite Link' in Stored;injection Stored as Eq;subst older.
destruct Separated as(_ & older & _ & Stored & _ & TailRanges).
rewrite Link' in Stored;injection Stored as Eq;subst older.
split;[exact Tail|split;[exact TailRanges|split;[exact Database|left;split;[reflexivity|]]]].
exists branch;split;[exact Result|now right].
Qed.
End QbRZ.

Module QbFU.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QbRY QbFT QbRZ QaGp Q51 Qfx Qaw Qae Q8D Qay1 QbhE QaDh QbaJ Qa32 QwB Qnk QbyP QaC QU QaP QQ Qat QaX.

Open Scope N_scope.

Theorem YkMc {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s YbF top ->Ya s Yhp(n2w 0) ->
Ya s(strlit "result")child ->Ygq live child ->
Ya s(strlit "db")db ->Ya s go_key(n2w 1) ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
YnC s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays(memory s)top(frame::rest)kinds live ->
YLA s db arr n lo hi end_db ->
YLV 0(w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
evaluate(snd YmS,s)=(None,t) ->
exists next parent frames mode ks more,
w2n hp<=w2n next /\YaL t next fp sp /\YbK next fp sp /\
Ya t YbF parent /\Ya t Yhp(n2w mode) /\
Ya t(strlit "db")db /\Ya t go_key(n2w 1) /\
witness_chain(memory t)(w2n sp)scratchEnd parent frames /\
YnC t next lo hi ks more /\
active_witness_records t next lo hi ks more parent frames /\
separated_record_arrays(memory t)parent frames ks more /\
YLA t db arr n lo hi end_db /\
YLV 0(w2n end_db)ks more /\
((mode=0 /\exists node,Ya t(strlit "result")node /\Ygq more node) \/
(mode=2 /\exists f tail,frames=f::tail /\Ya t(strlit "slot")(n2w(Ya1r f)))).
Proof.
intros M Arena Order Top Mode Child Live Db Go Chain Forest Records Separated Owned Prefix Hi End Run.
destruct(YlQk s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Order Top Mode Child Live Chain Forest Records Separated Owned Prefix Run)
as(entry & last & Arm & Exit & Map & Ptrs & Ch & Trees & Records' & Sep & Owned' & Locals).
assert(Final:forall name w,name<>strlit "hash" ->Ya last name w ->Ya t name w).
{ intros name w Ne W;rewrite Exit;apply YcI;[congruence|exact W]. }
assert(RecordLeave:forall heap ks more parent frames,
active_witness_records last heap lo hi ks more parent frames ->
active_witness_records t heap lo hi ks more parent frames).
{ intros heap ks more parent frames Recorded.
apply(YbiB last t heap heap lo hi ks more ks more parent frames Recorded);
[reflexivity|intros node In;auto|intros a _;rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(DatabaseLeave:YLA last db arr n lo hi end_db ->
YLA t db arr n lo hi end_db).
{ intros H;apply(Ya7v last t db arr n lo hi end_db H);
[rewrite Exit;reflexivity|rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
rewrite(Yavr s top Mode Top(proj1 Chain))in Run.
assert(Db':Ya t(strlit "db")db).
{ unfold Ya;rewrite(QaP.Ybl(strlit "db")YaKi eq_refl s t None Run Logic.I).
exact Db. }
assert(Go':Ya t go_key(n2w 1)).
{ unfold Ya;rewrite(QaP.Ybl go_key YaKi eq_refl s t None Run Logic.I).
exact Go. }
assert(T:Ya entry YbF top)by exact(Locals YbF top ltac:(discriminate)Top).
assert(Md:Ya entry Yhp(n2w 0))by exact(Locals Yhp(n2w 0)ltac:(discriminate)Mode).
assert(R:Ya entry(strlit "result")child)by exact(Locals(strlit "result")child ltac:(discriminate)Child).
destruct frame as[|slot].
- destruct(YkRZ entry last hp fp sp top child db arr end_db n lo hi
rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix End Arm)
as(parent & Rise & A & O & P & Mode' & Result & C & New & Active & S & Database & Disjoint).
exists(Yaa hp(n2w 56)),parent,rest,0,(Yg6 kinds hp extension_block),(fun node=>live node \/node=hp).
split;[exact Rise|split;[rewrite Exit;exact A|split;[exact O|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Disjoint|]]].
left;split;[reflexivity|exists hp;split;[apply Final;[discriminate|exact Result]|right;right;reflexivity]].
- destruct(YkRW entry last hp fp sp top child db arr end_db n lo hi
slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix Hi End Arm)
as(parent & frames & mode & P & Mode' & A & C & New & Active & S & Database & Cases).
exists hp,parent,frames,mode,kinds,live.
split;[reflexivity|split;[rewrite Exit;exact A|split;[exact Order|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Prefix|]]].
destruct Cases as[(-> & node & Node & In)|(-> & j & Frames & Slot)].
+ left;split;[reflexivity|exists node;split;[apply Final;[discriminate|exact Node]|exact In]].
+ right;split;[reflexivity|exists(BranchFrame j),rest;split;[exact Frames|]].
apply Final;[discriminate|exact Slot].
Qed.
End QbFU.

Module QbNk.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QbNj QbyP QbFU Qay1 QbhE QaDh QbaJ QaML Qa32 QaHN QcE Qaix Q51 Qfx Q8D Qaw Qae QaBQ Qa2F QaFN Qad QwB Qnk QU QaP Qbd QQ QaUZ QbN QaY.

Open Scope N_scope.
Local Opaque evaluate.

Definition YlOV {F}(s:state 64 F)lo hi live frames mode:Prop:=
(mode=0 /\exists child,Ya s(strlit "result")child /\Ygq live child) \/
(mode=1 /\exists p n,Ya s(strlit "cur_p")p /\Ya s(strlit "cur_n")n /\
lo<=w2n p /\w2n p+w2n n<=hi) \/
(mode=2 /\exists frame rest,frames=frame::rest /\
Ya s(strlit "slot")(n2w(Ya1r frame))).

Record witness_assembly {F}(s:state 64 F)db arr end_db n lo hi fp hp sp top frames mode kinds live:Prop:={
assembly_mapped:mapped s;
assembly_pointers:YaL s hp fp sp;
assembly_order:YbK hp fp sp;
assembly_top:Ya s YbF top;
assembly_mode:Ya s Yhp(n2w mode);
assembly_go:Ya s go_key(n2w 1);
assembly_db_word:Ya s(strlit "db")db;
assembly_chain:witness_chain(memory s)(w2n sp)scratchEnd top frames;
assembly_forest:YnC s hp lo hi kinds live;
assembly_records:active_witness_records s hp lo hi kinds live top frames;
assembly_ranges:separated_record_arrays(memory s)top frames kinds live;
assembly_db:YLA s db arr n lo hi end_db;
assembly_db_range:YLV 0(w2n end_db)kinds live;
assembly_end:w2n end_db<=w2n hp;
assembly_cap:hi<=w2n hp;
assembly_payload:YlOV s lo hi live frames mode
}.

Definition YcFM {F}(s:state 64 F)db arr end_db n lo hi fp:Prop:=
exists hp sp top frames mode kinds live,
witness_assembly s db arr end_db n lo hi fp hp sp top frames mode kinds live.

Definition Yhqm {F}(s:state 64 F) (end_db fp:word 64)lo hi:Prop:=
exists hp sp kinds live root,
YaL s hp fp sp /\YbK hp fp sp /\
YnC s hp lo hi kinds live /\
YLV 0(w2n end_db)kinds live /\
Ya s go_key(n2w 0) /\Ya s(strlit "result")root /\Ygq live root.

Local Lemma witness_database_rows_fit {F}(s:state 64 F)db arr n lo hi end_db:
YLA s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_ & _ & _ & _ & _ & _ & _ & Fit & _);exact Fit. Qed.

Theorem YlOW {F}(s t:state 64 F)db arr end_db n lo hi fp:
YcFM s db arr end_db n lo hi fp ->
evaluate(snd YmS,s)=(None,t) ->
YcFM t db arr end_db n lo hi fp \/Yhqm t end_db fp lo hi.
Proof.
intros(hp & sp & top & frames & mode & kinds & live &
[M Arena Ord Top Mode Go DbWord Chain Forest Records Ranges Db DbRange End Cap Payload])Run.
assert(Map:mapped t)by exact(YP _ _ _ _ Run M).
assert(DbFit:w2n arr+16*n<=w2n hp)
by(pose proof(witness_database_rows_fit _ _ _ _ _ _ _ Db);lia).
assert(Owned:YvW s db arr n lo hi).
{ apply(YgHF _ _ _ _ _ _ _ Db).
exists hp;split;[exact(proj1 Arena)|split;[exact End|exact(proj1(proj2 Ord))]]. }
assert(KeepDb:YTx s t hp ->YLA t db arr n lo hi end_db).
{ intros Kept;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(Ya7v s t db arr n lo hi end_db Db Dom Endian).
intros a Below;apply Kept;lia. }
destruct Payload as[(-> & child & Result & Live)|[(-> & p & length & P & N & Lo & Hi)|(-> & frame & rest & -> & Slot)]].
- destruct frames as[|frame rest].
+ change(top=n2w 0)in Chain;subst top.
rewrite(Ybei s Mode Top)in Run.
destruct(YcU _ _ _ _ Run)as(value & [= <-] & ->).
right;exists hp,sp,kinds,live,child.
split;[exact Arena|split;[exact Ord|split;[exact Forest|split;[exact DbRange|split;[apply YaS|]]]]].
split;[exact(Yav _ go_key(ValWord(n2w 0))(strlit "result")child ltac:(discriminate)Result)|exact Live].
+ destruct(YkMc s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Ord Top Mode Result Live DbWord Go Chain Forest Records Ranges Db DbRange Cap End Run)
as(next & parent & frames & mode & ks & more & Rise & P & O & T & Md & D & G & Ch & Trees &
Rs & S & Database & Sep & Choice).
left;exists next,sp,parent,frames,mode,ks,more.
constructor;try assumption;try lia.
destruct Choice as[Stop|Next];[now left|right;now right].
- assert(Config:YEq s hp fp sp top frames 1).
{ split;[exact M|split;[exact Arena|split;[exact Ord|split;[exact Top|split;[exact Mode|split;[exact Chain|]]]]]].
split;[exact(YcGP s hp lo hi kinds live top frames Records(proj1 Forest))|].
right;right;reflexivity. }
destruct(Yimo s t hp fp sp db arr top p length n lo hi frames kinds live
Config Owned DbFit Records Ranges Forest DbWord P N Lo Hi Cap Run)
as(next & scratch & parent & frames' & mode & ks & more & Rise &
(_ & Ptr & Ord' & T & Md & Ch & _ & _) & _ & Rs & S & Trees & Added & Old & Same & Locals & Choice).
left;exists next,scratch,parent,frames',mode,ks,more.
constructor;try assumption;try lia.
+ exact(Locals go_key(n2w 1)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Go).
+ exact(Locals(strlit "db")db ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)DbWord).
+ exact(KeepDb Old).
+ exact(Ycd1 0(w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+ destruct Choice as[Child|(-> & f & Frames & Shape & Slot)];[now left|right;right].
split;[reflexivity|exists f,frames;split;[exact Frames|]].
destruct Shape as[->| ->];exact Slot.
- destruct(YkLd s t hp fp sp db arr top n lo hi frame rest kinds live
M Arena Ord Owned DbFit Chain Records Ranges Forest Top Mode DbWord Slot Run)
as(next & ks & more & descends & Rise & P & O & T & Md & Ch & Rs & S & _ & Trees &
NewPayload & Added & Old & Same & DbWord' & Go').
left;exists next,sp,top,(frame::rest),(YbjS descends),ks,more.
constructor;try assumption;try lia.
+ exact(Go' _ Go).
+ exact(KeepDb Old).
+ exact(Ycd1 0(w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+ destruct descends.
* right;left;exact(conj eq_refl NewPayload).
* left;exact(conj eq_refl NewPayload).
Qed.

Local Lemma YlOT {F}(s:state 64 F)db arr end_db n lo hi fp:
YcFM s db arr end_db n lo hi fp ->
YcFM(dec_clock s)db arr end_db n lo hi fp.
Proof.
intros(hp & sp & top & frames & mode & kinds & live & Inv).
exists hp,sp,top,frames,mode,kinds,live.
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(YbiB s(dec_clock s)hp hp lo hi kinds live kinds live
top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.

Theorem YkR2 {F}(s t:state 64 F)db arr end_db n lo hi fp:
YcFM s db arr end_db n lo hi fp ->
evaluate(witness_scan,s)=(None,t) ->
Yhqm t end_db fp lo hi.
Proof.
remember(clock s)as ticks eqn:Tick;revert s t Tick.
induction ticks as[ticks IH]using(well_founded_induction N.lt_wf_0).
intros s t Clock Build Run.
pose proof Build as(_ & _ & _ & _ & _ & _ & _ & [_ _ _ _ _ Go _ _ _ _ _ _ _ _ _ _]).
unfold witness_scan in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Guard:eval s(fst YmS)=Some(ValWord(n2w 1))).
{ change(eval s(Cmp asm.NotEqual(Var Local go_key)(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn[eval];rewrite Go;reflexivity. }
rewrite Guard in Run;cbn[ValWord]in Run.
assert(Yes:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by reflexivity.
rewrite Yes in Run.
destruct(clock s=?0)eqn:ClockZero;[discriminate Run|].
apply N.eqb_neq in ClockZero.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(snd YmS,dec_clock s))as[[exit|]u]eqn:Body.
- pose proof(YcFU _ _ _ Body)as Ordinary.
destruct exit;try contradiction;discriminate Run.
- destruct(YlOW(dec_clock s)u db arr end_db n lo hi fp
(YlOT _ _ _ _ _ _ _ _ Build)Body)as[Next|Finished].
+ pose proof(evaluate_clock _ _ _ _ Body)as Used.
cbn[dec_clock set_clock clock]in Used.
exact(IH(clock u)ltac:(lia)u t eq_refl Next Run).
+ destruct Finished as(hp & sp & ks & more & root & Arena & Ord & Forest & Sep & Stop & R & Live).
change(evaluate(witness_scan,u)=(None,t))in Run.
rewrite(YcCu u Stop)in Run;injection Run as <-.
exists hp,sp,ks,more,root;exact(conj Arena(conj Ord(conj Forest(conj Sep(conj Stop(conj R Live)))))).
Qed.
End QbNk.

Module QbI8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbNk Qaix QcE QaHN Q8D Qay1 Qaw Qae Q51 Qfx QbaJ QaML QaDh Qa32 QwB Qnk QT QU Qad QQ Qex QaY QaC QiZ QaFN QaX.

Open Scope N_scope.
Local Opaque evaluate.

Definition Yc6J {F}(s:state 64 F)program(initial fp:word 64)lo hi:Prop:=
forall ret t,evaluate(program,s)=(Some(panSem.Return ret),t) ->
exists hp sp kinds live root,
ret=ValWord root /\YaL t hp fp sp /\YbK hp fp sp /\
YnC t hp lo hi kinds live /\YLV 0(w2n initial)kinds live /\Ygq live root.

Local Lemma YlPB {F} p(s:state 64 F)initial fp lo hi:
after_declarations s p(fun u=>Yc6J u(drop_declarations p)initial fp lo hi) ->
Yc6J s p initial fp lo hi.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations].
intros H ret t Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(arg & u & V & Eval & ->).
exact(IH p _(H _ V)ret u Eval).
Qed.

Theorem YkRV {F}(s:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
YvW s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
Ya s(strlit "db")db ->
Ya s(strlit "p")input ->Ya s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
Yc6J s(Yh guestFn__decode_witness_node_body)hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap.
apply YlPB.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with
(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold Yc6J.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp PV curn NV mode[= <-]slot[= <-]go[= <-].
cbn[eval set_var set_locals locals]in PV,NV.
rewrite !FLOOKUP_UPDATE,P in PV;injection PV as <-.
rewrite !FLOOKUP_UPDATE,N in NV;injection NV as <-.
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set(entry:=st)end.
assert(T:Ya entry YbF(n2w 0)).
{ unfold entry,Ya,YbF;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mode:Ya entry Yhp(n2w 1)).
{ unfold entry,Ya,Yhp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Build:YcFM entry db arr hp n lo hi fp).
{ exists hp,sp,(n2w 0),[],1,(fun _=>hashed_block),(fun _=>False).
constructor.
- exact M.
- exact Arena.
- exact Order.
- exact T.
- exact Mode.
- reflexivity.
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact DB.
- reflexivity.
- split.
+ split;[intros node[]|intros a b[]].
+ split;[intros node[]|intros node off[]].
- exact Logic.I.
- exact Logic.I.
- apply(Ya7v s entry db arr n lo hi hp
(YgHt s db arr n lo hi hp Db(proj1 Arena)Extent));reflexivity.
- intros node[].
- reflexivity.
- exact Cap.
- right;left;split;[reflexivity|exists input,size].
unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
exact(conj eq_refl(conj eq_refl(conj Low High))). }
intros ret t Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:Loop.
- injection Run as Eq _;subst res.
assert(Rank:YW2 entry(Ynk(w2n sp-w2n fp)[]1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold YEq;split;[exact M|split;[exact Arena|split;[exact Order|]]].
split;[exact T|split;[exact Mode|split;[reflexivity|split;[exact Logic.I|right;right;reflexivity]]]]. }
assert(Frame:Yb4U entry fp)by(exists hp,sp;split;assumption).
destruct(witness_scan_frame _ entry fp Rank Frame _ _ Loop Logic.I)as(Bad & _);discriminate Bad.
- destruct(YkR2 entry u db arr hp n lo hi fp Build Loop)
as(next & scratch & kinds & live & root & Pointers & ArenaOrder & Forest & Sep & _ & Result & Live).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Result in Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run].
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Pointers(conj ArenaOrder(conj Forest(conj Sep Live))))).
Qed.
End QbI8.

Module QcqC.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbI8 Qi3 QaHO Qaw Qae QbaJ QaML QbhD QaZK QaDh Qad QcE Qay1 QaX QaY QU QT QN QQ Qbd QZ QaC Qav Qak QbvJ Qnk Qat.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma returning_cleanup_arguments {F} dst f args eid key cleanup cleanup_args tail(s t:state 64 F)out:
evaluate(Seq(panLang.Call(Some(Some(Local,dst),Some(eid,(key,YaxY eid key cleanup cleanup_args))))f args)tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z,
extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate Run.
- destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);[|discriminate Run].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate Run.
destruct(_ && _)%bool;[|discriminate Run].
lazymatch type of Run with context[evaluate(YaxY _ _ _ _,?entry)]=>set(handler:=entry)in * end.
destruct(evaluate(YaxY _ _ _ _,handler))as[[r|]u]eqn:H;[injection Run as -> ->|].
all:exfalso;eapply YcyC;[exact H|exact Logic.I].
Qed.

Local Lemma witness_database_same_frame {F}(s t:state 64 F)hp db arr n lo hi:
Yo s hp ->w2n hp<=w2n Yy ->w2n arr+16*n<=w2n hp ->
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YvW s db arr n lo hi ->YvW t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(Ya6Z s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(YaAO s t arr hp n lo hi Fits
(proj2(YaI0 s db arr n lo hi Db))
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.

Theorem YjJ2 {F}(s:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
YvW s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
Ya s(strlit "db")db ->
Ya s(strlit "p")input ->Ya s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
Yc6J s(Yh guestFn__decode_witness_node_mpt)hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap ret t Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd & z & _ & Tail & ->).
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)
as(args & pc & ls & shape & value & mid & Args & Look & Call & Finish).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,DB,P,N in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "_decode_witness_node_body")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[set_var set_locals code]in Look;rewrite(proj1 M),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Dbc:YvW callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent);
try reflexivity;exact Db. }
assert(W:Ya callee(strlit "db")db /\Ya callee(strlit "p")input /\Ya callee(strlit "n")size).
{ unfold callee,Ya;cbn[set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(YkRV callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent
(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap value mid Call)
as(next & scratch & kinds & live & root & -> & Ptrs & Ord & Forest & Sep & In).
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in * end.
assert(Ret:Ya returning(strlit "nd")root)
by(unfold returning,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yak5 returning z(strlit "nd")root ret Ret Finish)as(-> & ->).
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Ptrs(conj Ord(conj Forest(conj Sep In))))).
Qed.

Theorem YkR3 {F}(s t:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
YvW s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
Ya s(strlit "db")db ->
Ya s(strlit "p")input ->Ya s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return ret),t) ->
exists next kinds live root,
ret=ValWord root /\YaL t next fp sp /\YbK next fp sp /\
YnC t next lo hi kinds live /\YLV 0(w2n hp)kinds live /\Ygq live root.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & mark & z & u & [= <-] & Look & Call & Rest & ->).
rewrite(proj1 M)in Look.
destruct(mark_result pc ls rt s z sp mark Look(proj2(proj2 Arena))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e & y & _ & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd & exit & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)
as(vs & block & bindings & shape & item & parsed & Args & Lookup & Parse & After).
assert(A:extra.OPT_MMAP(eval start)
[Var Local(strlit "db");Var Local(strlit "p");Var Local(strlit "n");Var Local(strlit "mark")]=
Some[ValWord db;ValWord input;ValWord size;ValWord sp]).
{ unfold start;cbn[extra.OPT_MMAP eval set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,DB,P,N;reflexivity. }
rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],
(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Parse with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Dbc:YvW callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent);
try reflexivity;exact Db. }
assert(W:Ya callee(strlit "db")db /\Ya callee(strlit "p")input /\Ya callee(strlit "n")size).
{ unfold callee,Ya;cbn[set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(YjJ2 callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent
(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap item parsed Parse)
as(next & scratch & kinds & live & root & -> & Ptrs & Ord & Forest & Sep & In).
assert(NoReturn:forall(a b:state 64 F)w,
evaluate(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "mark")],a)<>
(Some(panSem.Return w),b)).
{ intros a b w H.
destruct(YbI _ _ _ _ _ H Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _).
discriminate Bad. }
destruct(Ydl _ _ _ _ _ NoReturn After)as(released & Rel & Finish).
destruct(YbI _ _ _ _ _ Rel Logic.I)
as(args' & pc' & ls' & rt' & value & done0 & Args' & Look' & Ran & _ & ->).
set(before:=set_var(strlit "nd")(ValWord root)(set_locals(locals start)parsed))in *.
assert(Mark:Ya before(strlit "mark")sp).
{ unfold before,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval before)[Var Local(strlit "mark")]=Some args')in Args'.
cbn[extra.OPT_MMAP eval]in Args';rewrite Mark in Args';injection Args' as <-.
unfold before in Look';cbn[set_var set_locals code]in Look'.
rewrite(proj1(YP _ _ _ _ Parse M))in Look'.
destruct(Yas6 _ _ _ _ _ _ _ Look' Ran)as[G Mem].
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in * end.
assert(R:Ya returning(strlit "nd")root).
{ unfold returning,before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Yak5 returning exit(strlit "nd")root ret R Finish)as(-> & ->).
exists next,kinds,live,root;split;[reflexivity|split;[|split]].
- change(YaL done0 next fp sp).
destruct Ptrs as(Hp & Fp & _);unfold YaL;rewrite G,!FLOOKUP_UPDATE;exact(conj Hp(conj Fp eq_refl)).
- destruct Ord as(Base & Limit & _ & _ & _ & Al & _).
destruct Order as(_ & _ & Floor & Between & High' & _ & Fp & Sp).
exact(conj Base(conj Limit(conj Floor(conj Between(conj High'(conj Al(conj Fp Sp))))))).
- split;[|exact(conj Sep In)].
change(YnC done0 next lo hi kinds live);unfold YnC in *.
rewrite Mem;exact Forest.
Qed.
End QcqC.

Module QcDg.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb13 Qay1 QbWA QaHO Qfx Qaw Qae QZ QaJ QaF Qad QaX Qat QU QT QN QaY QaC Qbd QaB Qbs QJ Qac QnG Qdl Qbc QwB Qnk QaGS QaL QaS QbmW.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition root_hash_copy:prog 64:=
Call(Some(None,None))(strlit "memcpy")
[Var Local(strlit "h");Var Local(strlit "root_hash");Const(n2w 32)].

Local Definition root_hash_bind:prog 64:=
DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]
(Seq root_hash_copy
(Store(increment(strlit "nd")(n2w 24))(Var Local(strlit "h")))).

Local Definition root_hash_guard:exp 64:=
Cmp NotEqual(Var Local(strlit "nd"))(Const(n2w 0)).

Local Lemma witness_suffix_shape:
YcdZ=Seq(If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))).
Proof. reflexivity. Qed.

Local Lemma witness_hash_copy_frame {F}(s t:state 64 F)dst src:
code s=Yi ->Ya s(strlit "h")dst ->Ya s(strlit "root_hash")src ->
w2n dst+32<=dimword 64 ->evaluate(root_hash_copy,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\YdA s t(w2n dst)32.
Proof.
intros C D H Space Run.
destruct(YcW s t None _ _ Run)as(b & ls & rt & rv & z & (args & A & L & _) & Call & Frame & Locals).
cbn[extra.OPT_MMAP eval]in A;rewrite D,H in A;injection A as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Destination:Ya callee(strlit "dst")dst).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "dst")=Some(ValWord dst)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Count:Ya callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:32+32<dimword 64)by(change(64<18446744073709551616);lia).
pose proof(YVH callee z dst 32 rv Destination Count Fits Space Call)as Keep.
split;[exact Locals|split].
- change(globals(Yl t)=globals(Yl callee));rewrite Frame.
exact(YMn callee z _ C Call).
- intros a Away;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Keep a Away).
Qed.

Theorem YgW3 {F}(s t:state 64 F) (hp node hash:word 64)lo hi kinds live ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "nd")node ->Ya s(strlit "root_hash")hash ->
Ygq live node ->YnC s hp lo hi kinds live ->
evaluate(YcdZ,s)=(Some(panSem.Return ret),t) ->
ret=ValWord node /\YnC t hp lo hi kinds live /\YaG(w2n hp)(globals t).
Proof.
intros C Hp Limit Nd Hash Live Forest Run.
rewrite witness_suffix_shape in Run.
destruct(YaB(If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd")))s t ret eq_refl Run)as(u & Cache & Return).
assert(G:eval s root_hash_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1))).
{ unfold root_hash_guard;cbn[eval];rewrite Nd;cbn[ValWord word_cmp].
destruct(bool_decide(node=n2w 0));reflexivity. }
destruct(bool_decide(node=n2w 0))eqn:IsZero.
- rewrite Yn1 in Cache by exact G.
rewrite(evaluate_eqn Skip)in Cache;injection Cache as <-.
destruct(Yak5 s t(strlit "nd")node ret Nd Return)as(-> & ->).
split;[reflexivity|split;[exact Forest|exists hp;exact(conj Hp(conj(N.le_refl _)Limit))]].
- rewrite Yrz in Cache by exact G.
assert(In:live node).
{ destruct Live as[Eq|In];[|exact In].
apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(Yhj _ _ _ _ _ _ _ Cache)as(args & b & ls & rt & v & z & finish & A & L & Alloc & Tail & ->).
injection A as <-.
unfold lookup_code in L;rewrite C,Yet in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Bytes:Ya callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YdK callee z(n2w 32)v C Bytes Alloc)as(allocated & Old & Room & Top & -> & Mem & Global).
change(Yo s allocated)in Old;unfold Yo in Old,Hp;rewrite Hp in Old;injection Old as Eq;subst allocated.
specialize(Room Limit);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt(Yaa hp(n2w 32)))as WordLimit.
set(entry:=set_var(strlit "h")(ValWord hp)(set_locals(locals s)z))in Tail.
assert(H:Ya entry(strlit "h")hp)by apply YaS.
assert(Hs:Ya entry(strlit "root_hash")hash)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hash).
assert(Node:Ya entry(strlit "nd")node)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Cs:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
destruct(Ya3 _ _ _ _ Tail)as(copied & Copy & Put).
destruct(witness_hash_copy_frame entry copied hp hash Cs H Hs ltac:(lia)Copy)as(Loc & CopyG & Keep).
assert(Nc:Ya copied(strlit "nd")node)by(unfold Ya;rewrite Loc;exact Node).
assert(Who:Ya copied(strlit "h")hp)by(unfold Ya;rewrite Loc;exact H).
destruct(YbE copied finish _(Var Local(strlit "h"))_ hp
(Ybc copied _ _(n2w 24)Nc)Who Put)as(_ & _ & Write).
destruct(Ybi _ _ _ _ Put)as(Same & StoreG).
assert(Ret:Ya(YcP s finish(strlit "h"))(strlit "nd")node).
{ apply YcI;[discriminate|unfold Ya;rewrite Same;exact Nc]. }
destruct(Yak5 _ t(strlit "nd")node ret Ret Return)as(-> & ->).
destruct Forest as(Layout & Graph & Values).
assert(OldHeap:forall a,w2n a+8<=w2n hp ->memory copied a=memory s a).
{ intros a Below;rewrite Keep;[change(memory z a=memory s a);rewrite Mem;reflexivity|now left]. }
split;[reflexivity|split].
+ split;[exact Layout|].
exact(Yd5P(memory copied)(memory finish)(w2n hp)kinds live node 24 lo hi
Layout ltac:(pose proof(w2n_lt hp);lia)In
ltac:(destruct(kinds node);cbn[Yde];lia)(or_intror(or_intror eq_refl))
(Yaxs _ _ hp _ _ Layout Graph OldHeap)
(Yaxt _ _ hp lo hi _ _ Layout Values OldHeap)Write).
+ exists(Yaa hp(n2w 32));split;[|lia].
change(Yo finish(Yaa hp(n2w 32))).
unfold Yo;rewrite StoreG,CopyG.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 32)))).
rewrite Global,FLOOKUP_UPDATE;reflexivity.
Qed.
End QcDg.

Module QbI9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qb13 QcqC QcDg Qaw Qae QaZK QaML Qcqz QsL Qay1 QwB Qnk QaGS QaL QaDh QQ QT QU QaS QbhC Qad.

Open Scope N_scope.

Theorem YfMO {F}(s t:state 64 F)
(hp fp sp db hash arr:word 64)n lo hi ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
YvW s db arr n lo hi ->w2n arr+16*n<=w2n hp ->hi<=w2n hp ->
Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->
evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->
exists bound kinds live root,ret=ValWord root /\YaG(w2n bound)(globals t) /\
YnC t bound lo hi kinds live /\YLV 0(w2n hp)kinds live /\Ygq live root.
Proof.
intros M Arena Order Db Extent Cap D Hash Run.
destruct(decide(ret=ValWord(n2w 0)))as[->|Nonzero].
- exists hp,(fun _=>hashed_block),(fun _=>False),(n2w 0).
split;[reflexivity|split;[exact(YaYr s t hp fp sp _ M Arena Order Run)|]].
split;[|split;[intros node[]|now left]].
split;[split;[intros node[]|intros a b[]]|split;[intros node[]|intros node off[]]].
- destruct(YgWp s t db hash arr n lo hi ret
(proj1 M)D Hash(YaI0 s db arr n lo hi Db)Run Nonzero)
as(en & decoded & p & length & child & post & closed & _ & DbWord & P & N & Low & High & Decode &
Frame & Nd & H & C & Mem & G & Tail & Memory & GlobalEnd).
pose proof(Frame hp fp sp M Arena Order)as Entry.
assert(Dbc:YvW en db arr n lo hi).
{ exact(Ye2q s en hp fp sp db arr n lo hi
(proj1 Arena)(proj1(proj2 Order))Extent Db Entry). }
destruct Entry as(Map & Ord & Pointers & _ & _).
destruct(YkR3 en decoded hp fp sp db arr p length n lo hi child
Map Pointers Ord Dbc Extent DbWord P N Low High Cap Decode)
as(next & kinds & live & root & -> & Ptrs & O & Forest & Sep & In).
assert(Heap:Yo post next)by(unfold Yo;rewrite G;exact(proj1 Ptrs)).
assert(AtPost:YnC post next lo hi kinds live)by(unfold YnC;rewrite Mem;exact Forest).
destruct(YgW3 post closed next root hash lo hi kinds live ret
C Heap(proj1(proj2 O))Nd H In AtPost Tail)as(-> & End & Alloc).
exists next,kinds,live,root;split;[reflexivity|split;[rewrite GlobalEnd;exact Alloc|]].
split;[|exact(conj Sep In)].
unfold YnC;rewrite Memory;exact End.
Qed.
End QbI9.

Module QaU5.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qay1 Qnk QaDh QbNi QaS Qad QZ.

Open Scope N_scope.

Definition Y1N {F}(s:state 64 F)(ws:word 64)lo hi:Prop:=
exists bound kinds live child,
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
memory s(ws+n2w 24)%w=panSem.Word child /\
YaG(N.max(w2n ws+40)(w2n bound))(globals s) /\
YnC s bound lo hi kinds live /\
YLV 0(w2n ws+40)kinds live /\
Ygq live child.

Lemma Yb7m {F}(s t:state 64 F)(ws hp:word 64)lo hi:
Y1N s ws lo hi ->Yo s hp ->
YaG(w2n hp)(globals t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Y1N t ws lo hi.
Proof.
intros(bound & kinds & live & child & Ws & Root & Alloc & Forest & Sep & In)
Heap(stop & Stop & NoShrink & Ceiling)Key Keep.
destruct Alloc as(base & Base & Space & _).
unfold Yo in Heap;rewrite Heap in Base;injection Base as <-.
exists bound,kinds,live,child;rewrite Key;split;[exact Ws|split].
- rewrite Keep;[exact Root| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exists stop;split;[exact Stop|lia]|split;[|exact(conj Sep In)]].
apply(YeSQ s t bound(w2n ws+40)lo hi kinds live Forest Sep).
intros a Above Below;apply Keep;lia.
Qed.
End QaU5.

Module QaAf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaU5 QaS Qad.

Open Scope N_scope.

Definition YFu {F}(s:state 64 F)(ws hp:word 64)lo hi:Prop:=
forall t:state 64 F,YaG(w2n hp)(globals t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Y1N t ws lo hi.




Lemma Yaou {F}(s t:state 64 F)(ws hp:word 64)lo hi:
YFu s ws hp lo hi ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YFu t ws hp lo hi.
Proof.
intros Forest Key Keep u Alloc UKey UKeep.
apply(Forest u Alloc(eq_trans UKey Key)).
intros a Lo Hi;rewrite UKeep,Keep by assumption;reflexivity.
Qed.
End QaAf.

Module QatJ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaAf QaU5 QbNi Qay1 Qnk QaDh QaS Qad QZ.

Open Scope N_scope.

Definition Yul {F}(s:state 64 F)ws bs lo hi:Prop:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
YaG(w2n bs)(globals s) /\
YFu s ws bs lo hi /\hi<=w2n ws.

Theorem YgHs {F}(s:state 64 F)ws bs bound kinds live child lo hi:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
YaG(w2n bs)(globals s) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
memory s(ws+n2w 24)%w=panSem.Word child ->
N.max(w2n ws+40)(w2n bound)<=w2n bs ->
YnC s bound lo hi kinds live ->
YLV 0(w2n ws+40)kinds live ->
Ygq live child ->hi<=w2n ws ->
Yul s ws bs lo hi.
Proof.
intros Bs Backed Ws Cell Extent Forest Sep Live InputEnd.
split;[exact Bs|split;[exact Backed|split;[|exact InputEnd]]].
intros t(hp & Hp & Grow & Limit)Key Keep.
exists bound,kinds,live,child;rewrite Key;split;[exact Ws|split].
- rewrite Keep;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
- split;[exists hp;split;[exact Hp|lia]|split;[|exact(conj Sep Live)]].
apply(YeSQ s t bound(w2n ws+40)lo hi kinds live Forest Sep).
intros a Above Below;apply Keep;lia.
Qed.

Lemma YcgH {F}(s:state 64 F)ws bs lo hi:
Yul s ws bs lo hi ->Y1N s ws lo hi.
Proof. intros(_ & Alloc & Forest & _);exact(Forest s Alloc eq_refl(fun _ _ _=>eq_refl)). Qed.

Theorem Yaqi {F}(s t:state 64 F)ws bs hp lo hi:
Yul s ws bs lo hi ->Yo s hp ->
YaG(w2n hp)(globals t) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yul t ws bs lo hi.
Proof.
intros(Bs & (base & Base & Older & _) & Forest & InputEnd)Ptr(next & Next & Grow & Limit)Key Ws Keep.
unfold Yo in Ptr;rewrite Ptr in Base;injection Base as <-.
split;[now rewrite Key|split].
- exists next;split;[exact Next|lia].
- split;[|exact InputEnd].
apply(Yaou s t ws bs lo hi Forest Ws).
intros a Low High;apply Keep;lia.
Qed.
End QatJ.

Module QbWB.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaMJ QcX Qlm QaS QbY QEE QbD QU QaB QaJ Qgt Qef Qah QQ QN QT Qad QJ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma allocated_block_frontier {F}(s t:state 64 F)low ret:
mapped s ->YaG low(globals s) ->
evaluate(YMT,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs /\
YaG(w2n bs)(globals t).
Proof.
intros M(bs & Heap & Low & Ceiling)Run.
destruct(YaB(Yk2(strlit "bs")80)YAa
s t ret eq_refl Run)as(mid & Alloc & Fields).
destruct(Yr6 s mid(strlit "bs")80 bs(proj1 M)Heap Ceiling eq_refl Alloc)
as(_ & _ & _ & Globals).
pose proof(YP _ _ _ _ Alloc M)as Map.
exists bs;split;[|split;[exact Low|]].
2:exact(YabM s t YMT _ _ ltac:(vm_compute;reflexivity)M
(ex_intro _ bs(conj Heap(conj(N.le_refl _)Ceiling)))Run(or_intror(ex_intro _ ret eq_refl))).
rewrite(Yao _ _ block_state_unchanged_by_tables(YAa,mid)(proj1 Map)
ltac:(vm_compute;reflexivity)_ _ Fields).
change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs)).
rewrite Globals,FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YhrM {F}(s t:state 64 F)low ret:
mapped s ->YaG low(globals s) ->
evaluate(YbmR,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs /\
YaG(w2n bs)(globals t).
Proof.
intros M Floor Run.
rewrite witness_cache_initializer_shape in Run.
destruct(YaB(Store(YUA(strlit "ws")(n2w 24))(Var Local(strlit "root")))
YcdW s t ret eq_refl Run)as(cache & Install & Cache).
destruct(Ybi _ _ _ _ Install)as(_ & RootGlobals).
pose proof(YP _ _ _ _ Install M)as MapCache.
destruct(Yry _ _ _ _ _ _ _ _ _ _(reached_root _ cache)Cache)
as(args & body & ls & shape & val & z & last & _ & Lookup & _ & Call & Scalar & _ & Tail & ->).
destruct(Ye4 val Scalar)as(tab & ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 MapCache),Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
set(continued:=set_var(strlit "t")(ValWord tab)(set_locals(locals cache)z))in Tail.
assert(Alloc:YaG low(globals continued)).
{ exact(YabM callee z(Yh guestFn_htab_new)_ low
eq_refl MapCache ltac:(change(YaG low(globals cache));now rewrite RootGlobals)
Call(or_intror(ex_intro _ _ eq_refl))). }
destruct(YaB YcUC YMT continued last ret eq_refl Tail)
as(block & Store & RunBlock).
destruct(Ybi _ _ _ _ Store)as(_ & CacheGlobals).
assert(Mb:mapped block)by exact(YP _ _ _ _ Store(YP _ _ _ _ Call MapCache)).
exact(allocated_block_frontier block last low ret Mb ltac:(rewrite CacheGlobals;exact Alloc)RunBlock).
Qed.
End QbWB.

Module Qb15.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbRV Qmd QbI9 QbRU QaMJ Qbjp QbhC QaS QaML Qaw Qae Qad QT QU QQ QwB Qnk Qay1 QaDh Qah QatJ QbWB QZ.

Open Scope N_scope.

Theorem Ylka {F}(s t:state 64 F)
(ws fp sp db hash descriptors:word 64)n lo hi ret:
mapped s ->YaL s ws fp sp ->YbK ws fp sp ->
YvW s db descriptors n lo hi ->
w2n descriptors+16*n<=w2n ws ->hi<=w2n ws ->
Ya s(strlit "nodedb")db ->Ya s(strlit "state_root")hash ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs,Yul t ws bs lo hi /\memory t ws=panSem.Word db.
Proof.
intros M Arena Order Db Extent Cap DbWord Hash Run.
destruct(Yfap s t ws db hash descriptors n lo hi ret
M(proj1 Arena)(proj1(proj2 Order))Extent DbWord Hash Db Run)
as(en & decoded & value & post & closed & _ & DB & H & Owned & Decode & Map & Frame &
Room & Ws & DbCell & LocalRoot & MapPost & Mem & G & Finish & FinalMem & FinalG).
set(base:=Yaa ws(n2w 40))in *.
destruct(Frame fp sp Arena Order)as(Old & Ord).
destruct(YfMO en decoded base fp sp db hash descriptors n lo hi value
Map Old Ord Owned ltac:(lia)ltac:(lia)DB H Decode)
as(bound & kinds & live & root & -> & Alloc & Forest & Sep & In).
assert(W:YaG(w2n ws+40)(globals post)).
{ rewrite G.
destruct(YaYr en decoded base fp sp _ Map Old Ord Decode)as(top & Ptr & Grow & Limit).
exists top;split;[exact Ptr|lia]. }
assert(A:YaG(w2n bound)(globals post))by(rewrite G;exact Alloc).
assert(Post:Ya post(strlit "root")root)by exact LocalRoot.
assert(Where:FLOOKUP(globals post)(strlit "ws")=Some(ValWord ws)).
{ rewrite G;destruct decoder_keeps_ws as(Closed & Check).
rewrite(Yao _ _ Closed(Yh guestFn_decode_witness_to_mpt,en)
(proj1 Map)Check _ _ Decode);exact Ws. }
assert(Graph:YnC post bound lo hi kinds live)by(unfold YnC;rewrite Mem;exact Forest).
destruct(YhrN post closed bound ws root(w2n base)lo hi kinds live ret
MapPost A W Where Post Room Graph Sep Finish)as(Stored & FinalForest & Keeps).
assert(Floor:YaG(N.max(w2n ws+40)(w2n bound))(globals post)).
{ destruct W as(h & Heap & WH & Limit);destruct A as(h' & OldHeap & Bound & _).
rewrite Heap in OldHeap;injection OldHeap as <-.
exists h;split;[exact Heap|lia]. }
destruct(YhrM post closed _ ret MapPost Floor Finish)
as(bs & Bs & Older & Backed).
assert(DbCellFinal:memory t ws=panSem.Word db).
{ assert(Apart:forall off,0<off<40 ->ws<>(ws+n2w off)%w).
{ intros off SeparatedRanges E;apply(f_equal w2n)in E.
rewrite Yq in E by(pose proof(w2n_lt base);lia);lia. }
assert(BackedWs:YaG(w2n ws+8)(globals post)).
{ destruct W as(front & HeapFront & Fit & CapTop);exists front;split;[exact HeapFront|lia]. }
assert(NonNull:ws<>(n2w 0+n2w 24)%w).
{ intro E;apply(f_equal w2n)in E;change(w2n ws=24)in E.
pose proof(proj1 Order)as Base;change(2701131776<=w2n ws)in Base;lia. }
rewrite FinalMem,(Keeps ws BackedWs(Apart 24 ltac:(lia))(Apart 32 ltac:(lia))),Mem.
rewrite(Ycwy en decoded base fp sp(ValWord root)ws Map Old Ord Decode
ltac:(lia)NonNull);exact DbCell. }
exists bs;split;[|exact DbCellFinal].
apply(YgHs t ws bs bound kinds live root lo hi).
- rewrite FinalG;exact Bs.
- rewrite FinalG;exact Backed.
- rewrite FinalG.
rewrite(Yao(strlit "ws")_ world_state_unchanged_by_tables
(YbmR,post)(proj1 MapPost)ltac:(vm_compute;reflexivity)_ _ Finish);exact Where.
- rewrite FinalMem;exact Stored.
- exact Older.
- unfold YnC;rewrite FinalMem;exact FinalForest.
- intros node Live;destruct(Sep node Live)as[Prev|Next];[now left|right;lia].
- exact In.
- exact Cap.
Qed.
End Qb15.

Module QcDh.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRV QaML QaZK Qfj Qab Qad Qae QQ QN QT QU Qbd QaY QZ Qc2 QaJ QbN Qat Qag QcJ QJ Qav Qa0 Qb13 QPi QrR Qc0 Qaa Qb15 QaS Qaw Qnk Qay1 QwB QaDh QatJ.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.

Theorem Ye11 {F}(s t:state 64 F)
(hp db descriptors:word 64)n lo hi:
mapped s ->Y7 s ->Yo s hp ->w2n hp<=w2n Yy ->hi<=w2n hp ->
w2n descriptors+16*n<=w2n hp ->Ya s(strlit "nodedb")db ->
YvW s db descriptors n lo hi ->
evaluate(discard "state_init"YH4,s)=(None,t) ->
exists en last hash root,
reached(discard "state_init"YH4)s witness_root_body en /\
code en=Yi /\Ya en(strlit "db")db /\Ya en(strlit "root_hash")hash /\
YvW en db descriptors n lo hi /\
evaluate(witness_root_body,en)=(Some(panSem.Return root),last) /\
exists bs,Yul t hp bs lo hi /\memory t hp=panSem.Word db.
Proof.
intros M(base & fp & sp & Arena & Ord)Hp Top Hi Descs Db Owner Run.
assert(base=hp)by(pose proof(proj1 Arena)as H;rewrite Hp in H;now injection H).
subst base.
destruct(YbI _ _ _ _ _ Run Logic.I)
as(args & pc & ls & rt & val & u & Args & Look & Call & _ & ->).
pose proof Args as ActualArgs.
cbn[YH4 extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "nodedb")))with(FLOOKUP(locals s)(strlit "nodedb"))in Args.
change(eval s(Var Local(strlit "codedb")))with(FLOOKUP(locals s)(strlit "codedb"))in Args.
rewrite Db in Args;cbn[option.OPTION_BIND]in Args.
destruct(eval s(YkL(strlit "parent")32))as[h|]eqn:H in Args;[|discriminate Args].
destruct(Yhm _ _ _ H)as(hash & ->).
destruct(FLOOKUP(locals s)(strlit "codedb"))as[c|]eqn:C in Args;[|discriminate Args].
injection Args as <-.
pose proof Look as EntryLook.
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some
([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yfap entry u hp db hash descriptors n lo hi val
M Hp Top Descs eq_refl eq_refl Owner Call)as(en & last & root & post & closed & At & D & Hash & Owned & Decode & _).
assert(First:reached(discard "state_init"YH4)s(Yh guestFn_state_init)entry).
{ eapply reached_child;[apply reached_root|eapply called_run].
exists[ValWord db;ValWord hash;c];split.
- exact ActualArgs.
- split;[exact EntryLook|exact(YkY _ _ _ _ Run)]. }
assert(Visit:reached(discard "state_init"YH4)s witness_root_body en)
by(exact(Yn _ _ _ _ _ _ First At)).
exists en,last,hash,root.
split;[exact Visit|split;[exact(proj1(path_mapped _ _ _ _ M Visit))|]].
split;[exact D|split;[exact Hash|split;[exact Owned|split;[exact Decode|]]]].
destruct(Ylka entry u hp fp sp db hash descriptors n lo hi val
M Arena Ord Owner Descs Hi eq_refl eq_refl Call)as(bs & Forest & Pointer).
exists bs;exact(conj Forest Pointer).
Qed.
End QcDh.

Module QboW.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QaML QbhD QaS Qad.

Open Scope N_scope.

Definition Ya7u {F}(s:state 64 F)
(floor db arr:word 64)(low count lo hi:N):Prop:=
forall t:state 64 F,
YaG(w2n floor)(globals t) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,low<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->
YvW t db arr count lo hi.

Theorem Yki5 {F}(s:state 64 F)floor db arr low count lo hi:
Yo s floor ->low<=w2n db ->
(0<count ->low<=w2n arr) ->w2n arr+16*count<=w2n floor ->
YvW s db arr count lo hi ->
Ya7u s floor db arr low count lo hi.
Proof.
intros Heap TableBase RowsBase RowsEnd Owner t Allocated Dom Endian Keep.
pose proof(YaI0 s db arr count lo hi Owner)as(_ & Rows).
refine(Ya6Z s t db arr count lo hi floor Owner Heap Allocated Dom Endian _ _).
- intros a Above Below;apply Keep;lia.
- destruct(N.eq_dec count 0)as[->|Positive];[intros i Below;lia|].
apply(YaAO s t arr floor count lo hi RowsEnd Rows).
specialize(RowsBase ltac:(lia));intros a Above Below;apply Keep;lia.
Qed.

Theorem YgHA {F}(s t:state 64 F)floor db arr low count lo hi:
Ya7u s floor db arr low count lo hi ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,low<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->
Ya7u t floor db arr low count lo hi.
Proof.
intros Registry Dom Byte Keep u Alloc EqDom EqByte Words.
refine(Registry u Alloc(eq_trans EqDom Dom)(eq_trans EqByte Byte)_).
intros a Low High;rewrite Words,Keep by assumption;reflexivity.
Qed.
End QboW.

Module QcU2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qmd QBC QaML QboW Qaw Qae QaS Qad QQ QN QT Qav Qam Qa0 Qfj.

Open Scope N_scope.

Lemma Ylj7 {F}(s t:state 64 F)hp ret:
mapped s ->Y7 s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
YaG(w2n hp)(globals t) /\memaddrs t=memaddrs s /\be t=be s /\
forall a,sourceBase<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Map Arena Heap Limit Run.
assert(Allocated:YaG(w2n hp)(globals s)).
{ exists hp;split;[exact Heap|lia]. }
destruct(YhaH s t(w2n hp)ret Map Arena Allocated Run)as(_ & Backed).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Keep:forall a,sourceBase<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low Fit;refine(YhaJ s t a ret Map Arena Low _ Run).
exists hp;split;[exact Heap|lia]. }
exact(conj Backed(conj Domain(conj Byte Keep))).
Qed.




Local Opaque evaluate Yi.

Theorem YgWd {F}(s t:state 64 F)
hp db arr low n lo hi:
mapped s ->Y7 s ->Yo s hp ->w2n hp<=w2n Yy ->
sourceBase<=low ->low<=w2n db ->(0<n ->low<=w2n arr) ->w2n arr+16*n<=w2n hp ->
YvW s db arr n lo hi ->
evaluate(discard "state_init"YH4,s)=(None,t) ->
YvW t db arr n lo hi /\Ya7u t hp db arr low n lo hi.
Proof.
intros Map Arena Heap Limit Base DbLow RowsLow RowsEnd Owner Run.
destruct(YbI _ _ _ _ _ Run Logic.I)
as(args & body & ls & sh & ret & u & Args & Lookup & Call & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some
([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock s))in Call.
destruct(Ylj7 entry u hp ret Map Arena Heap Limit Call)
as(Backed & Domain & Byte & Keep).
pose proof(Yki5 s hp db arr low n lo hi Heap DbLow RowsLow RowsEnd Owner)as Registry.
assert(Scoped:forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory s a)
by(intros a Above Below;apply Keep;lia).
change(YvW u db arr n lo hi /\Ya7u u hp db arr low n lo hi).
exact(conj(Registry u Backed Domain Byte Scoped)
(YgHA s u hp db arr low n lo hi Registry Domain Byte Scoped)).
Qed.
End QcU2.

Module Qb8B.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcDd QaML QcDe QcDh QcU2 QboW QfK QboU QbRS Qbk Qfj Qa6A QbM6 Qa6z QaZK QaS Qad Qaw Qae QQ QN QT QU Qbd QaY QZ Qc2 QY QcJ QbN QrR QJ Qa0 Qay1 Qnk QaDh QatJ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma witness_workspace_frontier {F}(s:state 64 F)low st pad out:
YtY s low st pad out ->
exists hp,Yo s hp /\sourceBase<=w2n hp<=w2n Yy /\low<=w2n hp /\w2n hp mod 8=0.
Proof.
intros((hp & fp & sp & (Hp & _) & Base & _ & _ & _ & _ & Al & _) & (q & Q & Floor & Top) & _).
rewrite Hp in Q;injection Q as <-.
apply aligned_iff in Al.
exists hp;exact(conj Hp(conj(conj Base Top)(conj Floor Al))).
Qed.

Theorem Ye60 {F}(s u:state 64 F)
(si descriptors st pad out:word 64)n m lo hi high p:
mapped s ->YtY s high st pad out ->Ya s(strlit "si")si ->
Yj s si 40=panSem.Word descriptors ->Yj s si 48=panSem.Word(n2w n) ->
Yj s si 64=panSem.Word(n2w m) ->n<1073741824 ->m<1073741824 ->
YFG s descriptors n lo hi ->sourceBase<=w2n si ->hi<=high ->w2n descriptors+16*n<=high ->
(0<n ->w2n si+96<=w2n descriptors) ->
aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->
reached(Ybdx(strlit "nodedb"))s p u ->Yd6 p=true ->
exists tab z finish en last hash root,
evaluate(discard "state_init"YH4,z)=(None,finish) /\
reached YaFi finish p u /\code finish=Yi /\
reached(discard "state_init"YH4)z(Yh guestFn_decode_witness_to_mpt)en /\
code en=Yi /\Ya en(strlit "db")tab /\Ya en(strlit "root_hash")hash /\
YvW en tab descriptors n lo hi /\
evaluate(Yh guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return root),last) /\
exists ws bs,Yul finish ws bs lo hi /\memory finish ws=panSem.Word tab /\
YvW finish tab descriptors n lo hi /\ w2n descriptors+16*n<=w2n ws /\
sourceBase<=w2n tab /\(0<n ->sourceBase<=w2n descriptors) /\
Ya7u finish ws tab descriptors(w2n si)n lo hi.
Proof.
intros M W Si Ptr N Code SmallN SmallM Rows InputBase Hi Extent Older As Ap St Pad Out Size At Marker.
destruct(witness_workspace_frontier _ _ _ _ _ W)as(tab & Tab & TabRange & High & Al).
pose proof(proj2(proj2 W))as Scratch;destruct Scratch as(StG & PadG & OutG).
rewrite database_bindings_shape in At.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Marker At)
as(pc & ls & rt & val & t & Entry & Run & R1).
destruct(Ye1E s t si descriptors tab st pad out 40 n lo hi pc ls rt val
M Si Ptr N SmallN ltac:(lia)Rows Tab TabRange Al StG PadG OutG As Ap
ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Entry Run)as(-> & Owner).
lazymatch type of R1 with reached _ ?v _ _=>set(b:=v)in * end.
destruct(YbFf s t si 40 n(w2n si)high st pad out(strlit "nodedb")
pc ls rt(ValWord tab)M W Si N SmallN As Ap St Pad Out Entry Run)
as(Mb & Wb & Frame & Locals).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Locals by discriminate;exact Si).
assert(Count:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Frame;[exact Code| |];rewrite Yq by(pose proof(w2n_lt tab);lia);lia. }
destruct(witness_workspace_frontier _ _ _ _ _ Wb)as(codebase & Base & CodeRange & CodeHigh & CodeAlign).
pose proof(proj2(proj2 Wb))as ScratchB;destruct ScratchB as(StB & PadB & OutB).
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Marker R1)
as(pc2 & ls2 & rt2 & codevalue & t2 & Entry2 & Run2 & R2).
pose proof(Yeir b t2 si tab descriptors codebase st pad out n m lo hi pc2 ls2 rt2
codevalue Mb Sib Base CodeRange CodeAlign Count SmallM StB PadB OutB As Ap
ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Owner Entry2 Run2)as Owner2.
lazymatch type of R2 with reached _ ?v _ _=>set(z:=v)in * end.
assert(Mz:mapped z)by exact(YP _ _ _ _ Run2 Mb).
pose proof(YdqG b t2 high st pad out _ pc2 ls2 rt2 codevalue(strlit "codedb")
Mb Wb Entry2 Run2)as Wz.
destruct(witness_workspace_frontier _ _ _ _ _ Wz)as(hp & Hp & HpRange & HpHigh & _).
assert(DbZ:Ya z(strlit "nodedb")tab).
{ apply Yav;[discriminate|].
unfold Ya;change(FLOOKUP(locals b)(strlit "nodedb")=Some(ValWord tab)).
apply YaS. }
rewrite state_setup_shape in R2.
destruct(YbP0(discard "state_init"YH4)YaFi z p u
eq_refl(proj1 Mz)eq_refl R2 Marker)as(finish & Init & Rest).
destruct(Ye11 z finish hp tab descriptors n lo hi Mz(proj1 Wz)Hp
(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(en & last & hash & root & Visit & C & Db & Hash & Owned & Decode & bs & Forest & Pointer).
exists tab,z,finish,en,last,hash,root.
split;[exact Init|split;[exact Rest|split]].
- exact(proj1(YP _ _ _ _ Init Mz)).
- split;[exact Visit|split;[exact C|split;[exact Db|split;[exact Hash|split;[exact Owned|split;[exact Decode|]]]]]].
assert(DbLow:sourceBase<=w2n tab)by exact(proj1 TabRange).
assert(RowsLow:0<n ->sourceBase<=w2n descriptors)by(intro Positive;specialize(Older Positive);lia).
assert(RowsFit:w2n descriptors+16*n<=w2n hp)by lia.
assert(SiTab:w2n si<=w2n tab)by lia.
assert(SiRows:0<n ->w2n si<=w2n descriptors)by(intro Positive;specialize(Older Positive);lia).
destruct(YgWd z finish hp tab descriptors(w2n si)n lo hi
Mz(proj1 Wz)Hp(proj2 HpRange)InputBase SiTab SiRows RowsFit Owner2 Init)as(Registry & Protect).
exists hp,bs;exact(conj Forest(conj Pointer(conj Registry(conj RowsFit(conj DbLow(conj RowsLow Protect)))))).
Qed.
End Qb8B.

Module Qa1N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QboR QiO Qah QaB.
Import QboS Qa6E Qa31 QboT Qbk Qdj QaPJ.
Import QbNg Qbv0 QbtC QbyO QboU Qbv1 Qfj Qba Qa6A QbI6 Qb8B QaML QboW Qay1 Qnk QaDh QatJ.
Theorem YjdX input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yec u ->
exists si pl fin key,Ya u(strlit "si")si /\Ya u(strlit "pl")pl /\memory u si=Word pl /\
w2n si+96<=w2n pl /\FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\YaG(w2n fin)(globals u) /\Y7B u pl fin /\
(exists lo ws bs,sourceBase<=lo /\Yul u ws bs lo(w2n si) /\
exists tab arr count,memory u ws=panSem.Word tab /\YvW u tab arr count lo(w2n si) /\
w2n arr+16*count<=w2n ws /\sourceBase<=w2n tab /\(0<count ->sourceBase<=w2n arr) /\
Ya7u u ws tab arr(w2n si)count lo(w2n si) /\
(forall digits,Yo(YcA start)digits ->w2n digits+640<=w2n si) /\
(forall hash,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si)).
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd6 Yec=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(YaIp HostMemory _ start _ u _ M Site Tail Mk)as(d & c & At & Run & Suffix).
destruct(Yg5F input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(YaRJ b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in *.
assert(W:YtY v(w2n fin)Yc3 Yc2 out)by(unfold YtY;change(YtY b(w2n fin)Yc3 Yc2 out);unfold YtY;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Ya9v v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(YaRI h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YF)by(vm_compute;discriminate || reflexivity);lia).
pose proof(YbAJ b db si arr fin count lo ltac:(lia)Extent Slots Rows)
as(Small & RowPtr & RowCount & RowData & RowOrder).
destruct(Ye60 db u si arr Yc3 Yc2 out
count m lo(w2n si) (w2n fin)Yec
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder
As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)
as(tab & z0 & finish & en & last0 & hash & decoded & _ & Route & Code & _ & _ & _ & _ & _ & _ &
ws & bs & Forest & Pointer & Registry & RegistryRange & RegistryLow & RowsLow & Protect).
pose proof(Yaln finish u Code Route)as Equal;subst finish.
destruct(YbkV db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(YaZ8 z u _ _ Mz Az Fz Rz Mk)as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(Yaln last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,key;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[exact Gap|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Fl|]]]]].
split.
- apply(Yay5 b u pl fin fin Desc(N.le_refl _));intros;apply Keep;lia.
- exists lo,ws,bs;split;[exact Lo|split;[exact Forest|]].
exists tab,arr,count.
assert(HashFit:forall hash,FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si).
{ intros YEy Binding.
change(FLOOKUP(globals(YcA(set_clock k s0)))(strlit "mpt_hash_scratch")=Some(ValWord YEy))in Binding.
rewrite OutStart in Binding;injection Binding as <-;exact OutRoom. }
exact(conj Pointer(conj Registry(conj RegistryRange(conj RegistryLow(conj RowsLow(conj Protect(conj DigitFit HashFit))))))).
Qed.

Theorem YeAX input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yec u ->
exists si pl fin key,Ya u(strlit "si")si /\Ya u(strlit "pl")pl /\memory u si=Word pl /\
w2n si+96<=w2n pl /\FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\YaG(w2n fin)(globals u) /\Y7B u pl fin /\
(exists lo ws bs,sourceBase<=lo /\Yul u ws bs lo(w2n si)).
Proof.
intros D start At.
destruct(YjdX input ctxt s0 k u D At)
as(si & pl & fin & key & Si & Pl & Obj & Span & Key & Front & Room & Alloc & Desc & lo & ws & bs & Base & Forest & Registry).
exists si,pl,fin,key;repeat first[assumption|split].
exists lo,ws,bs;exact(conj Base Forest).
Qed.

Import QeF.
Definition YjcH {F}(s:state 64 F)pl hp:=w2n pl+136<=w2n hp /\exists arr n,
memory s(pl+n2w 32)%w=Word arr /\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp /\Ybi1 s arr hp n.

Theorem YaOH input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yec u ->
exists si pl fin key,Ya u(strlit "si")si /\Ya u(strlit "pl")pl /\memory u si=Word pl /\
w2n si+96<=w2n pl /\FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\YaG(w2n fin)(globals u) /\YjcH u pl fin.
Proof.
intros D start At.
destruct(YeAX input ctxt s0 k u D At)
as(si & pl & fin & key & Si & Pl & Obj & Span & Key & Front & Room & Alloc & Desc & _).
destruct Desc as(Size & arr & n & Pa & Nu & N & Order & Fit & [Raw Bounds]).
exists si,pl,fin,key;repeat first[assumption|split];exists arr,n;repeat first[assumption|split].
Qed.
End Qa1N.

Module QaYA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr QcJ QY QbN Qa9a Qfx.
Definition YeLK:exp 64:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "ntx")).
Definition YgRB:prog 64:=If(Cmp Equal(panLang.Load One YcEq)(panLang.Const(n2w 0)))
(Raise(strlit "BlockErr")(panLang.Const(n2w 4)))panLang.Skip.
Definition YdHY:prog 64:=Seq YgRB(Assign Local(strlit "i")(Op Add[Var Local(strlit "i");panLang.Const(n2w 1)])).
Definition YbhD:prog 64:=While YeLK YdHY.
Definition Yb6F {F}(s:state 64 F)arr n:=
forall j,j<n ->exists w,memory s(YpN arr j)=Word w /\ w<>n2w 0.
Lemma YjNZ {F}(s:state 64 F)i n:i<=n ->n<9223372036854775808 ->
Ya s(strlit "i")(n2w i) ->Ya s(strlit "ntx")(n2w n) ->
eval s YeLK=Some(ValWord(if i<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I K;cbn[YeLK eval];rewrite I,K;cbn[word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N i)(Z.of_N n)),(N.ltb_spec i n);lia || reflexivity.
Qed.
Lemma YjN0 {F}(s t:state 64 F)arr i:
Ya s(strlit "txs")arr ->Ya s(strlit "i")(n2w i) ->evaluate(YdHY,s)=(None,t) ->
exists w,memory s(YpN arr i)=Word w /\w<>n2w 0 /\t=set_var(strlit "i")(ValWord(n2w(i+1)))s.
Proof.
intros A I E;destruct(Ya3 _ _ _ _ E)as(u & Check & Inc).
unfold YgRB in Check;rewrite evaluate_eqn in Check;cbn[evaluate_body]in Check.
assert(U:forall e:exp 64,eval s(Cmp Equal e(panLang.Const(n2w 0)))=
match eval s e with Some(Val(Word w))=>Some(ValWord(if bool_decide(w=n2w 0)then n2w 1 else n2w 0))|_=>None end).
{ intro e;cbn[eval];destruct(eval s e)as[[[w]| |]|];reflexivity. }
rewrite U in Check.
destruct(eval s(panLang.Load One YcEq))as[v|]eqn:R;[|discriminate Check].
destruct(Yhm _ _ _ R)as(w & ->);cbn[ValWord word_cmp]in Check.
destruct(bool_decide(w=n2w 0))eqn:Z.
- change(evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 4)),s)=(None,u))in Check;rewrite evaluate_eqn in Check;cbn[evaluate_body eval]in Check;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));repeat match type of Check with context[if ?b then _ else _]=>destruct b eqn:? end;discriminate Check.
- change(evaluate(panLang.Skip,s)=(None,u))in Check;rewrite evaluate_eqn in Check;injection Check as <-.
exists w;split;[exact(Ym5 _ _ _ _(YhkW s arr i A I)R)|split;[intro Eq;subst w;discriminate Z|]].
destruct(YcU _ _ _ _ Inc)as(val & Read & ->);cbn[eval extra.OPT_MMAP]in Read;rewrite I in Read;injection Read as <-;rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Theorem YeLS {F}(s t:state 64 F)arr n:
n<9223372036854775808 ->Ya s(strlit "txs")arr ->Ya s(strlit "ntx")(n2w n) ->Ya s(strlit "i")(n2w 0) ->
evaluate(YbhD,s)=(None,t) ->Yb6F t arr n /\memory t=memory s.
Proof.
intros Cap;assert(All:forall fuel st i,clock st=fuel ->i<=n ->Ya st(strlit "txs")arr ->Ya st(strlit "ntx")(n2w n) ->Ya st(strlit "i")(n2w i) ->
Yb6F st arr i ->evaluate(YbhD,st)=(None,t) ->Yb6F t arr n /\memory t=memory st).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i <- Le A K I Prior E.
unfold YbhD in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YjNZ st i n Le Cap I K)in E.
destruct(N.ltb_spec i n)as[Less|Done].
- cbn[ValWord bool_decide]in E;destruct(clock st=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(YdHY,dec_clock st))as[[o|]u]eqn:Row;[pose proof(YfQ YdHY eq_refl _ _ _ Row)as Fw;destruct o;try contradiction;discriminate E|].
destruct(YjN0(dec_clock st)u arr i A I Row)as(w & Cell & Nz & ->).
set(next:=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock st))in *.
apply(IH(clock next)ltac:(change(clock st-1<clock st);lia)next(i+1)eq_refl ltac:(lia)).
+ unfold Ya,next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
+ unfold Ya,next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
+ reflexivity.
+ intros j J;destruct(N.eq_dec j i)as[->|Ne];[exists w;auto|exact(Prior j ltac:(lia))].
+ exact E.
- assert(i=n)by lia;subst i;injection E as <-;auto. }
intros A K I E;exact(All(clock s)s 0 eq_refl(N.le_0_l _)A K I ltac:(intros j J;lia)E).
Qed.
End QaYA.

Module QbCl.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QcC2 QcC3 Qa49 Qa2J Qbav Qb1O Qfr Qad QaS Qbti.
Import QaYA Qgc QeF.
Theorem Ycdr {F}(before after:state 64 F)arr h next n:
Ybi1 before arr h n ->Yb6F after arr n ->
w2n h<=w2n next ->w2n arr+16*n<=w2n next ->
(forall j,j<n ->memory after(arr+n2w(16*j))%w=memory before(arr+n2w(16*j))%w /\memory after(YpN arr j)=memory before(YpN arr j)) ->
Yod after arr next n.
Proof.
intros Raw Positive Grow Room Words j J;destruct(Raw j J)as(ptr & len & P & L & V);destruct(Positive j J)as(w & Cell & Nz);destruct(Words j J)as(Pj & Lj).
rewrite Lj,L in Cell;injection Cell as <-;exists ptr,len;rewrite Pj,Lj;exact(conj P(conj L(conj(YbsR h next ptr len Grow V)Nz))).
Qed.
End QbCl.

Module QeY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qez QaU Qc1 Qcs QdD.
Example block_pointer_after_init:
forallb(Qah.entry_ok(strlit "bs")Ydm)(functions guestAst)=true /\keeps_key(strlit "bs")Ydm Yec=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qfl Qd4 QaP Qdb Qcv Qa6z QcN QfK Qfa Qac Qag Qfj QkR Qd3 Qaf.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaYA QU Qol QcJ QY.
Definition YchV:=Seq panLang.Skip
(Dec(strlit "txs")One(panLang.Load One(increment(strlit "pl")(n2w 32)))
(Dec(strlit "ntx")One(panLang.Load One(increment(strlit "pl")(n2w 40)))
(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YbhD(Seq panLang.Skip Yyk))))).
Example checked_header_scan_shape:Yec=YchV.
Proof. reflexivity. Qed.
Lemma Yccr {F} p q(s sys:state 64 F):
YHq(Seq p q)=false ->excludes_site YHq(fun _=>false)p=true ->
code s=Yi ->reached(Seq p q)s system_body sys ->
exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t /\reached q t system_body sys.
Proof.
intros Off Ex C Visit;destruct(Ya5 _ _ _ _ Visit)as[(Eq & _)|(r & st & Edge & Sub)].
{ assert(Bad:YHq system_body=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(YaT YHq(fun _=>false)ltac:(vm_compute;reflexivity)_ _ _ _ C Ex Sub);discriminate|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma Yfdc {F} k e p(s sys:state 64 F):
YHq(Dec k One e p)=false ->reached(Dec k One e p)s system_body sys ->
exists v,eval s e=Some v /\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)system_body sys.
Proof.
intros Off Path;destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(r & st & Edge & Sub)].
{ assert(Bad:YHq system_body=true)by reflexivity;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem Yd1a {F}(s sys:state 64 F)pl arr n:
code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->reached Yec s system_body sys ->
exists h,reached Yec s Yyk h /\reached Yyk h system_body sys /\Yb6F h arr n /\memory h=memory s /\globals h=globals s /\memaddrs h=memaddrs s /\be h=be s /\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold YchV in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(Yccr a b st sys eq_refl eq_refl C Path)as(s1 & Skip & R1 & P1)end;rewrite evaluate_eqn in Skip;injection Skip as <-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(Yfdc k e b st sys eq_refl P1)as(v & Read & R2 & P2)end.
destruct(Yhm _ _ _ Read)as(w & ->);pose proof(Ym5 _ _ _ _(Ybc _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as <-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in *.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(Yfdc k e b st sys eq_refl P2)as(v & ReadN & R3 & P3)end.
destruct(Yhm _ _ _ ReadN)as(w & ->);pose proof(Ym5 _ _ _ _(Ybc _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as <-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(Yfdc k e b st sys eq_refl P3)as(v & [= <-] & R4 & P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in * end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(Yccr a b st sys eq_refl eq_refl C P4)as(mid & Scan & R5 & Suffix)end.
assert(Args:Ya entry(strlit "txs")arr /\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T & Nn & I);destruct(YeLS entry mid arr n Cap T Nn I Scan)as(Pos & Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(Yccr a b st sys eq_refl eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)Suffix)as(h & Final & R6 & End)end;rewrite evaluate_eqn in Final;injection Final as <-.
exists mid;split;[rewrite checked_header_scan_shape;unfold YchV;eapply Yn;[exact R1|];eapply Yn;[exact R2|];eapply Yn;[exact R3|];eapply Yn;[exact R4|];eapply Yn;[exact R5|exact R6]|].
pose proof(Yf6 _(@YgZ F)YbhD eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & Byte & _).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybl(strlit "si")YbhD eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QeY.

Module QgX.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import Qa1N Qa6E QbCl QeY Qba QaYA.
Theorem YdAI input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
exists h hdr si pl arr n,reached QG.entry_call start Yyk h /\
reached Yyk h(Yh guestFn_process_unchecked_system_transaction)sys /\
Yo h hdr /\w2n hdr<=w2n Yy /\Ycw h hdr /\Ya h(strlit "si")si /\
memory h si=Word pl /\w2n YF<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) /\w2n arr+16*n<=w2n hdr /\Yod h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YaBQ input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(YaOH input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
unfold Yo in H;rewrite H in Hp;injection Hp as <-.
destruct(Yd1a st sys pl arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)
as(h & Here & Rest & Pos & Mem & Gl & Dom & Byte & Loc).
exists h,hdr,si,pl,arr,n;split;[exact(Yn _ _ _ _ _ _ Reach Here)|split;[exact Rest|split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]]]].
split;[apply(Yqm st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|apply(Ycdr st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End QgX.

Module Qdlp.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Theorem YkQd input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->Yo en hdr ->w2n hdr<=w2n Yy ->Ycw en hdr ->
Ya en(strlit "si")si ->memory en si=Word pl ->w2n YF<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) ->w2n arr+16*n<=w2n hdr ->
Yod en arr hdr n ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists u last,reached YfU en YI2 u /\evaluate(YI2,u)=(Some(panSem.Return ret),last) /\
YaG(w2n hdr)(globals u) /\Ycw u hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
destruct(YkQb input ctxt s0 k en fin hdr si pl arr n ret lower D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time)as(b & end_ & wd & To & Phase & W & Low & Fit & Floor & Tab).
pose proof(YaN _ _ _ _ To)as Cut;rewrite Run,Phase in Cut;cbn[snd]in Cut.
destruct(YkRT input ctxt s0 k b end_ hdr wd ret lower D(Yn _ _ _ _ _ _ Site To)Floor W Low ltac:(pose proof(w2n_lt Yy);lia)Tab Prior Saved Phase ltac:(lia))as(u & last & Next & End & Credit & Final).
exists u,last;split;[exact(Yn _ _ _ _ _ _ To Next)|auto].
Qed.
End Qdlp.

Module QbWC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import QdB.
Import Qbty Qx4 QxL.
Definition YexA(p:prog 64):=match p with
| Seq(panLang.Call(Some(None,None))f _)_=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Example early_hash_suffix_exclusion:forallb(YaE YexA YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcIF {F} a b(s u:state 64 F):code s=Yi ->YexA(Seq a b)=false ->excludes_site YexA YIr a=true ->
reached(Seq a b)s after_request_encoding u ->exists t,evaluate(a,s)=(None,t) /\reached b t after_request_encoding u.
Proof.
intros C NotHere Clean Path;destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)].
{ rewrite Eq in NotHere;discriminate NotHere. }
inversion Edge;subst;[pose proof(YaT _ _ early_hash_suffix_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem YdRY {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s after_request_encoding u ->
YIS u YNx YPS.
Proof.
intros M Base Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x after_request_encoding u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
destruct(YcIF Yf2 _ entry u(proj1 M)eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;change(code a=code entry)in Ca.
destruct(YcIF Ymg _ a u(eq_trans Ca(proj1 M))eq_refl eq_refl T1)as(b & Sha & T2).
exact(YfZl entry a b M Base Mem Sha _ u T2).
Qed.
End QbWC.

Module Qb16.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qjr QcS.
Import QFQ Qam QaS Qlb QcI.
Import QdB.
Import Qbty Qx4 QxL.
Import QbWC QbY Qan.
Theorem YdRX {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s after_request_encoding u ->
YbY u Yc3 Yc2 YF.
Proof.
intros M Base Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x after_request_encoding u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
destruct(YcIF Yf2 _ entry u(proj1 M)eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;change(code a=code entry)in Ca.
destruct(YcIF Ymg _ a u(eq_trans Ca(proj1 M))eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YcIF YmB _ b u(eq_trans Cb(proj1 M))eq_refl eq_refl T2)as(c & Sponge & T3).
exact(Yaaj entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End Qb16.

Module Qb8C.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QSN Qb8w Qbty Qgo Qgm QdB QaM Qfs Qax QJ.
Definition Ybso(p:prog 64):=match p with
|Seq(Call(Some(None,None))f(RField 0 _::_))_=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Definition YfPN:=map strlit["rh";"bh";"h"].
Example header_hash_spine:
forallb(YaE Ybso Yane)(functions guestAst)=true /\
checked_spine Ybso Yane YfU=true /\
checked_spine Ybso Yane indexed_transactions=true /\
forallb(fun key=>spine_slot Ybso key indexed_transactions)YfPN=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YexQ {F}(pre u:state 64 F):
mapped pre ->reached indexed_transactions pre after_request_encoding u ->YAr YfPN pre u.
Proof.
intros M P;destruct header_hash_spine as(Closed & _ & Spine & Keys).
pose proof(YSE Ybso Yane Closed indexed_transactions Spine pre u after_request_encoding(proj1 M)P eq_refl)as Path.
intros key In;apply(YBr _ _ _ _ _ _ Path);rewrite forallb_forall in Keys;exact(Keys key In).
Qed.
End Qb8C.

Module QcqD.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QcF QbY Q3z QaM ProtectedGlobal Qa2 QPi Qav.
Definition header_keccak_args:list(exp 64):=[YkL(strlit "pl")64;YkL(strlit "pl")72;loc "bh"].
Definition header_final_keccak:prog 64:=Seq(discard "keccak256" header_keccak_args)(panLang.Return(loc "h")).
Theorem Yi10 {F}(s t:state 64 F)hdr dst ret:
mapped s ->YbY s Yc3 Yc2 YF ->
Ya s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycw s hdr ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret /\Ycw t hdr.
Proof.
intros M(St & Pad & As & Ap & Rs & Rp)Dst Low Fit Table E.
destruct(YaB(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u & Hash & End).
pose proof(Yhv _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(YkL(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbI _ _ _ _ _ Hash Logic.I)as(vs & pc & ls & sh & rv & z & Args & _).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(YkL(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(YkL(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(Yhm s _ _ V)as(w & Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n & Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[exact H|change(Ycw u hdr);apply(Yqm s u hdr hdr Table(N.le_refl _))].
- exact(YbD(strlit "bs")_(@Ybw F _ 6) (discard "keccak256" header_keccak_args)eq_refl s u None(proj1 M)Hash).
- exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a Above Before;eapply(Ybts s u(YkL(strlit "pl")64)(YkL(strlit "pl")72)(loc "bh")_ _ dst n a(proj1 M)St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
End QcqD.

Module QcgC.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qb8w QcqD Qbty QbY QcF Qad.
Theorem Yi14 {F}(s t:state 64 F)base hp n rh bh hdr ret:
mapped s ->YIS s YNx YPS ->YbY s Yc3 Yc2 YF ->
Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->
Y8Q s base n(w2n hp) ->Ycw s hdr ->
evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret /\Ycw t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Table E.
destruct(YaB(discard "compute_requests_hash" header_request_args)header_final_keccak _ _ _ eq_refl E)as(u & Hash & End).
destruct(Yi2z s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Table Hash)as(G & Tu).
pose proof(Yhv _ _ _ _ Hash)as L.
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite L;exact B).
assert(LayoutU:YbY u Yc3 Yc2 YF)by(unfold YbY;rewrite G;exact Layout).
destruct(Yi10 u t hdr bh ret(YP _ _ _ _ Hash M)LayoutU Bu Blow Bfit Tu End)as(K & T);rewrite L in K;auto.
Qed.
End QcgC.

Module QbWD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.

Import QfM QnH.
Import Qgm Qbk3 QaM QfV QfQ QdB Qab.
Import Qfs QgO Qgo.
Definition YaGG(which:bool):=if which then strlit "rh" else strlit "bh".
Definition YcOp which(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=YaGG which /\ f=strlit "alloc")|_=>false end.
Definition YaUU which:=match prefix_target(YcOp which) []byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition Yit7 which:=DecCall(YaGG which)One(strlit "alloc")[panLang.Const(n2w 32)](YaUU which).
Example digest_steps which:prefix_target(YcOp which) []byte_tail=Some(Yit7 which) /\
prefix_target YaMk[YaGG which] (YaUU which)=Some indexed_transactions /\
forallb(YaE(YcOp which)writer_family)(functions guestAst)=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Theorem Yi16 {F} which(s t:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yy ->
evaluate(YfU,s)=(Some(panSem.Return ret),t) ->
exists pre last dst,reached YfU s indexed_transactions pre /\
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(YaGG which)dst /\
w2n hdr<=w2n dst /\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run;destruct(digest_steps which)as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first & lastb & Rb & _ & Byte).
destruct(Y9I _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached YfU s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:YaG(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(Ym0 YfU s(w2n hdr) (proj1 M)_(YcOp which)Closed Marks Pure _ _ entry At ltac:(destruct which;reflexivity)).
- intros q y args Visit Here;pose proof(YaT _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(YaQF s entry z YfU(YaGG which) (YaUU which)32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound & fin & Site & Mb & L & _ & _ & Room & Limit & Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre & last & Next & Slots & End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity.
Qed.
Theorem YcqQ {F} which(s t pre:state 64 F)hdr ret:
mapped s ->Yo s hdr ->w2n hdr<=w2n Yy ->
evaluate(YfU,s)=(Some(panSem.Return ret),t) ->reached YfU s indexed_transactions pre ->
exists dst,Ya pre(YaGG which)dst /\w2n hdr<=w2n dst /\w2n dst+32<=w2n Yy.
Proof.
intros M Hp Cap E Site.
destruct(Yi16 which s t hdr ret M Hp Cap E)as(p & last & dst & At & Tail & Facts).
assert(U:p=pre)by(eapply(Yble YaMk Yane(proj1 header_trie_single_site)YfU s p pre indexed_transactions(proj2 header_trie_single_site)(proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End QbWD.

Module Qdlq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy Qgm Qan QfM.
Import QgO.
Import QgQ Qgo.
Import QfV Qai QPi QgL QbWm QbCg Qbty QbWC Qb16 Qb8C QcgC QbWD Qfs Qe7 QaW QL0 QaM.
Theorem YkQe input ctxt s0 k en fin hdr ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->Yo en hdr ->w2n hdr<=w2n Yy ->Ycw en hdr ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists pre post,reached YfU en indexed_transactions pre /\reached indexed_transactions pre Yv8 post /\
((exists u,reached YfU en after_request_encoding u /\Ycw u hdr) \/ ((eval pre(YkL(strlit "pl")40)=Some(ValWord(n2w 0)) /\eval post(YkL(strlit "pl")56)=Some(ValWord(n2w 0))) \/
(YC QG.entry_call start lower /\YB QG.entry_call start lower /\
(forall h,w2n hdr<=w2n h ->YezV start h hdr lower))) ->Ycw fin hdr).
Proof.
intros D start Site Ptr Upper Table Run Clock;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Yb56 start en M(Yad _ _ _ D)Site)as Layout.
destruct(Yj6V en fin ret hdr _ _ Me Ptr Upper Table Layout Run)as(p & z & At & Tail & Key & Row).
pose proof(YcSC en p(w2n hdr) (proj1 Me)ltac:(exists hdr;split;[exact Ptr|lia])At)as Floor.
destruct(YhL8 p z hdr ret(path_mapped _ _ _ _ Me At)Key Upper Row Floor Tail)as(pre & last & size & Next & End & Actual & Small & Credit & T).
pose proof(Yn _ _ _ _ _ _ At Next)as To.
destruct(Yd2r en fin pre hdr ret Me Ptr Upper Run To)as(dst & Dest & Low & End32).
destruct(Yd5v en fin pre hdr ret Me Ptr Upper Run To)as(wd & W & WL & WF).
pose proof(Yn _ _ _ _ _ _ Site To)as Pre.
pose proof(YaN _ _ _ _ To)as Ct;rewrite Run,End in Ct;cbn[snd]in Ct.
destruct(Yi2M input ctxt s0 k pre last hdr dst wd ret lower D Pre End Credit T Dest Low End32 W ltac:(lia))
as(post & A & B & Wpost & Fpost & Empty & Filled).
pose proof(Yn _ _ _ _ _ _ Pre A)as Post.
destruct(YkRU input ctxt s0 k post last hdr wd ret D Post Fpost Wpost WL ltac:(pose proof(w2n_lt Yy);lia)B)
as(b & lastb & Hit & Phase & Fb & Transfer).
pose proof(Yn _ _ _ _ _ _ Post Hit)as Bs.
destruct(YgMc b lastb hdr ret(path_mapped _ _ _ _ M Bs)Fb Phase)
as(base & hp & n & u & lastu & HitU & U & SmallN & Reqs & Hp & LowBase & Space & Prefix & _ & Keep).
pose proof(Yn _ _ _ _ _ _ Bs HitU)as Us.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ A Hit)HitU)as PU.
pose proof(YexQ pre u(path_mapped _ _ _ _ M Pre)PU)as Slots.
destruct(YcqQ true en fin pre hdr ret Me Ptr Upper Run To)as(rh & R & RL & RF).
destruct(YcqQ false en fin pre hdr ret Me Ptr Upper Run To)as(bh & BH & BL & BF).
assert(Ru:Ya u(strlit "rh")rh)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact R).
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact BH).
exists pre,post;split;[exact To|split;[exact A|]];intro Cases.
assert(Tu:Ycw u hdr).
{ destruct Cases as[(v & AtV & Tv)|Cases].
- destruct header_hash_spine as(Closed & Spine & _).
assert(Eq:v=u)by(eapply(Yble Ybso Yane Closed YfU en v u after_request_encoding Spine(proj1 Me)eq_refl);[exact AtV|exact(Yn _ _ _ _ _ _ To PU)]).
subst v;exact Tv.
- apply Keep;destruct Cases as[(X & Y)|(Prior & Saved & Inputs)].
+ exact(proj1(Transfer(Empty X))Y).
+ pose proof(Filled Prior Saved(fun h L=>YhhS start h hdr lower M(Yad _ _ _ D)L Prior Saved(Inputs h L)))as Tp.
exact(proj2(Transfer Tp)lower ltac:(lia)Prior Saved Inputs). }
destruct(Yi14 u lastu base hp n rh bh hdr ret(path_mapped _ _ _ _ M Us)
(YdRY start u M(Yad _ _ _ D)Us)(YdRX start u M(Yad _ _ _ D)Us)
Hp(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)RL ltac:(pose proof(w2n_lt Yy);lia)BL ltac:(pose proof(w2n_lt Yy);lia)Prefix Tu U)as(_ & Out).
destruct header_hash_spine as(Closed & Spine & _).
pose proof(YSE Ybso Yane Closed YfU Spine en u after_request_encoding(proj1 Me) (Yn _ _ _ _ _ _ To PU)eq_refl)as Path.
destruct(YrI _ _ _ _ _ Path _ _ U)as(zf & Same & Data);rewrite Run in Same;injection Same as <-.
unfold Yx in Data;injection Data as Mem G.
apply(Yqm lastu fin hdr hdr Out(N.le_refl _));[rewrite G;reflexivity|rewrite(proj2(YP _ _ _ _ Run Me)),(proj2(YP _ _ _ _ U(path_mapped _ _ _ _ M Us)));reflexivity|intros;rewrite Mem;reflexivity].
Qed.
End Qdlq.

Module Qg5.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import Qdlp Qdlq Qbty.
Theorem Yb9t input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->Yo en hdr ->w2n hdr<=w2n Yy ->Ycw en hdr ->
Ya en(strlit "si")si ->memory en si=Word pl ->w2n YF<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) ->w2n arr+16*n<=w2n hdr ->
Yod en arr hdr n ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
Ycw fin hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
destruct(YkQd input ctxt s0 k en fin hdr si pl arr n ret lower D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time)
as(b & last & To & Phase & Floor & Tb).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site To)as Bs.
destruct(YgMc b last hdr ret(path_mapped _ _ _ _ M Bs)Floor Phase)
as(base & hp & count & u & lastu & Hit & U & Small & Requests & H & Low & Space & Prefix & _ & Keep).
destruct(YkQe input ctxt s0 k en fin hdr ret lower D Site Hp Cap Table Run Time)as(pre & post & _ & _ & Out).
apply Out;left;exists u;split;[exact(Yn _ _ _ _ _ _ To Hit)|exact(Keep Tb)].
Qed.
End Qg5.

Module Qcm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.

Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Theorem Yhk {F} p(s t:state 64 F)low ret:
code s=Yi ->YjK[]p=true ->YhO p=true ->
excludes_site YlV Yl9 p=true ->YaG low(globals s) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->YaG low(globals t).
Proof.
intros C Marks Pure No Init E.
assert(NoInit:forall q y args,reached p s q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:Yao0 p s low 0).
{ apply(YaMc p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YadY p s lower(Ykk low)C(Y1P p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YaX7 p s 0(Ykk low)C(Y1P p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Logic.I(N.le_0_l _)Init).
Qed.
Corollary Ybx3 {F}(s t:state 64 F)low ret:code s=Yi ->YaG low(globals s) ->
evaluate(YfU,s)=(Some(panSem.Return ret),t) ->YaG low(globals t).
Proof. intros C Floor Run;destruct payload_floor_checks as(_ & Marks & Pure & No);exact(Yhk _ _ _ _ _ C Marks Pure No Floor Run). Qed.
End Qcm.

Module Qhc.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Theorem Yjee input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
exists h hdr ret fin,reached QG.entry_call start Yyk h /\
let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)in
reached QG.entry_call start constructor_tail out /\reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys /\YaG(w2n hdr)(globals out) /\
(forall lower,lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycw out hdr).
Proof.
intros D start Root;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdAI input ctxt s0 k sys D Root)
as(h & hp & si & pl & arr & n & Site & Path & H & Hi & Table & Si & Obj & PlLo & PlHi & Arr & Count & Bound & Ord & Room & V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as -> end.
pose proof(YaT _ _(proj1 header_excludes_system)YfU(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(YfU,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in *;exists h,hp,rv,last;
assert(At:reached QG.entry_call start YfU entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]);
assert(S:Ya entry(strlit "si")si)by reflexivity;
split;[exact Site|];split;[eapply reached_child;[exact Site|exact Edge]|];split;[exact Tail|split;[exact(Ybx3 entry last(w2n hp)rv(proj1 Mh)ltac:(exists hp;split;[exact H|lia])E)|]];
intros lower Cut Prior Saved;pose proof(YaH _ _ _ _ Tail)as Cl;change(clock sys<=clock last)in Cl;
exact(Yb9t input ctxt s0 k entry last hp si pl arr n rv lower D At H Hi Table S Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved E ltac:(lia))end.
Qed.
End Qhc.

Module QZZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qch Qax QaU QcR QbB QaN Qaf Qbj Qf2 Qa5.
Definition YcND(p:prog 64):=match p with DecCall k _ f _(Seq panLang.Skip(Seq(panLang.Call _ g _)_))=>bool_decide(k=strlit "tx")&&bool_decide(f=strlit "decode_transaction")&&bool_decide(g=strlit "process_transaction")|_=>false end.
Definition Y5I(p:prog 64):=match p with While _ b=>YcND b|_=>false end.
Example transaction_loop_origins:
Ypz YcND YeU /\
YAm Y5I(Yi6 Y5I)Yl2 /\
YeS(Yi6 Y5I)QG.entry_call=[Seq YeU Ygg;YeU].
Proof. vm_compute;repeat split;reflexivity. Qed.

Inductive earlier_transactions {F}:state 64 F ->state 64 F ->nat ->Prop:=
| YfY9 s:earlier_transactions s s O
| next_transaction initial prior s j:earlier_transactions initial prior j ->
Yal tx_guard prior=true ->evaluate(Yd1,dec_clock prior)=(None,s) ->
earlier_transactions initial s(S j).

Theorem Ybi6 {F}(start s:state 64 F):mapped start ->reached QG.entry_call start YeU s ->
exists initial j,reached QG.entry_call start(Seq YeU Ygg)initial /\earlier_transactions initial s j.
Proof.
intros M Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct transaction_loop_origins as(_ & (Decl & Parents) & Listed).
destruct(Ygb Y5I(Yi6 Y5I)Yl2 Decl Parents QG.entry_call start s YeU(proj1 M)eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Listed in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity).
subst s;exists before,O;split;[exact At|constructor].
- inversion Edge;subst.
assert(Eval:evaluate(Yd1,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YhkT _ _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Eval)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(YaH _ _ _ _ At)as Cap.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as(initial & j & First & Prior).
exists initial,(S j);split;[exact First|eapply next_transaction;[exact Prior| |exact Eval]].
unfold Yal;match goal with G:eval before tx_guard=Some _ |- _=>rewrite G end.
apply Bool.andb_true_iff;split;apply Bool.negb_true_iff;[unfold bool_decide;destruct(decide _);congruence|apply N.eqb_neq;assumption].
Qed.
End QZZ.

Module QL1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qmb QaZ Qbz.
Definition Yd27(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "process_transaction")|_=>false end.
Example iteration_dispatch_route:unique_route[binding_tail;seq_second;seq_first]Yd27 Yd1 YLL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcNG {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLL u ->
exists iter ls rv last,reached QG.entry_call start Yd1 iter /\reached Yd1 iter YLL u /\
QJ.entry_call iter(strlit "decode_transaction")decode_args Ypd ls One /\
evaluate(Ypd,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
globals u=globals last /\memory u=memory last /\memaddrs u=memaddrs last /\
FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(Ye9 _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)
as(iter & At & p & cont & [= <-] & Bind & q & mid & [= <-] & Sk & q2 & z & [= <-] & Left & _ & <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as <-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(YoS[seq_second;seq_first]Yd27 _ _ _ _ _ YLL iter cont iteration_dispatch_route(proj1 Mi)Bind)
as(pc & ls & rt & rv & last & Enter & Eval & ->).
destruct Enter as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ypd,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QL1.

Module QbyQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QdC QcB Qam QlL.
Definition Yd2t(p:prog 64):=match p with Seq(panLang.Call _ f[])_=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example tx_init_external:forallb(YaE Yd2t YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example tx_init_after_entry:forallb(YaE Yd2t Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhiV {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
Ygw start ->reached QG.entry_call start Yar u ->Y7 u.
Proof.
intros M B Saved Site;destruct(YhG _ M B(YhK _(proj1 M)Saved))as(Standalone & Pairs).
refine(YkX Yd2t start u Yar 0 tx_init_external tx_init_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QbyQ.

Module QYt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qao Qch Qax Qb0 QbyQ QcR Qc2.
Definition YuM(p:prog 64):=match p with Seq(panLang.Call _ f[])(Seq(Assign Global k _)_)=>bool_decide(f=strlit "state_fresh_tx") && bool_decide(k=strlit "bal_index")|_=>false end.
Definition YdNA(f:mlstring):=bool_decide(f=strlit "process_transaction").
Definition YdiD(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>YdNA f &&negb(bool_decide(p=YLL))|_=>false end.
Example process_entry_origins:
forallb(YqF YuM YdNA)(functions guestAst)=true /\
forallb(YaE(YhI YuM Yl2)(fun _=>true))(functions guestAst)=true /\
forallb(YaE YdiD(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;try reflexivity;match goal with |-context[?d(?left = ?right)] => let P := constr:(left = right)in destruct(d P);[reflexivity|congruence]end. Qed.
Lemma YjQ7 p args:YJ p(strlit "process_transaction")args ->
YdiD p=false ->p=YLL /\args=[loc "tx";loc "i"].
Proof.
destruct p;cbn[YJ];try contradiction;intros[-> <-]Check;
unfold YdiD,YdNA in Check;change(bool_decide(strlit "process_transaction"=strlit "process_transaction"))with true in Check;rewrite Bool.andb_true_l in Check;
apply Bool.negb_false_iff in Check;apply bool_decide_spec in Check;first[discriminate Check|split;[exact Check|injection Check;auto]].
Qed.
Theorem Ybja {F}(start en:state 64 F):mapped start ->
reached QG.entry_call start Yar en ->
exists u,reached QG.entry_call start YLL u /\child_run YLL u Yar en /\
globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "index")=FLOOKUP(locals u)(strlit "i").
Proof.
intros M Site;destruct process_entry_origins as(Decl & Parents & Calls).
destruct(Ygb YuM Yl2 YdNA Decl Parents QG.entry_call start en Yar
(proj1 M)eq_refl eq_refl Site eq_refl)as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaT YdiD(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(YjQ7 p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[exact Edge|repeat split;try reflexivity]].
cbn[extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals u)(strlit "tx"))as[tx|]in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "i"))as[idx|]eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yar,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn[set_locals locals];rewrite Ix;reflexivity.
Qed.
End QYt.

Module QA4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qb0 Qbl Qd3 Qdz QU Qa5 QN QT Qae Qc2.
Open Scope N_scope.

Lemma YhkR {F} (s:state 64 F)i n :
Ya s(strlit "i")i -> Ya s(strlit "ntx")n ->
eval s tx_guard=Some(ValWord(if Z.ltb(Zs i) (Zs n)then n2w 1 else n2w 0)).
Proof.
intros I Ntx;unfold tx_guard,loc;cbn[eval];rewrite I,Ntx;cbn[word_cmp ValWord];rewrite word_lt_Zs;
destruct(Z.ltb _ _);reflexivity.
Qed.
Theorem YlzU {F} (s t:state 64 F)ds js i n :
block_transactions s t ds js -> Ya s(strlit "i")i -> Ya s(strlit "ntx")n ->
N.of_nat(List.length ds)=YfG n-YfG i.
Proof.
intro Trace;revert i;induction Trace;intros i I Ntx;
pose proof(YhkR _ _ _ I Ntx)as G;
pose proof(signed_index_Z i);pose proof(signed_index_Z n).
- rewrite G in H;destruct(Z.ltb_spec(Zs i) (Zs n));[discriminate H|cbn;lia].
- unfold Yal in H;rewrite G in H;destruct(Z.ltb_spec(Zs i) (Zs n));[|discriminate H].
pose proof(YhS(strlit "i")Yd1 1 eq_refl(dec_clock s)i I)as A.
pose proof(YhS(strlit "ntx")Yd1 0 eq_refl(dec_clock s)n Ntx)as B.
rewrite H0 in A,B;rewrite(proj1 WORD_ADD_0)in B.
specialize(IHTrace _ A B).
assert(Cap:YfG n<dimword 64)by(apply N.mod_lt;discriminate).
rewrite(YTR i 1(YfG n))in IHTrace by lia.
cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.

Definition YFE(n:word 64) := (n*n2w 16+n2w 16)%w.





 
End QA4.

Module Ql7.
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
Import SourceSemantics.
Import QA4 Qb0 Qbl QcN QaM QJ Qa8 Qak QaJ Qae Qad QgV Qat QT QU QN Qc2 Qaa Qay QaH QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
 
Definition YaGj:exp 64:=Op Add[Panop Mul[loc "ntx";Const(n2w 16)];Const(n2w 16)].
Definition YiN:=match find_binding(strlit "rcs")Yjd with
| Some(DecCall _ _ _ _ q)=>q | _=>Skip end.
Definition Yth:=DecCall(strlit "rcs")One(strlit "alloc") [YaGj]YiN.
Definition Yfgi:=Store(Op Add[Var Global(strlit "bo");Const(n2w 24)]) (loc "txs").


Definition YuD key(p:prog 64):=match p with DecCall k _ _ _ _ =>bool_decide(k=key)|_=>false end.


Definition YezO:=Dec(strlit "i")One(Const(n2w 0)) (Seq YeU Ygg).




Lemma YaUe {F} (s:state 64 F)vs :
extra.OPT_MMAP(eval s) [YaGj]=Some vs ->
exists n,Ya s(strlit "ntx")n /\ vs=[ValWord(YFE n)].
Proof.
cbn[extra.OPT_MMAP YaGj eval loc];destruct(FLOOKUP(locals s) (strlit "ntx"))as[[[w]|fs|nm fs]|]eqn:L;try discriminate.
intros[= <-];exists w;split;[exact L|].
change([ValWord((w*n2w 16)+(n2w 16+n2w 0))%w]=[ValWord(YFE w)]).
unfold YFE;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.



Import QaX.
End Ql7.

Module Qo4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb Qaa.
Open Scope N_scope.
Definition YmJ(p:prog 64):=match p with Seq loop _=>Y5I loop|_=>false end.
Example txn_zero_origin:Ypz YmJ YezO.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ycxm {F}(start s:state 64 F):mapped start ->
reached QG.entry_call start(Seq YeU Ygg)s ->Ya s(strlit "i")(n2w 0).
Proof.
intros M At;destruct(Yks _ _ _ _ _ txn_zero_origin(proj1 M)At eq_refl)as(x & _ & Edge).
unfold YezO in Edge;inversion Edge;subst.
match goal with C:eval _(Const _) = Some _ |- _=>injection C as <- end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yc2h {F}(s t:state 64 F)j:earlier_transactions s t j ->
Ya s(strlit "i")(n2w 0) ->Ya t(strlit "i")(n2w(N.of_nat j)).
Proof.
intro P;induction P;intro I;[exact I|].
pose proof(YhS(strlit "i")Yd1 1 eq_refl(dec_clock prior)(n2w(N.of_nat j)) (IHP I))as A.
rewrite H0,word_add_n2w in A;rewrite Nat2N.inj_succ;replace(N.succ(N.of_nat j))with(N.of_nat j+1)by lia;exact A.
Qed.
Lemma YeSx {F}(s t:state 64 F)j:earlier_transactions s t j ->memaddrs s=ordinaryDomain ->
memaddrs t=ordinaryDomain /\N.of_nat j+YaSi t<=YaSi s.
Proof.
intro P;induction P;intro D;[split;[exact D|lia]|].
destruct(IHP D)as(Dp & Bound);pose proof(Yfe6 prior s Dp H0)as Step.
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ H0))Dp)|rewrite Nat2N.inj_succ;lia].
Qed.
Lemma YakH {F}(s t:state 64 F)j:earlier_transactions s t j ->reached YeU s YeU t.
Proof.
intro P;induction P as[st|initial prior finish j Past IH H H0];[apply reached_root|].
unfold Yal in H;destruct(eval prior tx_guard)as[[[w]| | ]|]eqn:E;try discriminate H.
apply andb_true_iff in H as(Nz & Tick);apply negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(W:w<>n2w 0)by(intro Eq;subst;discriminate Nz).
eapply reached_child;[exact IH|eapply while_next_run;[exact E|exact W|exact Tick|exact H0|now left]].
Qed.
Theorem YJp {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yar en ->
exists initial head j ls rv last,
reached QG.entry_call start(Seq YeU Ygg)initial /\reached(Seq YeU Ygg)initial Yar en /\earlier_transactions initial head j /\
Yal tx_guard head=true /\
Ya en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=YaSh /\
QJ.entry_call(dec_clock head)(strlit "decode_transaction")decode_args Ypd ls One /\
evaluate(Ypd,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\
globals en=globals last /\memory en=memory last /\memaddrs en=memaddrs last.
Proof.
intros M Site;destruct(Ybja start en M Site)as(u & Dispatch & CallEdge & G & Mem & Dom & Index).
destruct(YcNG start u M Dispatch)as(iter & ls & rv & last & At & DispatchPath & Call & Run & G2 & Mem2 & Dom2 & I).
destruct(Yks _ _ _ _ _(proj1 transaction_loop_origins) (proj1 M)At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(Ybi6 start head M Loop)as(initial & j & Init & Earlier).
pose proof(Yc2h _ _ _ Earlier(Ycxm _ _ M Init))as Ordinal.
destruct(YeSx _ _ _ Earlier(proj2(path_mapped _ _ _ _ M Init)))as(_ & Rank).
exists initial,head,j,ls,rv,last;split;[exact Init|split;[|split;[exact Earlier|]]].
{ eapply reached_child;[|exact CallEdge]. eapply Yn;[|exact DispatchPath].
eapply reached_child;[|exact Edge]. eapply Yn;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(YakH _ _ _ Earlier)]. }
assert(Guard:Yal tx_guard head=true).
{ unfold Yal;match goal with E:eval head tx_guard=Some _ |- _=>rewrite E end.
apply Bool.andb_true_iff;split;apply Bool.negb_true_iff;[unfold bool_decide;destruct(decide _);congruence|apply N.eqb_neq;assumption]. }
split;[exact Guard|split;[unfold Ya;rewrite Index,I;exact Ordinal|split;[pose proof(Ydc4 initial);lia|]]].
repeat split;try assumption;congruence.
Qed.

Theorem Yc3U {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yar en ->
exists initial head j ls rv last,
reached QG.entry_call start(Seq YeU Ygg)initial /\earlier_transactions initial head j /\
Yal tx_guard head=true /\
Ya en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=YaSh /\
QJ.entry_call(dec_clock head)(strlit "decode_transaction")decode_args Ypd ls One /\
evaluate(Ypd,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\
globals en=globals last /\memory en=memory last /\memaddrs en=memaddrs last.
Proof.
intros M R;destruct(YJp start en M R)as(initial & head & j & ls & rv & last & At & _ & Fields).
exists initial,head,j,ls,rv,last;exact(conj At Fields).
Qed.
End Qo4.

Module QaF4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Definition YdNX:=spine_route YmJ Yth.
Example array_loop_path:unique_route YdNX YmJ Yth(Seq YeU Ygg) /\slot_route(strlit "ntx")YdNX Yth=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YjjM {F}(s t:state 64 F)j n:earlier_transactions s t j ->Ya s(strlit "ntx")n ->Ya t(strlit "ntx")n.
Proof.
intro P;induction P;intro Ntx;[exact Ntx|].
pose proof(YhS(strlit "ntx")Yd1 0 eq_refl(dec_clock prior)n(IHP Ntx))as Next.
rewrite H0,(proj1 WORD_ADD_0)in Next;exact Next.
Qed.
Lemma YceQ {F}(start init head:state 64 F)j n:mapped start ->
reached QG.entry_call start(Seq YeU Ygg)init ->earlier_transactions init head j ->
Ya init(strlit "ntx")n ->Yal tx_guard head=true ->N.of_nat j<w2n n.
Proof.
intros M At Prefix Ntx Guard.
destruct(YeSx _ _ _ Prefix(proj2(path_mapped _ _ _ _ M At)))as(_ & Rank);pose proof(Ydc4 init)as Cap;rewrite transaction_capacity_value in Cap.
pose proof(YhkR head _ _(Yc2h _ _ _ Prefix(Ycxm _ _ M At)) (YjjM _ _ _ _ Prefix Ntx))as G.
unfold Yal in Guard;rewrite G in Guard;destruct(Z.ltb_spec(Zs(n2w(N.of_nat j):word 64))(Zs n))as[L|L];[|discriminate Guard].
unfold Zs in L;rewrite w2n_n2w,N.mod_small in L by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808 in L;change(dimword 64)with 18446744073709551616 in L.
assert(Small:(9223372036854775808<=?N.of_nat j)=false)by(apply N.leb_gt;lia).
rewrite Small in L;destruct(9223372036854775808<=?w2n n)in L;lia.
Qed.
Theorem YdoN {F}(start init:state 64 F):mapped start ->
reached QG.entry_call start(Seq YeU Ygg)init ->
exists pub,reached QG.entry_call start Yth pub /\
follows_route YdNX Yth pub(Seq YeU Ygg)init /\
FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals pub)(strlit "ntx").
Proof.
intros M At;destruct array_loop_path as(Route & Slot).
destruct(Ye9 _ _ _ _ start init Route(proj1 M)At)as(pub & Site & Steps).
exists pub;split;[exact Site|split;[exact Steps|exact(Yre _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Site))Steps)]].
Qed.
End QaF4.

Module Qas7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaDg QaES QhD Qaw QT QN QQ Qav Qdr QO4 QU QY QJ QaM Qam Qb0 QcE Qa8.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbR Ql7 Qae QkP QA4 QaF Qak Qc2 QZ QaJ QcE QaB Qa2.
Import lemmas.
Lemma allocated_block_frontier {F} (s t:state 64 F)hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(YtI,s)=(None,t) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\
YaL t(Yaa hp(n2w 88))fp sp /\YbK(Yaa hp(n2w 88))fp sp /\
w2n hp+88<=w2n(Yaa hp(n2w 88)).
Proof.
intros M P O E;unfold YtI in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
rewrite(proj1 M)in E;cbn[option.OPTION_BIND]in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
destruct(YAB _ _ _ _(dec_clock s)z hp fp sp _(proj1 M)P O L B)as(-> & Room & Ptr & Ok & _).
split;[cbn[set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exact(Ycpf(set_locals(locals s)z) (strlit "bo") (ValWord hp)_ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ptr).
- split;[exact Ok|exact Room].
Qed.
Lemma Ybpg {F} (s t:state 64 F)bo:
code s=Yi ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
aligned 3 bo ->w2n bo+88<=dimword 64 ->evaluate(YpV,s)=(None,t) ->globals t=globals s.
Proof.
intros C Ptr A Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn[OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
exact(proj1(Y2T s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity)eq_refl C Look A Room Body)).
Qed.







Import Qay QaH Qa5 Qd3 Qdz Qbl Quu Qf2 QaX.
Import Parameters SourceSemantics.
End Qas7.

Module QJF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QdC QcB Qam QlL.
Import Qad QbR Ql7 Qb0 Qas7 Qab QaZ Qbz QA4 QaF QaJ QU Qak Qa2 QY Qc2 QhD.
Definition YbCm(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "rcs")&&bool_decide(f=strlit "alloc")|_=>false end.
Definition allocation_route:=[seq_second;seq_second;binding_tail;seq_second].
Example block_array_path:unique_route allocation_route YbCm Yaq Yth.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example output_observer_external:forallb(YaE Yid YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_observer_init:forallb(YaE Yid Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc3K {F}(start u:state 64 F):mapped start -> base_addr start=n2w sourceBase ->
Ygw start ->reached QG.entry_call start Yth u ->
exists bo array n top,(exists init,reached QG.entry_call start Yaq init /\Yo init bo) /\Ya u(strlit "txs")array /\Ya u(strlit "ntx")n /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
memaddrs u(bo+n2w 24)%w /\Yj u bo 24=panSem.Word array /\
w2n bo+88<=w2n array /\w2n array+w2n(YFE n)<=w2n top /\Yo u top /\w2n top<=w2n Yy.
Proof.
intros M B Saved Site.
destruct(Ye9 _ _ _ _ start u block_array_path(proj1 M)Site)as(s & Begin & q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & q3 & c & [= <-] & Ec & q4 & d & [= <-] & Ed & _ & <-).
destruct(YhG _ M B(YhK _(proj1 M)Saved))as(Stand & Pair).
assert(Arenas:Y7 s).
{ refine(YkX Yid start s Yaq 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B Stand Pair eq_refl Begin(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo & fp & sp & P & O);pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(YtI,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(YpV,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo & Pa & Oa & Gap).
assert(G:globals b=globals a)by(apply(Ybpg a b bo(proj1(YP _ _ _ _ Alloc Ms))Bo);[exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))|pose proof(w2n_lt(Yaa bo(n2w 88)));lia|exact Clear]).
set(array:=Yaa bo(n2w 88))in *.
assert(Pb:YaL b array fp sp)by(unfold YaL;rewrite G;exact Pa).
assert(Mb:mapped b)by(exact(YP _ _ _ _ Clear(YP _ _ _ _ Alloc Ms))).
destruct(YoS[seq_second]YbCm _ _ _ _ _ Yth b c(proj2(proj2 block_array_path)) (proj1 Mb)Ec)as(pc & ls & rt & val & mid & (vs & Args & L & _) & Run & ->).
destruct(YaUe b vs Args)as(n & Ntx & ->);set(top:=Yaa array(YFE n)).
rewrite(proj1 Mb)in L;destruct(YAB _ _ _ _(dec_clock b)mid array fp sp val(proj1 Mb)Pb Oa L Run)as(-> & Space & Pm & Om & Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Qa2.Ybw(strlit "bo")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);change(globals(set_locals ls(dec_clock b)))with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid))in *.
assert(Wrote:evaluate(Yfgi,bound)=(None,d))by(inversion Ed;subst;assumption).
assert(V:Ya bound(strlit "txs")array)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbE bound d _(loc "txs")_ array(Ydy bound _ _ 24 Gb)V Wrote)as(D & Value & _).
destruct(Ybi _ _ _ _ Wrote)as(Ld & Gd).
exists bo,array,n,top;split;[exists s;exact(conj Begin(proj1 P))|];split;[unfold Ya;rewrite Ld;exact V|];split;[unfold Ya;rewrite Ld;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ntx|].
split;[rewrite Gd;exact Gb|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Wrote));exact D|split;[exact Value|split;[exact Gap|split;[exact Space|split;[unfold Yo;rewrite Gd;exact(proj1 Pm)|exact(proj1(proj2 Om))]]]]]].
Qed.
End QJF.

Module Qgs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae QaZ.
Import QbR QdB QcJ.
Import extra.
Import option.
Import asm.
Import QaB Qas7 QhD QO4 QcE Qc7 QabV Qci Qbu Qd5 QaJ QaY.
Lemma Yeq6 {F} (s t:state 64 F)hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(YafQ,s)=(None,t) ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\
YaL t(Yaa hp(n2w 120))fp sp /\YbK(Yaa hp(n2w 120))fp sp /\
w2n hp+120<=w2n(Yaa hp(n2w 120)) /\memory t=memory s.
Proof.
intros M P O E;unfold YafQ in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
rewrite(proj1 M)in E;cbn[option.OPTION_BIND]in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
destruct(YAB _ _ _ _(dec_clock s)z hp fp sp _(proj1 M)P O L B)as(-> & Room & Ptr & Ok & Mem).
split;[cbn[set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exact(Ycpf(set_locals(locals s)z) (strlit "be") (ValWord hp)_ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ptr).
- split;[exact Ok|split;[exact Room|exact Mem]].
Qed.

Definition environment_stores:=match Yall with Seq _ q=>q|_=>panLang.Skip end.
Definition Yeh9:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[Var Global(strlit "be");panLang.Const(n2w 120)].
Definition YcO3(p:prog 64):=forall F(s t:state 64 F)be,mapped s ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->evaluate(p,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n be ->memory t a=memory s a.
Lemma YfUn off e:off<120 ->YcO3(panLang.Store(be_address off)e).
Proof. intros K F s t be M B Fit Run;split;[exact(proj2(Ybi _ _ _ _ Run))|].
intros a Low;apply(Ysh s t(be_address off)e(be+n2w off)%w(w2n be)M(Yero s be off B));[rewrite Yq by lia;lia|exact Run|lia]. Qed.
Lemma YiCK p q:YcO3 p ->YcO3 q ->YcO3(Seq p q).
Proof. intros P Q F s t be M B Fit Run;destruct(Ya3 _ _ _ _ Run)as(u & X & Y).
destruct(P F s u be M B Fit X)as(G & W);destruct(Q F u t be(YP _ _ _ _ X M)ltac:(rewrite G;exact B)Fit Y)as(G' & W').
split;[congruence|intros a Low;rewrite W',W by exact Low;reflexivity]. Qed.
Definition YbGg:=before_mark(Ylj "execute_block")environment_stores.
Lemma YiCI:YcO3 YbGg.
Proof. repeat first[apply YiCK|apply YfUn;lia|solve[intros F s t be M B Fit E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;auto]]. Qed.
Theorem YaMq {F}(s t:state 64 F)be fp sp:mapped s ->YaL s be fp sp ->YbK be fp sp ->
evaluate(before_mark(Ylj "execute_block")Yo0,s)=(None,t) ->
forall a,w2n a+8<=w2n be ->memory t a=memory s a.
Proof.
intros M P O Run a Low.
change(evaluate(Seq panLang.Skip(Seq YafQ(Seq Yeh9 YbGg)),s)=(None,t))in Run.
destruct(Ya3 _ _ _ _ Run)as(i & S & R);rewrite evaluate_eqn in S;injection S as <-.
destruct(Ya3 _ _ _ _ R)as(b & Alloc & Rest).
destruct(Ya3 _ _ _ _ Rest)as(c & Clear & Writes).
destruct(Yeq6 s b be fp sp M P O Alloc)as(B & _ & _ & Fit & Mem).
assert(Mb:=YP _ _ _ _ Alloc M).
destruct(YbI _ _ _ _ _ Clear Logic.I)as(vs & pc & ls & sh & val & mid & Args & Look & Body & _ & ->).
cbn[OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
destruct(Y2T b mid 120 be pc ls sh val ltac:(vm_compute;reflexivity)eq_refl(proj1 Mb)Look(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yaa be(n2w 120)));lia)Body)as(G & W).
destruct(YiCI F(set_locals(locals b)mid)t be(YP _ _ _ _ Clear Mb)ltac:(change(FLOOKUP(globals mid)(strlit "be")=Some(ValWord be));rewrite G;exact B)ltac:(pose proof(w2n_lt(Yaa be(n2w 120)));lia)Writes)as(_ & Win).
rewrite Win by exact Low;change(memory mid a=memory s a);rewrite W,Mem;[reflexivity|left;lia].
Qed.
End Qgs.

Module QaOx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qao Qch Qax Qb0 QbyQ QcR Qc2.
Import QaB QJF QaZ Ql7.
Definition Ycmo:=path_mark[declaration_tail;declaration_tail](path_mark allocation_route YbCm).
Definition YbYH(f:mlstring):=bool_decide(f=strlit "execute_block").
Definition Yb49(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>YbYH f &&negb(bool_decide(p=YoP))|_=>false end.
Example execute_entry_origins:
forallb(YqF Ycmo YbYH)(functions guestAst)=true /\
forallb(YaE(YhI Ycmo Yl2)(fun _=>true))(functions guestAst)=true /\
forallb(YaE Yb49(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;try reflexivity;match goal with |-context[?d(?left = ?right)] => let P := constr:(left = right)in destruct(d P);[reflexivity|congruence]end. Qed.
Lemma YdIy p args:YJ p(strlit "execute_block")args ->
Yb49 p=false ->p=YoP /\args=[loc "si";loc "hdr"].
Proof.
destruct p;cbn[YJ];try contradiction;intros[-> <-]Check;
unfold Yb49,YbYH in Check;change(bool_decide(strlit "execute_block"=strlit "execute_block"))with true in Check;rewrite Bool.andb_true_l in Check;
apply Bool.negb_false_iff in Check;apply bool_decide_spec in Check;first[discriminate Check|split;[exact Check|injection Check;auto]].
Qed.
End QaOx.

Module QaGT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae QaZ.
Import QbR QdB QcJ.
Example count_read_path:unique_route[declaration_tail;declaration_tail] (path_mark allocation_route YbCm)Yjd Yaq /\
slot_route(strlit "ntx")[seq_second;binding_tail;seq_second](Seq YpV YrY)=true.
Proof. split.
- vm_compute;repeat split;reflexivity.
- reflexivity.
Qed.
End QaGT.

Module Qgq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae QaZ.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Definition YiFf(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Definition Yzu:=Seq YoP YamO.
Definition Ya0T:=spine_route(Ylj "execute_block")Yo0.
Definition Y0E:=spine_route(Ylj "execute_block")Yall.
Example execute_from_setup:
unique_route[seq_first]YiFf Yzu YoP /\
unique_route Ya0T(Ylj "execute_block")Yo0 Yzu /\
spine_check Ya0T(Ylj "execute_block")(Ylj "execute_block")Yo0=true /\
slot_route(strlit "si")Y0E Yall=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qgq.

Module QaNQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae QaZ.












Lemma Yhwx {F}(start head:state 64 F):reached QG.entry_call start YeU head ->
Yal tx_guard head=true ->reached QG.entry_call start Yd1(dec_clock head) /\
forall u,evaluate(Yd1,dec_clock head)=(None,u) ->reached QG.entry_call start YeU u.
Proof.
intros Site G;unfold Yal in G;destruct(eval head tx_guard)as[[[w]| | ]|]eqn:E;try discriminate G.
apply Bool.andb_true_iff in G as(Nz & Tick);apply Bool.negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(W:w<>n2w 0)by(intro Eq;subst;discriminate Nz).
split;[eapply reached_child;[exact Site|eapply while_body_run;eassumption]|intros u Run;eapply reached_child;[exact Site|eapply while_next_run;[exact E|exact W|exact Tick|exact Run|now left]]].
Qed.
End QaNQ.

Module QM2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QdC QcB Qam QlL.
Import Qmb.
Definition YaAD(p:prog 64):=match p with Dec k _ _(Dec r _ _ _) =>bool_decide(k=strlit "tx") && bool_decide(r=strlit "rc")|_=>false end.
Example decoder_entry_external:forallb(YaE YaAD YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_entry_after_entry:forallb(YaE YaAD Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decoder_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
Ygw start ->reached QG.entry_call start Ypd u ->Y7 u.
Proof.
intros M B Saved Site;destruct(YhG _ M B(YhK _(proj1 M)Saved))as(Standalone & Pairs).
refine(YkX YaAD start u Ypd 0 decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QM2.

Module QcgD.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import QaL Q38.
Lemma Ydjs(tx a:word 64)d:
w2n tx+400<=dimword 64 ->w2n a+8<=w2n tx ->d<400 ->a<>(tx+n2w d)%w.
Proof. intros Fit Low Small Eq;subst a;rewrite Yq in Low by lia;lia. Qed.

Lemma Ygcd {F} (s t:state 64 F)tx hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->evaluate(YbS4,s)=(None,t) ->
forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Low.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbS7,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YemJ(set_locals ls(dec_clock s))mid _ hp fp sp M P O Call)as(Frame & p & n & ws & -> & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdBi _ _ _ _ _ Tb Pair Body)as(_ & _ & _ & Clean).
change(memory last a=memory s a);rewrite(Clean a);try(apply Ydjs;[pose proof(w2n_lt hp);lia|exact Low|lia]).
apply(Frame(Yij a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
End QcgD.

Module Qb17.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qae Qat QcN QhJ Qa2 QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53.
Import QboB Qdl QfZ QnG Qbc Qg1 ProtectedGlobal QaP QU Qd3.
Definition blob_row:=Yb2M guestFn_decode_blob_hashes.
Definition YauI:exp 64:=RField 1(loc "lst").
Definition YbCW:=While(Cmp asm.Lower(loc "i")YauI)blob_row.
Lemma YhK7 {F} (s t:state 64 F)buf i a:
code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "i")i ->
w2n buf+32*w2n i+32<=dimword 64 ->w2n a+8<=w2n buf ->
evaluate(blob_row,s)=(None,t) -> globals t=globals s /\memory t a=memory s a.
Proof.
intros C Buf Idx Room Below E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YbrM L)as ->.
pose proof(YdvJ(set_locals ls(dec_clock s))_ _ C Call)as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(Ya3 _ _ _ _ Body)as(u & Copy & Advance);destruct(YcU _ _ _ _ Advance)as(x & _ & ->).
assert(B:Ya start(strlit "buf")buf)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(I:Ya start(strlit "i")i)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Idx).
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
assert(Addr:w2n(Ygh buf i 32)=w2n buf+32*w2n i).
{ unfold Ygh,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32;rewrite(N.mod_small(w2n i*32))by lia;rewrite N.mod_small by lia;lia. }
pose proof(QfZ.copy_call_range start u(indexed_address(strlit "buf")(strlit "i")32) (loc "h") (Const(n2w 32))
(Ygh buf i 32)32 Cs(Yud _ _ _ _ _ _ B I)eq_refl ltac:(vm_compute;reflexivity)ltac:(rewrite Addr;lia)Copy)as[_ Clean].
lazymatch type of Copy with evaluate(?pr,_)=_=>pose proof(Qik.globals_check_sound _ YzT pr eq_refl start u _ Cs Copy)as G end.
split;[exact(eq_trans G(f_equal snd Data))|exact(eq_trans(Clean a ltac:(left;rewrite Addr;lia)) (f_equal(fun mg=>fst mg a)Data))].
Qed.

Lemma YhK0 {F} (s t:state 64 F)buf i count a:
code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "i")i ->
eval s YauI=Some(ValWord count) ->w2n buf+32*w2n count<=dimword 64 ->
w2n a+8<=w2n buf ->evaluate(YbCW,s)=(None,t) ->globals t=globals s /\ memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i -> C Buf I Count Room Below E;unfold YbCW in E;rewrite evaluate_eqn in E;cbn[evaluate_body loc eval]in E;rewrite I in E;fold(eval s YauI)in E;rewrite Count in E.
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n count))as[Lt|Ge];[|injection E as <-;auto].
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(blob_row,dec_clock s))as[[res|]u]eqn:Step.
{ pose proof(Ywh blob_row eq_refl _ _ _ Step)as Flow;destruct res;contradiction || discriminate E. }
destruct(YhK7(dec_clock s)u buf i a C Buf I ltac:(lia)Below Step)as[G Mem].
pose proof(YhS(strlit "i")blob_row 1 eq_refl(dec_clock s)i I)as Next;rewrite Step in Next.
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite(QaP.Ybl(strlit "buf")blob_row eq_refl _ _ _ Step Logic.I);exact Buf).
assert(Cu:eval u YauI=Some(ValWord count)).
{ change(eval(dec_clock s)YauI=Some(ValWord count))in Count;cbn[YauI loc eval]in Count|-*.
rewrite(QaP.Ybl(strlit "lst")blob_row eq_refl _ _ _ Step Logic.I);exact Count. }
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock set_clock dec_clock]in Used.
destruct(IH(clock u)ltac:(lia)u t _ eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Bu Next Cu Room Below E)as[G' Mem'].
exact(conj(eq_trans G' G)(eq_trans Mem' Mem)).
Qed.

Definition YdjK:prog 64:=panLang.Return(panLang.RStruct[loc "buf";YauI]).
Theorem YhKQ {F} (s t:state 64 F)ret hp fp sp a:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->w2n a+8<=w2n hp ->
evaluate(Yh guestFn_decode_blob_hashes,s)=(Some(panSem.Return ret),t) ->
exists p count next,ret=panSem.RStruct[ValWord p;ValWord count] /\w2n hp<=w2n p /\
w2n p+32*w2n count<=w2n next /\YaL t next fp sp /\YbK next fp sp /\memory t a=memory s a.
Proof.
intros M P0 O0 Low E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & slices & mid & last & A & L & Call & Body & ->).
assert(Fn:FLOOKUP Yi YaEh=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YazW(set_locals ls(dec_clock s))mid _ _ _ _ M P0 O0 Call)as(n & -> & Bnd & Start & At & Ord & (_ & _ & SlicesLow) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(C:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & pc' & ls' & sh & array & allocated & last' & Args & Look & Alloc & Tail & ->).
change(OPT_MMAP(eval bound)[Panop Mul[YauI;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;destruct(eval bound YauI)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as <-.
assert(Eq:eval bound YauI=Some(ValWord n))by(unfold bound,YauI,loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as <-.
rewrite C in Look;set(p:=Yaa hp(n2w(w2n count*16)))in *.
destruct(YAB _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> & Room & Ptr & Ok & AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & end_ & [= <-] & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq YbCW YdjK,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@Yabt F(fun _=>False)YbCW)by(intros st fin val Q;exact(Ywh YbCW eq_refl _ _ _ Q)).
destruct(Ydl YbCW YdjK entry end_ ret No B)as(finish & Loop & Done).
assert(P:Ya entry(strlit "buf")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

assert(MapB:mapped bound)by exact(YP _(set_locals ls(dec_clock s))_ _ Call M).
assert(Map:mapped entry)by exact(YP _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry YauI=Some(ValWord count))by(unfold YauI,loc in *;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
assert(Pf:Ya finish(strlit "buf")p)by(unfold Ya;rewrite(QaP.Ybl(strlit "buf")YbCW eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish YauI=Some(ValWord count)).
{ unfold YauI,loc in *;cbn[eval]in Cnt |- *;rewrite(QaP.Ybl(strlit "lst")YbCW eq_refl _ _ _ Loop Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
pose proof(Yuw _ _ _ _ Done)as V;cbn[YdjK eval OPT_MMAP loc]in V;fold(eval finish YauI)in V;rewrite Pf,Nf in V;injection V as <-.
assert(Size:w2n(count*n2w 32)%w=w2n count*32).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*32<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room.
pose proof(w2n_lt(Yaa p(count*n2w 32)%w))as Max.
destruct(YhK0 entry finish p(n2w 0)count a(proj1 Map)P I Ne ltac:(lia)ltac:(lia)Loop)as(G & Stable).
assert(Mem:Yx end_=Yx finish).
{ rewrite evaluate_eqn in Done;cbn[YdjK evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_ <=? _)in Done;[injection Done as _ <-;reflexivity|discriminate Done]. }
exists p,count,(Yaa p(count*n2w 32)%w);split;[reflexivity|split;[lia|split;[lia|split;[|split;[exact Ok|]]]]].
- change(YaL end_(Yaa p(count*n2w 32)%w)fp sp);unfold YaL;rewrite(f_equal snd Mem : globals end_=globals finish),G;exact Ptr.
- change(memory end_ a=memory s a);rewrite(f_equal fst Mem:memory end_=memory finish),Stable.
change(memory allocated a=memory s a);rewrite AllocMem;apply SlicesLow;lia.
Qed.
End Qb17.

Module QbNl.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53.
Theorem YeLO {F} (s t:state 64 F)hp fp sp tx tag:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "tx")tx ->
Ya s(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(YIB,s)=(None,t) ->
YbID t tx hp fp sp.
Proof.
intros M P O Tx Tag Nonzero Before E;unfold YIB in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Tag in E.
cbn[ValWord asm.word_cmp]in E;rewrite(bool_decide_eq_false_2 _ Nonzero)in E.
change(evaluate(Yceu,s)=(None,t))in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M)in L.
assert(Pre:QsL.framed(set_locals ls(dec_clock s)) (set_locals ls(dec_clock s))hp fp sp)by
(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YcWj _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_ & _ & Pm & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
exact(Yd6S bound last _ _ _ _(YP _(set_locals ls(dec_clock s))_ _ Call M)Pm O Tb Before Body).
Qed.





Import Q38 QaP.
Lemma YbLc {F} (s:state 64 F)tag value arm:
Ya s(strlit "t")tag ->tag<>value ->
evaluate(If(Cmp asm.Equal(Var Local(strlit "t"))(Const value))arm Skip,s)=(None,s).
Proof.
intros T Other;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite T;cbn[ValWord asm.word_cmp].
rewrite(bool_decide_eq_false_2 _ Other);change(evaluate(Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity.
Qed.
End QbNl.

Module QbR0.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qae Qat QcN QhJ Qa2 QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN.
Import Q53.
Import QboB Qdl QfZ QnG Qbc Qg1 ProtectedGlobal QaP QU Qd3.
Import Qb17 Q38 Qafq QbU.
Definition YhKV:prog 64:=Seq(Store(Ycda 256)(RField 0(loc "bh")))
(Seq(Store(Ycda 264)(RField 1(loc "bh")))(Assign Local(strlit "k")(increment(strlit "k")(n2w 2)))).
Lemma YhKW {F} (s t:state 64 F)tx p n a:
Ya s(strlit "tx")tx ->FLOOKUP(locals s)(strlit "bh")=Some(panSem.RStruct[ValWord p;ValWord n]) ->
a<>(tx+n2w 256)%w ->a<>(tx+n2w 264)%w ->evaluate(YhKV,s)=(None,t) ->
globals t=globals s /\memory t a=memory s a.
Proof.
intros Tx Pair N1 N2 E;destruct(Ya3 _ _ _ _ E)as(u & A & Tail);destruct(Ya3 _ _ _ _ Tail)as(v & B & End).
destruct(YcU _ _ _ _ End)as(x & _ & ->).
destruct(Ybi _ _ _ _ A)as(Lu & Gu);destruct(Ybi _ _ _ _ B)as(_ & Gv).
assert(V:eval s(RField 0(loc "bh"))=Some(ValWord p))by(cbn[eval loc];rewrite Pair;reflexivity).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Lu;exact Tx).
assert(W:eval u(RField 1(loc "bh"))=Some(ValWord n))by(cbn[eval loc];rewrite Lu,Pair;reflexivity).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Tx)V A)as(_ & _ & Af).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Tu)W B)as(_ & _ & Bf).
exact(conj(eq_trans Gv Gu)(eq_trans(Bf a N2)(Af a N1))).
Qed.
Theorem YcI3 {F} (s t:state 64 F)cell tx:
mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "t")(n2w 3) ->
(forall d,224<=d<=264 ->cell<>(tx+n2w d)%w) -> evaluate(YY5,s)=(None,t) ->
Yaot s t cell.
Proof.
intros M Tx Tag Outside E hp fp sp Ptr O Low.
change(evaluate(If(Cmp asm.Equal(loc "t")(Const(n2w 3)))(match YY5 with If _ a _=>a|_=>Skip end)Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval loc]in E;rewrite Tag in E.
change(evaluate(match YY5 with If _ a _=>a|_=>Skip end,s)=(None,t))in E.
destruct(Ya3 _ _ _ _ E)as(a & Scalar & Tail).
destruct(Ya3 _ _ _ _ Tail)as(b & Put & Rest).
destruct(Ye74 _ _ _ _(proj1 M)Tx Scalar)as(Ta & MG & val & V & Len).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(proj1(Ybi _ _ _ _ Put));exact Ta).
assert(Gb:globals b=globals s)by exact(eq_trans(proj2(Ybi _ _ _ _ Put))(f_equal snd MG)).
assert(Mb:mapped b)by exact(YP _ _ _ _ Put(YP _ _ _ _ Scalar M)).
assert(CleanB:memory b cell=memory s cell).
{ change(evaluate(Ya9E 224,a)=(None,b))in Put;unfold Ya9E,Ycda in Put;rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put;rewrite(Ybc _ _ _ _ Ta),V in Put.
cbn[ValWord]in Put;destruct(mem_stores(tx+n2w 224)%w(flatten val) (memaddrs a) (memory a))as[m|]eqn:Write;[injection Put as <-|discriminate Put].
cbn[set_memory memory];rewrite(YBi _ _ _ _ _ _(YeN6 tx 224(flatten val)cell ltac:(rewrite Len;intros;apply Outside;lia))Write);exact(f_equal(fun mg=>fst mg cell)MG). }
destruct(Yhj _ _ _ _ _ _ _ Rest)as(vs & pc & ls & rt & val' & mid & last & _ & L & Call & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(bl:=st)in * end.
assert(Mbl:mapped bl)by exact(YP _(set_locals ls(dec_clock b))_ _ Call Mb).
assert(Pb:YaL b hp fp sp)by(unfold YaL;rewrite Gb;exact Ptr).
rewrite(proj1 Mb)in L;destruct(Yc2M(strlit "tx_list_item")_ _ _ _(set_locals ls(dec_clock b))mid _ cell ltac:(unfold prefix_callee;apply bool_decide_spec;auto)L Mb Call hp fp sp Pb O Low)
as(q & Pq & Oq & Grow & CleanL).
destruct(Yhj _ _ _ _ _ _ _ Body)as(args & fn & ls' & sh & pair & z & u & _ & Look & Decode & Writes & ->).
assert(Fn:FLOOKUP Yi(strlit "decode_blob_hashes")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_blob_hashes,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mbl)Fn Look)as ->.
destruct(YhKQ(set_locals ls'(dec_clock bl))z pair q fp sp cell Mbl Pq Oq ltac:(lia)Decode)
as(p & n & next & -> & Mid & End & Pz & Oz & CleanD).
lazymatch type of Writes with evaluate(_,?st)=_=>set(bh:=st)in * end.
assert(TxH:Ya bh(strlit "tx")tx)by(unfold bh,bl,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Pair:FLOOKUP(locals bh)(strlit "bh")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bh;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YhKW bh u tx p n cell TxH Pair(Outside 256 ltac:(lia))(Outside 264 ltac:(lia))Writes)as[Gu Cu].
exists next;split;[change(YaL u next fp sp);unfold YaL;rewrite Gu;exact Pz|split;[exact Oz|split;[lia|]]].
exact(eq_trans Cu(eq_trans CleanD(eq_trans CleanL CleanB))).
Qed.

Import QbNl.
Lemma YjgP {F} (s t:state 64 F)tx hp fp sp:
mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "t")(n2w 3) ->w2n tx+400<=w2n hp ->
YbID s tx hp fp sp ->evaluate(YY5,s)=(None,t) ->YbID t tx hp fp sp.
Proof.
intros M Tx Tag Before(p & n & ws & B & Nn & Len & Size & Stored & next & Ptr & Ord & Start & Region)E.
assert(Preserve:forall cell,w2n cell+8<=w2n next ->(forall d,224<=d<=264 ->cell<>(tx+n2w d)%w) ->
exists q,YaL t q fp sp /\YbK q fp sp /\w2n next<=w2n q /\memory t cell=memory s cell).
{ intros cell Low Outside;exact(YcI3 s t cell tx M Tx Tag Outside E next fp sp Ptr Ord Low). }
assert(Field:forall k,k<224 ->exists q,YaL t q fp sp /\YbK q fp sp /\w2n next<=w2n q /\Yj t tx k=Yj s tx k).
{ intros k K;apply Preserve.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros d Hd Eq;apply(proj1(Ydg tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in Eq;lia. }
destruct(Field 208 ltac:(lia))as(q & Q & Ok & Grow & F1);destruct(Field 216 ltac:(lia))as(_ & _ & _ & _ & F2).
exists p,n,ws;split;[congruence|split;[congruence|split;[exact Len|split;[exact Size|split]]]].
- apply(YbAp(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j)ltac:(rewrite Id;lia))as(Lo & Hi).
assert(Ne:forall d,224<=d<=264 ->YkF p(n2w j)<>(tx+n2w d)%w)by(intros d D Eq;rewrite Eq in Lo;rewrite Yq in Lo by(pose proof(w2n_lt hp);lia);lia).
destruct(Preserve _ Hi Ne)as(_ & _ & _ & _ & Clean);exact Clean.
- exists q;split;[exact Q|split;[exact Ok|split;[lia|intros j J;specialize(Region j J);lia]]].
Qed.
End QbR0.

Module QaHR.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qae Qat QcN QhJ Qa2 QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN.
Import Q53.
Import QboB Qdl QfZ QnG Qbc Qg1 ProtectedGlobal QaP QU Qd3.
Import Qb17 Q38 Qafq QbU.
Import QbR0 QbNl.
Definition YanQ {F} (s:state 64 F)tx:=exists p n ws,
Yj s tx 208=panSem.Word p /\Yj s tx 216=panSem.Word n /\
list.LENGTH ws=w2n n /\slots ws<=92274688 /\stored_widths(memory s)p 0 ws /\Yhgi s tx p n /\
(forall j,w2n j<w2n n ->w2n tx+400<=w2n(YkF p j)).


Lemma YkXX {F} (s t:state 64 F)tx:Yx t=Yx s ->
YanQ s tx ->YanQ t tx.
Proof. intro MG;unfold YanQ,Yhgi,YaL,Yj;
rewrite(f_equal fst MG:memory t=memory s),(f_equal snd MG:globals t=globals s);auto. Qed.

Lemma YlEz {F} (pre post last:state 64 F)ret hp fp sp tx tag:
mapped pre ->YaL pre hp fp sp ->YbK hp fp sp ->
Ya pre(strlit "tx")tx ->Ya pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->
evaluate(YIB,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->
ret=ValWord tx /\YanQ last tx.
Proof.
intros M P O Tx Tag Typed Size Arm Run.
pose proof(YeLO _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm)as Table.
pose proof(YP _ _ _ _ Arm M)as Mp.
assert(Tp:Ya post(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")YIB eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:Ya post(strlit "t")tag)by(unfold Ya;rewrite(QaP.Ybl(strlit "t")YIB eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in Run;destruct(YaB YY5 _ _ _ _ eq_refl Run)as(b & Blob & Tail).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")YY5 eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:Ya b(strlit "t")tag)by(unfold Ya;rewrite(QaP.Ybl(strlit "t")YY5 eq_refl _ _ _ Blob Logic.I);exact Tagp).
assert(B:YbID b tx hp fp sp).
{ destruct(classical_dec(tag=n2w 3))as[->|Other];[exact(YjgP _ _ _ _ _ _ Mp Tp Tagp Size Table Blob)|].
assert(SkipB:evaluate(YY5,post)=(None,post))by(apply(YbLc post tag(n2w 3));assumption);rewrite SkipB in Blob;injection Blob as <-;exact Table. }
destruct(YaB Y9p _ _ _ _ eq_refl Tail)as(z & Auth & Done).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")Y9p eq_refl _ _ _ Auth Logic.I);exact Tb).
pose proof(YP _ _ _ _ Blob Mp)as Mb.
assert(Z:YbID z tx hp fp sp).
{ destruct(classical_dec(tag=n2w 4))as[->|Other];[exact(YhFz _ _ _ _ _ _ Mb Tb Tagb Size B Auth)|].
assert(SkipA:evaluate(Y9p,b)=(None,b))by(apply(YbLc b tag(n2w 4));assumption);rewrite SkipA in Auth;injection Auth as <-;exact B. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb))as Cz.
destruct(Ylcc z last tx hp fp sp ret Cz Tz Size Z Done)as(Val & _ & p & n & ws & Base & Count & Len & Bound & Stored).
destruct Z as(p0 & n0 & ws0 & P0 & N0 & _ & _ & _ & next & Ptr & Ord & Start & Region).
assert(Field:forall k,k<288 ->Yj last tx k=Yj z tx k).
{ intros k K;eapply(proj2(Yby8 z last tx ret(tx+n2w k)%w _ Cz Tz Done)).
Unshelve. intros d D Eq;apply(proj1(Ydg tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in Eq;lia. }
rewrite(Field 208 ltac:(lia)),P0 in Base;injection Base as <-.
rewrite(Field 216 ltac:(lia)),N0 in Count;injection Count as <-.
split;[exact Val|exists p0,n0,ws;split;[rewrite Field by lia;exact P0|split;[rewrite Field by lia;exact N0|split;[exact Len|split;[exact Bound|split;[exact Stored|]]]]]].
split;[|intros j J;specialize(Region j J);lia].
exists next,fp,sp;split;[unfold YaL;rewrite(Ye70 _ _ _ _ Cz Tz Done);exact Ptr|split;[exact Ord|split;[lia|intros;apply Region;assumption]]].
Qed.
End QaHR.

Module Qb8D.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qae Qat QcN QhJ Qa2 QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN.
Import Q53.
Import QboB Qdl QfZ QnG Qbc Qg1 ProtectedGlobal QaP QU Qd3.
Import Qb17 Q38 Qafq QbU.
Import QbR0 QbNl QaHR Qmb.
Lemma Yflp {F} (s t:state 64 F):
evaluate(YIB,s)=(None,t) ->exists tag,Ya s(strlit "t")tag.
Proof.
unfold YIB;rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(locals s)(strlit "t"))as[[[w]| |]|]eqn:T;try discriminate.
intros _;exists w;exact T.
Qed.
End Qb8D.

Module QbR1.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qdv.
Import QaK0 QiZ Qci QO4 QaDg Qc7 Qfe QaP.
Import alignment.
Definition YalF {F} (pr:prog 64):=forall(s t:state 64 F)tx hp fp sp,
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->
evaluate(pr,s)=(None,t) ->YaL t hp fp sp /\
forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Lemma region_read {F} p:Ylk no_reads p=true ->@YalF F p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(Yf6 _(@YgZ F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaL;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Lemma region_store {F} off e:off<400 ->
@YalF F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Off s t tx hp fp sp M P O T A Room E;split;[unfold YaL;rewrite(proj2(Ybi _ _ _ _ E));exact P|].
intros a Low;eapply(Ysh s t _ _(tx+n2w off)%w(w2n tx)M(Ybc _ _ _ _ T));[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact E|lia].
Qed.
Lemma region_clear {F}:@YalF F(Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]).
Proof.
intros s t tx hp fp sp M P O T A Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & val & mid & Args & L & Run & _ & ->).
cbn[OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
destruct(Y2T s mid 400 tx pc ls sh val ltac:(vm_compute;reflexivity)eq_refl(proj1 M)L A ltac:(pose proof(w2n_lt hp);lia)Run)as(G & Cells).
split;[change(YaL mid hp fp sp);unfold YaL;rewrite G;exact P|].
intros a Low;apply Cells;left;lia.
Qed.
Lemma region_seq {F} p q:QaP.framed tx_key p=true ->
@YalF F p ->@YalF F q ->@YalF F(Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(Ya3 _ _ _ _ E)as(u & Part & End).
destruct(L _ _ _ _ _ _ M P O T A Room Part)as(Pu & Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(Ybl _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _(YP _ _ _ _ Part M)Pu O Tu A Room End)as(Pt & Ct).
split;[exact Pt|intros a Low;rewrite(Ct a Low);apply Cu;exact Low].
Qed.
Lemma YgQh {F} key sh e p:key<>tx_key ->@YalF F p ->@YalF F(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;destruct(YdH _ _ _ _ _ _ E)as(v & u & _ & Run & ->).
apply(IH(set_var key v s)u tx hp fp sp M P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T|exact A|exact Room|exact Run].
Qed.
Lemma region_if {F} e p q:@YalF F p ->@YalF F q ->@YalF F(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Lemma YeYt {F} key f args:@frame_call F f ->
@YalF F(Call(Some(Some(Local,key),None))f args).
Proof.
intros Pure s t tx hp fp sp M P O T A Room E;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & sh & val & mid & _ & L & Run & ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Pre:QsL.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a Low;apply Below;destruct O as(_ & H & H' & _);lia].
Qed.

Theorem YfCM {F}:@YalF F(before_mark(Yfy "lst")YY1).
Proof.
cbv[YY1 YaMt Ybax prefix_target Yfy YDz Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply region_read;reflexivity|apply region_store;vm_compute;reflexivity|apply region_clear|
apply region_seq;[reflexivity| |]|apply region_if|apply YgQh;[discriminate|]|apply YeYt;exact(@YaOc F)].
Qed.

Lemma YfXG {F} f args body rt:
FLOOKUP Yi f=Some(args,(body,rt)) ->
(forall(s t:state 64 F)v,code s=Yi ->evaluate(body,s)=(Some(panSem.Return v),t) ->Yx t=Yx s) ->
@frame_call F f.
Proof.
intros Fn Pure vs pc ls sh L orig s t hp fp sp v(M & O & P & Low & High)E.
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Be & _).
pose proof(Pure _ _ _(proj1 M)E)as Same;unfold Yx in Same;injection Same as Mem G.
split;[exact(YP _ _ _ _ E M)|split;[exact O|split;[unfold YaL;rewrite G;exact P|split]]].
- apply(YdQP _ s _ _ Low);repeat split;try assumption;intros;rewrite Mem;reflexivity.
- intros a H;rewrite Mem;exact(High a H).
Qed.
Import QaU0.
Lemma YcAn {F}:@frame_call F(strlit "tx_scalar_u256").
Proof. eapply(YfXG _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_u256)(Comb[One;One;One;One]));[vm_compute;reflexivity|exact Ye73]. Qed.
Lemma Yc7T {F}:@frame_call F(strlit "tx_scalar_word").
Proof.
assert(S:@frame_call F(strlit "tx_scalar_item")).
{ eapply(YfXG _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_item)(Comb[One;One]));[vm_compute;reflexivity|exact Ye4v]. }
apply(YajG _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)] (Yh guestFn_tx_scalar_word)One);[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_tx_scalar_word body];rlp_frame_effect S.
Qed.
Lemma YcDP {F}:@frame_call F(strlit "tx_to_item").
Proof.
apply(YajG _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_to_item)One);[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_tx_to_item body];rlp_frame_effect(@YXO F).
Qed.
Lemma YcKc {F}:@frame_call F(strlit "tx_bytes_item").
Proof.
apply(YajG _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_bytes_item) (Comb[One;One]));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_tx_bytes_item body];rlp_frame_effect(@YXO F).
Qed.
Lemma YkBM {F} key shape f args q:key<>tx_key ->@frame_call F f ->@YalF F q ->
@YalF F(DecCall key shape f args q).
Proof.
intros Ne Callee IH s t tx hp fp sp M P O T A Room E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Pre:QsL.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm & _ & Q & (_ & _ & Below) & _).
set(bound:=set_var key val(set_locals(locals s)mid))in *.
assert(Tb:Ya bound tx_key tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T).
destruct(IH bound last tx hp fp sp Mm Q O Tb A Room Body)as(Pt & Clean).
split;[exact Pt|intros a Low;change(memory last a=memory s a);rewrite(Clean a Low);apply Below;destruct O as(_ & H & H' & _);lia].
Qed.
Theorem YfCL {F}:@YalF F(before_mark YawL YSW).
Proof.
cbv[YSW YatN YY1 YaMt Ybax prefix_target Yfy YawL YDz Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply region_read;reflexivity|apply region_store;vm_compute;reflexivity|
apply region_seq;[reflexivity| |]|apply region_if|apply YgQh;[discriminate|]|
apply YeYt;first[exact(@Yc7T F)|exact(@YcAn F)|exact(@YbZf F)|exact(@YcDP F)]|
apply YkBM;[discriminate|exact(@YcKc F)|]].
Qed.
End QbR1.

Module Qb8E.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qdv.
Import QaK0 QiZ Qci QO4 QaDg Qc7 Qfe QaP.
Import alignment.
Import QbR1 QaL.
Lemma YgQf {F} mark q(u:state 64 F)p s tx hp fp sp:
caller_path mark q u p s ->@YalF F(before_mark mark p) ->
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->
YaL u hp fp sp /\forall a,w2n a+8<=w2n tx ->memory u a=memory s a.
Proof.
intros Path Check M P O Tx A Room;destruct(YfW _ _ _ _ _ Path)as(t & E & Mg).
destruct(Check _ _ _ _ _ _ M P O Tx A Room E)as(Pt & Cells).
unfold YaL in *;rewrite <-(f_equal snd Mg:globals t=globals u),<-(f_equal fst Mg:memory t=memory u);auto.
Qed.
Theorem YkSK {F} (s t:state 64 F)tx fp sp ret:
mapped s ->YaL s tx fp sp ->YbK tx fp sp ->
evaluate(YDz,s)=(Some(panSem.Return ret),t) ->
exists pre last hp,reached YDz s(Seq YIB after_access)pre /\
evaluate(Seq YIB after_access,pre)=(Some(panSem.Return ret),last) /\
Yx t=Yx last /\Ya pre tx_key tx /\YaL pre hp fp sp /\
YbK hp fp sp /\w2n tx+400<=w2n hp /\
forall frame,owned_below frame tx ->holds frame(memory s) ->holds frame(memory pre).
Proof.
intros M P O E.
destruct(YgP _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a & z & Path1 & R1 & _ & Bind1).
destruct(YfW _ _ _ _ _ Path1)as(at_alloc & Cut & MG).
assert(Pure:Ylk no_reads(before_mark(Yfy "tx")YDz)=true)by reflexivity.
pose proof(eq_trans(eq_sym MG)(Yf6 _(@YgZ F)_ Pure _ _ _(proj1 M)Cut))as Ma0.
assert(Ma:mapped a)by(split;[rewrite(YlG _ _ _ _ R1);apply M|rewrite(YbN _ _ _ _ R1);apply M]).
assert(Pa:YaL a tx fp sp)by(unfold YaL;rewrite(f_equal snd Ma0:globals a=globals s);exact P).
destruct(YAU _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs & pc & ls & rt & v & allocated & z1 & Args & L & _ & Alloc & R2 & Tail).
cbn[OPT_MMAP eval]in Args;injection Args as <-;rewrite(proj1 Ma)in L.
destruct(YAB _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)Pa O L Alloc)as(-> & Room & P1 & O1 & AllocMem).
change(w2n tx+400<=w2n(Yaa tx(n2w 400)))in Room.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 O))))))as Align.
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in * end.
assert(M1:mapped first)by exact(YP _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first tx_key tx)by(unfold first,Ya,tx_key;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgP _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b & z2 & Path2 & Rb & Slots & Bind2).
destruct(YgQf _ _ _ _ _ _ _ _ _ Path2 YfCM M1 P1 O1 T1 Align Room)as(Pb & Low1).
assert(Tb:Ya b tx_key tx)by(unfold Ya,tx_key;rewrite(Slots _(or_introl eq_refl));exact T1).
assert(Mb:mapped b)by(split;[rewrite(YlG _ _ _ _ Rb);apply M|rewrite(YbN _ _ _ _ Rb);apply M]).
destruct(YAU _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args & fn & params & sh & out & mid & z3 & SliceArgs & Look & _ & Slices & R3 & Body).
assert(Fn:FLOOKUP Yi YaEh=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YazW(set_locals params(dec_clock b))mid _ _ _ out Mb Pb O1 Slices)as(n & -> & _ & SliceRoom & P2 & O2 & (_ & _ & Low2) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in * end.
assert(M2:mapped second)by exact(YP _(set_locals params(dec_clock b))_ _ Slices Mb).
assert(T2:Ya second tx_key tx)by(unfold second,Ya,tx_key;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(YgP _ _ _ _ after_slices_path _ _ _ _ _ R3 Body)as(pre & last & Path3 & R & Slots3 & End).
destruct(YgQf _ _ _ _ _ _ _ _ _ Path3 YfCL M2 P2 O2 T2 Align ltac:(lia))as(P3 & Low3).
assert(Tp:Ya pre tx_key tx)by(unfold Ya,tx_key;rewrite(Slots3 _(or_introl eq_refl));exact T2).
exists pre,last,(Yaa(Yaa tx(n2w 400))(n2w(w2n n*16)));split;[exact R|split;[exact End|split]].
- destruct(YrI _ _ _ _ _ Path1 _ _ Bind1)as(end1 & End1 & Mem1);rewrite E in End1;injection End1 as <-.
destruct(YrI _ _ _ _ _ Path2 _ _ Bind2)as(end2 & End2 & Mem2);rewrite Tail in End2;injection End2 as <-.
destruct(YrI _ _ _ _ _ Path3 _ _ End)as(end3 & End3 & Mem3);rewrite Body in End3;injection End3 as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind1)as(vs' & pc' & ls' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as <-;rewrite(proj1 Ma),L in L';injection L' as <- <- <-;rewrite Alloc in Call';injection Call' as <- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind2)as(args' & fn' & params' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
rewrite SliceArgs in A';injection A' as <-.
assert(fn'=Yh guestFn_rlp_list_to_slices)by congruence;assert(params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as <- <-;fold second in Tail';rewrite Body in Tail';injection Tail' as <-.
exact(eq_trans Mem1(eq_trans Mem2 Mem3)).
- split;[exact Tp|split;[exact P3|split;[exact O2|split;[lia|]]]].
intros frame Fitted;apply(YaHi frame tx);[|exact Fitted];intros addr Low.
rewrite(Low3 addr Low);change(memory mid addr=memory s addr);rewrite(Low2 addr ltac:(lia)).
change(memory b addr=memory s addr);rewrite(Low1 addr Low);change(memory allocated addr=memory s addr).
rewrite AllocMem;exact(f_equal(fun mg=>fst mg addr)Ma0).
Qed.
End Qb8E.

Module QcqE.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import QaL Q38.
Import QcgD QbR0 QbNl Qb8D Qb8E.
Lemma YjOh {F} (s t:state 64 F)hp fp sp tx tag:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "tx")tx ->
Ya s(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(YIB,s)=(None,t) ->
forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros M P O Tx Tag Nz Fit E a Low;unfold YIB in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Tag in E.
cbn[ValWord asm.word_cmp]in E;rewrite(bool_decide_eq_false_2 _ Nz)in E.
change(evaluate(Yceu,s)=(None,t))in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M)in L.
assert(Pre:QsL.framed(set_locals ls(dec_clock s)) (set_locals ls(dec_clock s))hp fp sp)by
(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YcWj _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_ & _ & Pm & (_ & _ & Below) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
change(memory last a=memory s a);rewrite(Ygcd bound last _ _ _ _(YP _(set_locals ls(dec_clock s))_ _ Call M)Pm O Tb Fit Body a Low).
apply Below;destruct O as(_ & H & H' & _);lia.
Qed.

Theorem YinS {F} (s t:state 64 F)tx hp fp sp ret a:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->
evaluate(Seq YIB after_access,s)=(Some(panSem.Return ret),t) ->
exists final,YaL t final fp sp /\YbK final fp sp /\w2n hp<=w2n final /\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;destruct(YaB YIB after_access s t ret eq_refl E)as(post & Arm & End).
destruct(Yflp _ _ Arm)as(tag & Tag).
assert(Pass:exists next,YaL post next fp sp /\YbK next fp sp /\w2n hp<=w2n next /\memory post a=memory s a).
{ destruct(classical_dec(tag=n2w 0))as[->|Nz].
- unfold YIB in Arm;rewrite evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite Tag in Arm.
change(evaluate(Skip,s)=(None,post))in Arm;rewrite evaluate_eqn in Arm;injection Arm as <-;exists hp;split;[assumption|split;[assumption|split;reflexivity]].
- destruct(YeLO _ _ _ _ _ _ _ M P O Tx Tag Nz Fit Arm)as(p & n & ws & _ & _ & _ & _ & _ & next & Ptr & Ord & Start & _).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|exact(YjOh _ _ _ _ _ _ _ M P O Tx Tag Nz Fit Arm a Low)]]]. }
destruct Pass as(next & Ptr & Ord & Grow & A).
assert(Away:forall d,d<400 ->a<>(tx+n2w d)%w)by(intros;apply Ydjs;[pose proof(w2n_lt hp);lia|exact Low|assumption]).
assert(Mp:=YP _ _ _ _ Arm M).
assert(Tp:Ya post(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")YIB eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:Ya post(strlit "t")tag)by(unfold Ya;rewrite(QaP.Ybl(strlit "t")YIB eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in End;destruct(YaB YY5 _ post t ret eq_refl End)as(b & Blob & Tail).
assert(B:exists q,YaL b q fp sp /\YbK q fp sp /\w2n next<=w2n q /\memory b a=memory post a).
{ destruct(classical_dec(tag=n2w 3))as[->|Other].
- exact(YcI3 _ _ _ _ Mp Tp Tagp ltac:(intros;apply Away;lia)Blob next fp sp Ptr Ord ltac:(lia)).
- change(evaluate(If(Cmp asm.Equal(loc "t")(Const(n2w 3)))(match YY5 with If _ arm _=>arm|_=>Skip end)Skip,post)=(None,b))in Blob;rewrite(YbLc post tag(n2w 3)_ Tagp Other)in Blob;injection Blob as <-;exists next;split;[assumption|split;[assumption|split;reflexivity]]. }
destruct B as(q & Q & Ok & Gq & MemB).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")YY5 eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:Ya b(strlit "t")tag)by(unfold Ya;rewrite(QaP.Ybl(strlit "t")YY5 eq_refl _ _ _ Blob Logic.I);exact Tagp).
destruct(YaB Y9p Ya9D b t ret eq_refl Tail)as(u & Auth & Sig).
assert(U:exists final,YaL u final fp sp /\YbK final fp sp /\w2n q<=w2n final /\memory u a=memory b a).
{ destruct(classical_dec(tag=n2w 4))as[->|Other].
- exact(YcH3 _ _ _ _(YP _ _ _ _ Blob Mp)Tb Tagb(Away 272 ltac:(lia)) (Away 280 ltac:(lia))Auth q fp sp Q Ok ltac:(lia)).
- unfold Y9p,Yd1z in Auth;rewrite(YbLc b tag(n2w 4)_ Tagb Other)in Auth;injection Auth as <-;exists q;split;[assumption|split;[assumption|split;reflexivity]]. }
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")Y9p eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mu:=YP _ _ _ _ Auth(YP _ _ _ _ Blob Mp)).
destruct U as(final & Pf & Ofn & Growth & U);exists final;split;[unfold YaL;rewrite(Ye70 _ _ _ _(proj1 Mu)Tu Sig);exact Pf|split;[exact Ofn|split;[lia|]]].
rewrite(proj2(Yby8 _ _ _ _ a ltac:(intros;apply Away;lia) (proj1 Mu)Tu Sig)),U,MemB,A;reflexivity.
Qed.
End QcqE.

Module QaU6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae QaZ.
Import QaNQ QM2 QcqE Qb8E Q53 Qm6 QsL ProtectedGlobal Qa2 QaP QQ.
Import QaC Qb0 Qay QaH Qaa.


Local Lemma normal_entry_checks {F} key sh f args tail(s t:state 64 F)vs body ls rt val z:
evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
QJ.entry_call s f args body ls rt /\shape_of val=sh /\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,L in E.
destruct(clock s=?0)eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_ && _)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X & Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
End QaU6.

Module QGl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae QaZ.
Import QaNQ QM2 QcqE Qb8E Q53 Qm6 QsL ProtectedGlobal Qa2 QaP QQ.
Theorem Yau9 {F}(s t:state 64 F)tx fp sp ret a:
mapped s ->YaL s tx fp sp ->YbK tx fp sp ->w2n a+8<=w2n tx ->
evaluate(Ypd,s)=(Some(panSem.Return ret),t) ->
exists final,YaL t final fp sp /\YbK final fp sp /\w2n tx+400<=w2n final /\memory t a=memory s a.
Proof.
intros Ms P O Low Run.
destruct(YhiS _ _ _ Ms Run)as(entry & finish & Call & Me & Mi & Mo).
assert(Pe:YaL entry tx fp sp)by(unfold YaL;rewrite(f_equal snd Mi:globals entry=globals s);exact P).
destruct(YkSK _ _ _ _ _ _ Me Pe O Call)as(pre & last & hp & At & Tail & Mg & Tx & Pp & Op & Fit & Frame).
pose proof(path_mapped _ _ _ _ Me At)as Mp.
destruct(YinS _ _ _ _ _ _ _ a Mp Pp Op Tx Fit Low Tail)as(final & Pf & Ofn & Grow & Clean).
assert(Head:holds(Yij a(memory s a))(memory pre)).
{ apply Frame;[intros addr ->;exact Low|exact(f_equal(fun x=>fst x a)Mi)]. }
exists final;split;[unfold YaL;rewrite(f_equal snd Mo:globals t=globals finish),(f_equal snd Mg:globals finish=globals last);exact Pf|].
split;[exact Ofn|split;[lia|rewrite(f_equal fst Mo:memory t=memory finish),(f_equal fst Mg:memory finish=memory last),Clean;exact Head]].
Qed.
End QGl.

Module QaTF.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import QaL Q38.
Import QcgD QbR0 QbNl Qb8D Qb8E.
Import QGl Qmb QiZ Qcv.
Definition Ya7r {F}(orig s:state 64 F)(floor fp sp:word 64):=mapped s /\
exists hp,YaL s hp fp sp /\YbK hp fp sp /\w2n floor<=w2n hp /\
forall a,w2n a+8<=w2n floor ->memory s a=memory orig a.
Definition Ya7m {F}(p:prog 64):=forall(orig s t:state 64 F)floor fp sp r,
Ya7r orig s floor fp sp ->evaluate(p,s)=(r,t) ->successful r ->Ya7r orig t floor fp sp.
Definition prefix_call {F} f:=forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi f vs=Some(p,(ls,rt)) ->
forall(orig s t:state 64 F)floor fp sp ret,Ya7r orig s floor fp sp ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->Ya7r orig t floor fp sp.
Lemma prefix_read {F} p:@Y1L F p ->@Ya7m F p.
Proof.
intros Read orig s t floor fp sp r(M & hp & P & O & G & Cells)E _.
pose proof(Read _ _ _(proj1 M)E)as Mg;split;[exact(YP _ _ _ _ E M)|exists hp].
split;[unfold YaL;rewrite(f_equal snd Mg:globals t=globals s);exact P|].
split;[exact O|split;[exact G|intros a Low;rewrite(f_equal fst Mg:memory t=memory s);apply Cells,Low]].
Qed.
Lemma prefix_seq {F} p q : @Ya7m F p -> @Ya7m F q -> @Ya7m F(Seq p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:A;destruct o;[injection E as <- <-;exact(P _ _ _ _ _ _ _ Pre A ok)|exact(Q _ _ _ _ _ _ _(P _ _ _ _ _ _ _ Pre A Logic.I)E ok)].
Qed.
Lemma YkdC {F} key shape e p : @Ya7m F p -> @Ya7m F(Dec key shape e p).
Proof.
intros P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[o u]eqn:A;injection E as <- <-.
match type of A with evaluate(_,?st)=_=>exact(P orig st u hp fp cap o Pre A ok)end.
Qed.
Lemma Ykdq {F} key shape fn args p :
@prefix_call F fn -> @Ya7m F p -> @Ya7m F(DecCall key shape fn args p).
Proof.
intros Read P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;contradiction].
rewrite(proj1(proj1 Pre))in E;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:B;[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:A;injection E as <- <-.
pose proof(Read _ _ _ _ L orig(set_locals ls(dec_clock s))z hp fp cap _ Pre B)as Post.
match type of A with evaluate(_,?st)=_=>exact(P orig st u hp fp cap o Post A ok)end.
Qed.
Lemma Ykee {F} g p : @Ya7m F p -> @Ya7m F(While g p).
Proof.
intros P orig s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[|injection E as <- <-;exact Pre].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;contradiction|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[o u]eqn:A;pose proof(evaluate_clock _ _ _ _ A)as spent;cbn[clock dec_clock set_clock]in spent.
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;contradiction].
all: first[injection E as <- <-;exact(P orig(dec_clock s)u hp fp cap _ Pre A Logic.I)|apply(IH(clock u)ltac:(lia)u eq_refl t hp fp cap r(P orig(dec_clock s)u hp fp cap _ Pre A Logic.I)E ok)].
Qed.
Lemma YinD {F}:@prefix_call F(strlit "decode_transaction").
Proof.
intros vs p ls rt L orig s t floor fp sp ret(M & hp & P & O & G & Cells)D.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ypd,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 M)Fn ltac:(rewrite(proj1 M);exact L))as ->.
assert(Z:w2n(n2w 0:word 64)+8<=w2n hp)by(destruct O as(Low & _);change sourceBase with 2701131776 in Low;change(8<=w2n hp);lia).
destruct(Yau9 s t hp fp sp ret(n2w 0)M P O Z D)as(final & Pf & Ofn & Grow & _).
split;[exact(YP _ _ _ _ D M)|exists final;split;[exact Pf|split;[exact Ofn|split;[lia|]]]].
intros a Low;destruct(Yau9 s t hp fp sp ret a M P O ltac:(lia)D)as(_ & _ & _ & _ & W);rewrite W;apply Cells,Low.
Qed.
Definition Yfhx:=grant(strlit "tx_is_blob")(grant(strlit "memeq")no_reads).
Lemma Ybmr {F}:@read_env F Yfhx.
Proof.
assert(M:@Y8A F(strlit "memeq"))by(eapply(YaxJ no_reads(strlit "memeq") [(strlit "a",One);(strlit "b",One);(strlit "n",One)] (Yh guestFn_memeq)One);[vm_compute;reflexivity|apply YgZ|reflexivity]).
assert(B:@Y8A F(strlit "tx_is_blob"))by(eapply(YaxJ no_reads(strlit "tx_is_blob") [(strlit "tx",One)] (Yh guestFn_tx_is_blob)One);[vm_compute;reflexivity|apply YgZ|reflexivity]).
exact(YaBn _ _(YaBn _ _ YgZ M)B).
Qed.
Theorem Ycdw {F}:@Ya7m F(Yh guestFn_is_valid_versioned_hashes).
Proof.
do 7 apply YkdC;apply prefix_seq.
- apply Ykee,Ykdq;[apply YinD|apply prefix_read,(Yf6 Yfhx Ybmr);vm_compute;reflexivity].
- apply prefix_read,(Yf6 no_reads YgZ);reflexivity.
Qed.
End QaTF.

Module Q6N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaTF QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Definition Yjfe {F}(s:state 64 F)(si:word 64):=exists hp fp sp pl,
YaL s hp fp sp /\YbK hp fp sp /\w2n si+8<=w2n hp /\memory s si=panSem.Word pl /\
w2n(pl+n2w 40)%w+8<=w2n hp /\YaXW(memory s)pl 40.




Definition YtF:=match find_binding(strlit "vvh")attempt_body with Some b=>b|_=>panLang.Skip end.
Definition YiCp(p:prog 64):=match p with Seq panLang.Skip(Seq(panLang.Call(Some(Some(Global,k),None))f _)_)=>bool_decide(k=strlit "be") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition YcFa:=[binding_tail;seq_second;seq_second;seq_second].
Definition YbAT:=match YtF with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example count_validation_path:
unique_route[seq_second]YiCp YnQ Yo0 /\
unique_route YcFa(Ylj "validate_header")YtF YnQ /\
slot_route(strlit "si")YcFa YtF=true /\
spine_check[seq_second;seq_second;seq_second](Ylj "validate_header")(Ylj "validate_header")YbAT=true /\
Ylk no_reads(before_mark(Ylj "validate_header")YbAT)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Q6N.

Module QaUt.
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
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq Qlt QaC QbN Qex Qbqz Qat.
Import QbB4.
Import QbFF Ql6 Qakt Qgk Qav QaX QaaJ QaB QnG QpN Qag.
Import Qb0 QcN QbIX.
Import QMr Q2I QcJ QaUl.
Import Qcga Qcp9 Qabb Qad QhD QbL.
Import alignment.
Import Qam QaFy Qee Q3z QbY Qff Q55 QaL Qdw QlM QJ6 Qa0.
Import QaEu ProtectedGlobal Qa2 Qaw Qak QT QaP Qav.
Example header_frame_keys key:List.In key[strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key(preserves_key key 12)(Yh guestFn_header_hash)=true.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.
Theorem YbHI {F}(s t:state 64 F)hdr dst hp fp sp st pad frontier out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
YbY s st pad frontier ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard "header_hash"[hdr;dst],s)=(None,t) ->
YaL t hp fp sp /\YbY t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n out ->memory t a=memory s a.
Proof.
intros M Ptr O Scratch Dest Ro Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & ret & mid & Args & Look & Call & _ & ->).
cbn[OPT_MMAP]in Args;destruct(eval s hdr)as[v|]in Args;[|discriminate Args];rewrite Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "header_hash")=Some([(strlit "h",One);(strlit "out",One)],(Yh guestFn_header_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Out:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YkP9 entry mid hp st pad frontier out ret M(proj1 Ptr) (proj1(proj2 O))Scratch Out Ro Call)as(Hp & Frame).
assert(Keys:forall key,List.In key[strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key)
by(intros key K;exact(YbD key _(@Ybw F key 12)_(header_frame_keys key K)entry mid _(proj1 M)Call)).
destruct Ptr as(_ & Fp & Sp);destruct Scratch as(St & Pad & As & Ap & Gap & Room).
split;[split;[exact Hp|change(globals(set_locals(locals s)mid))with(globals mid);rewrite !Keys by(simpl;auto);auto]|split].
- unfold YbY;change(globals(set_locals(locals s)mid))with(globals mid);rewrite !Keys by(simpl;auto);auto 8.
- intros a Above Low OutLow;apply(Frame(Yij a(memory s a)));[intros b ->;exact Low| |reflexivity].
unfold YxZ,Yh8,YnM;cbn[cells Yij];repeat split;intros b ->;lia.
Qed.
End QaUt.

Module Qmv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qez QaU Qc1 Qcs QdD.
Example block_pointer_after_init:
forallb(Qah.entry_ok(strlit "bs")Ydm)(functions guestAst)=true /\keeps_key(strlit "bs")Ydm Yec=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qmv.

Module QfP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Definition Yqq:=match find_binding(strlit "bh")attempt_body with Some p=>p|_=>panLang.Skip end.
Definition YcDR:=[binding_tail;seq_second;binding_tail;seq_second;seq_second].
Definition Ybps:=match Yqq with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition YapI(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "vvh")&&bool_decide(f=strlit "is_valid_versioned_hashes")|_=>false end.
Example allocated_hash_route:
unique_route YcDR YapI Yqq YtF /\
slot_route(strlit "si")YcDR Yqq=true /\
spine_check[binding_tail;seq_second;seq_second]YapI YapI Ybps=true /\
Ylk Yfhx(before_mark YapI Ybps)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YgER {F}(s:state 64 F)si:=exists hp fp sp pl st pad frontier,
YaL s hp fp sp /\YbK hp fp sp /\YbY s st pad frontier /\
w2n frontier<=w2n si /\w2n si+8<=w2n hp /\memory s si=panSem.Word pl /\
w2n frontier<=w2n(pl+n2w 40)%w /\w2n(pl+n2w 40)%w+8<=w2n hp /\YaXW(memory s)pl 40.



Lemma YjqJ {F}(s:state 64 F)si:YgER s si ->Yjfe s si.
Proof. intros(hp & fp & sp & pl & st & pad & fr & P & O & _ & _ & Hi & Obj & _ & Pi & Cell).
exists hp,fp,sp,pl;auto 7. Qed.
End QfP.

Module QaKw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import QdB.
Import QfP QcL Qai Qw7 QjC QnT Qjm.
Definition Y7R(p:prog 64):=match p with
|DecCall k One f _(Seq(panLang.Call _ h _)_) =>bool_decide(k=strlit "bh" /\f=strlit "alloc" /\h=strlit "header_hash")|_=>false end.
Example early_buffer_exclusion:forallb(YaE Y7R YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YecE {F} a b(s u:state 64 F):code s=Yi ->excludes_site Y7R YIr a=true ->
reached(Seq a b)s Yqq u ->exists t,evaluate(a,s)=(None,t) /\reached b t Yqq u.
Proof.
intros C Clean Path;destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[discriminate Eq|].
inversion Edge;subst;[pose proof(YaT _ _ early_buffer_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem Yb0m {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
reached QG.entry_call s Yqq u ->YbY u Yc3 Yc2 YF.
Proof.
intros M Base Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x Yqq u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YecE Yf2 _ entry u C eq_refl Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YecE Ymg _ a u Ca eq_refl T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YecE YmB _ b u Cb eq_refl T2)as(c & Sponge & T3).
exact(Yaaj entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
Theorem Yb0l {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yqq s ->lower<=clock s ->Y7 s.
Proof.
intros M B Prior Saved At Cut.
eapply(YkX Y7R start s Yqq lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity].
Qed.
End QaKw.

Module Qgz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Definition YbRo(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),
code s=Yi ->reached from s sysbody sys ->
exists t,follows_route ds from s target t /\reached target t sysbody sys.
Lemma Yfda ds a b target:YHq(Seq a b)=false ->excludes_site YHq YUQ a=true ->
YbRo ds b target ->YbRo(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(Ya5 _ _ _ _ R)as[(Eq & _)|(q & t & Edge & Tail)].
{ assert(M:YHq sysbody=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(YaT _ _(proj1 header_excludes_system)_ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys(Ye5 _ _ _ _ C Edge)Tail)as(last & Path & Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma Yhf0 ds key sh f args q target:YUQ f=true ->
YbRo ds q target ->YbRo(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(Ya5 _ _ _ _ R)as[(Eq & _)|(cmd & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _(proj1 header_excludes_system)_ _ _ _ _ _ C E Allowed)as No end.
pose proof(YaT _ _(proj1 header_excludes_system)_ _ _ _(Ye5 _ _ _ _ C Edge)No Tail);discriminate.
- destruct(Next F _ sys(Ye5 _ _ _ _ C Edge)Tail)as(last & Path & Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma Yfdb p:YbRo[]p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem YlsY:YbRo YcDR Yqq YtF.
Proof. unfold YcDR;repeat first[apply Yfdb|apply Yfda;[reflexivity|vm_compute;reflexivity|]|apply Yhf0;[reflexivity|]]. Qed.
Theorem YlsX:YbRo YcFa YtF YnQ.
Proof. unfold YcFa;repeat first[apply Yfdb|apply Yfda;[reflexivity|vm_compute;reflexivity|]|apply Yhf0;[reflexivity|]]. Qed.
End Qgz.

Module QbJa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import QaEu QJ6 Qee.
Import Qbs QlM QaP Qak Qdw.
Definition Yfg6:=match find_binding(strlit "tmp")Yxo with Some p=>p|_=>panLang.Skip end.
Definition YePW:=match Yfg6 with
|DecCall _ _ _ _(Seq _(Seq _(Seq _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition YfPL:=match YePW with Seq _(Seq q _)=>q|_=>panLang.Skip end.
Example validation_digest_checks:
framed(strlit "mark")YfPL=true.
Proof. vm_compute;auto. Qed.
Theorem Yj5M {F}(s t:state 64 F)hp fp sp st pad frontier tmp mark ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
YbY s st pad frontier ->Ya s(strlit "tmp")tmp ->
Ya s(strlit "mark")mark ->w2n tmp+32<=dimword 64 ->
evaluate(YePW,s)=(Some(panSem.Return ret),t) ->
YaL t mark fp sp /\YbY t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(YaB(discard "header_hash"[loc "parent";loc "tmp"])_ s t ret eq_refl Run)as(u & Hash & Rest).
destruct(YbHI s u(loc "parent")(loc "tmp")hp fp sp st pad frontier tmp M P O Sc Tmp Fit Hash)as(Pu & Su & Words).
destruct(YaB YfPL _ u t ret eq_refl Rest)as(v & Cmp & After).
destruct(YaB(discard "heap_release"[loc "mark"])_ v t ret eq_refl After)as(r & Release & Exit).
destruct(YK6 _ _ _ _ _ _ _ Exit)as(_ & End).
apply YaDL in End;subst t.
assert(C:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(proj1 M))).
destruct(YcW u v(Some(strlit "eq")) (strlit "memeq")_ Cmp)as(pc & ls & sh & val & mid & (vs & _ & L & _) & Eval & Frame & _).
rewrite C in L.
pose proof(Ybmr(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ C Eval)as Data.
assert(Same:Yx v=Yx u)by(exact(eq_trans(f_equal(@Yx F)Frame)Data)).
assert(Mv:Ya v(strlit "mark")mark)by(unfold Ya;rewrite(Ybl _ _ validation_digest_checks _ _ _ Cmp Logic.I),(proj1(YxW _ _ _ _ Hash));exact Mark).
destruct(Yabp _ _ mark(eq_trans(evaluate_code_invariant _ _ _ _ Cmp)C)Mv Release)as(_ & Mem & Gr).
pose proof(f_equal fst Same)as Vm;pose proof(f_equal snd Same)as Vg;change(memory v=memory u)in Vm;change(globals v=globals u)in Vg.
destruct Pu as(_ & Fp & Sp);destruct Su as(St & Pad & Geom).
split;[unfold YaL;change(globals(empty_locals r))with(globals r);rewrite Gr,Vg,!FLOOKUP_UPDATE;auto|split].
- unfold YbY;change(globals(empty_locals r))with(globals r);rewrite Gr,Vg,!FLOOKUP_UPDATE;auto.
- intros a A B D;change(memory r a=memory s a);rewrite Mem,Vm;auto.
Qed.
End QbJa.

Module Qdlr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import QaEu QJ6 Qee.
Import Qbs QlM QaP Qak Qdw.
Import QbJa.
Definition Yeqo:=match Yfg6 with DecCall _ _ _ _(Seq _(Seq _ p))=>p|_=>panLang.Skip end.
Definition YiAc:=match Yeqo with Seq c _=>c|_=>panLang.Skip end.
Lemma YkFU {F} g p eid arg(s t:state 64 F):
evaluate(If g(Seq p(Raise eid arg))panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|];try discriminate.
destruct(negb _);[intro Run;destruct(Ya3 _ _ _ _ Run)as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(FLOOKUP _ _),(eval u arg);try discriminate Bad;destruct(_ && _)%bool;discriminate Bad|rewrite(evaluate_eqn panLang.Skip);intro E;injection E as <-;reflexivity].
Qed.
Lemma YkQV {F} g eid arg tail(s t:state 64 F)ret:
evaluate(Seq(If g(Seq(discard "heap_release"[loc "mark"])(Raise eid arg))panLang.Skip)tail,s)=(Some(panSem.Return ret),t) ->
evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intro E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If _ _ _,s))as[[res|]u]eqn:B.
- injection E as -> ->;rewrite(evaluate_eqn(If _ _ _))in B;cbn[evaluate_body]in B.
destruct(eval s g)as[[[w]| |]|];try discriminate B.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip)in B;discriminate B].
destruct(YaB(discard "heap_release"[loc "mark"])_ _ _ _ eq_refl B)as(z & _ & Bad).
rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(FLOOKUP _ _),(eval z arg);try discriminate Bad;destruct(_ && _)%bool;discriminate Bad.
- apply YkFU in B;subst;exact E.
Qed.
Theorem YiAd {F}(s t:state 64 F)hp fp sp st pad frontier tmp mark ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
YbY s st pad frontier ->Ya s(strlit "tmp")tmp ->
Ya s(strlit "mark")mark ->w2n tmp+32<=dimword 64 ->
evaluate(Yeqo,s)=(Some(panSem.Return ret),t) ->
YaL t mark fp sp /\YbY t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(YaB YiAc _ s t ret eq_refl Run)as(u & Cmp & Rest).
pose proof(YkQV _ _ _ YePW u t ret Rest)as Tail.
destruct(YcW s u(Some(strlit "eq")) (strlit "memeq")_ Cmp)as(pc & ls & sh & val & mid & (vs & _ & L & _) & Eval & Frame & Loc).
rewrite(proj1 M)in L.
pose proof(Ybmr(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock s))mid _(proj1 M)Eval)as Data.
assert(Same:Yx u=Yx s)by(exact(eq_trans(f_equal(@Yx F)Frame)Data)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gr;change(memory u=memory s)in Mem;change(globals u=globals s)in Gr.
destruct(Yj5M u t hp fp sp st pad frontier tmp mark ret(YP _ _ _ _ Cmp M)ltac:(unfold YaL;rewrite Gr;exact P)O ltac:(unfold YbY;rewrite Gr;exact Sc)ltac:(unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;exact Tmp)ltac:(unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;exact Mark)Fit Tail)as(A & B & W).
split;[exact A|split;[exact B|intros;rewrite W by assumption;rewrite Mem;reflexivity]].
Qed.
End Qdlr.

Module QbR2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import QaEu QJ6.
Import Qbs QlM QaP Qak Qdw.
Import QbJa Qdlr Qbc QA2 QaC Q55 Qff Qw3 QaL Q3z Qee QaF.
Definition YlHo:=match Yfg6 with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition Yeqq:prog 64:=discard "keccak256"[loc "tmp";Const(n2w 1);Op asm.Add[loc "tmp";Const(n2w 32)]].
Definition YcJS:=List.map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"].
Example empty_hash_keys key:List.In key YcJS -> call_global_check key(preserves_key key 8)Yeqq=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
Theorem YlHg {F}(s t:state 64 F)hp fp sp st pad frontier tmp mark ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->YbY s st pad frontier ->
Ya s(strlit "tmp")tmp ->Ya s(strlit "mark")mark ->w2n tmp+64<=dimword 64 ->
evaluate(YlHo,s)=(Some(panSem.Return ret),t) ->
YaL t mark fp sp /\YbY t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(Ydl _ _ s t ret(fun a b v R=>YY6(StoreByte(loc "tmp")(Const(n2w 192)))eq_refl a b _ R)Run)as(u & Store & Rest).
destruct(YaB Yeqq Yeqo u t ret eq_refl Rest)as(v & Hash & Tail).
destruct(YDQ(loc "tmp")_ s u tmp(w2n tmp)1 Tmp ltac:(lia)Store)as(Lu & Gu & Byte).
assert(Mu:mapped u)by exact(YP _ _ _ _ Store M).
assert(Mv:mapped v)by exact(YP _ _ _ _ Hash Mu).
assert(Keys:forall key,List.In key YcJS ->FLOOKUP(globals v)key=FLOOKUP(globals s)key)
by(intros key K;rewrite(YbD key _(@Qa2.Ybw F key 8)Yeqq(empty_hash_keys key K)u v _(proj1 Mu)Hash),Gu;reflexivity).
assert(Pv:YaL v hp fp sp)by(unfold YaL;rewrite !Keys by(simpl;auto);exact P).
assert(Sv:YbY v st pad frontier)by(unfold YbY;rewrite !Keys by(simpl;auto 6);exact Sc).
assert(Lv:locals v=locals s)by(exact(eq_trans(Yhv _ _ _ _ Hash)Lu)).
destruct(YiAd v t hp fp sp st pad frontier tmp mark ret Mv Pv O Sv ltac:(unfold Ya;rewrite Lv;exact Tmp)ltac:(unfold Ya;rewrite Lv;exact Mark)ltac:(lia)Tail)as(A & B & W).
split;[exact A|split;[exact B|]];intros a High Low Old;rewrite W by assumption.
transitivity(memory u a);[|apply Byte;left;exact Old].
destruct Sc as(St & Pad & As & Ap & Gap & Room).
set(out:=(tmp+n2w 32)%w).
assert(Pos:w2n out=w2n tmp+32)by(unfold out;apply Yq;lia).
assert(Tu:Ya u(strlit "tmp")tmp)by(unfold Ya;rewrite Lu;exact Tmp).
apply(Yi0k u v(loc "tmp")(Const(n2w 1))(Op asm.Add[loc "tmp";Const(n2w 32)])st pad out 1(proj1 Mu)ltac:(rewrite Gu;exact St)ltac:(rewrite Gu;exact Pad) (Ybc _ _ _ _ Tu)eq_refl ltac:(vm_compute;reflexivity)As Ap ltac:(pose proof(w2n_lt pad);lia)ltac:(pose proof(w2n_lt frontier);lia)ltac:(lia)Hash(Yij a(memory u a))).
- unfold YxZ,Yh8,YnM;cbn[cells Yij];repeat split;intros b ->;lia.
- reflexivity.
Qed.
End QbR2.

Module QbWE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import QaEu QJ6 Qee.
Import Qbs QlM QaP Qak Qdw.
Import QbJa QbR2 Qfk Qam Qat Qad QaFy QaN.
Definition Yhmt:=match find_binding(strlit "mark")Yxo with Some p=>p|_=>panLang.Skip end.
Theorem YgnH {F}(s t:state 64 F)hp fp sp st pad frontier ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->YbY s st pad frontier ->
evaluate(Yhmt,s)=(Some(panSem.Return ret),t) ->
YaL t hp fp sp /\YbY t st pad frontier /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M P O Sc Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & mark & z & last & _ & L & Read & Body & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YM5 L)as ->.
destruct(Yly(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark(proj1 P)Read)as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & alloc & ps & sh & val & mid & end_ & Args & Find & Allocate & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-;change(code marked)with(code s)in Find;rewrite(proj1 M)in Find.
destruct(YAB _ _ _ _(dec_clock marked)mid hp fp sp val(proj1 M)P O Find Allocate)as(-> & Fit & Pm & Om & Mem).
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(YP _(set_locals ps(dec_clock marked))_ _ Allocate M).
assert(Tmp:Ya b(strlit "tmp")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mark:Ya b(strlit "mark")hp)by(unfold b,marked,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Sb:YbY b st pad frontier).
{ destruct Sc as(St & Pad & Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid);
[rewrite(Qa2.Ybw(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ Find(set_locals ps(dec_clock marked))mid _(proj1 M)Allocate);exact St
|rewrite(Qa2.Ybw(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ Find(set_locals ps(dec_clock marked))mid _(proj1 M)Allocate);exact Pad]. }
set(next:=Yaa hp(n2w 64))in *;change(w2n hp+64<=w2n next)in Fit.
destruct(YlHg b end_ next fp sp st pad frontier hp hp ret Mb Pm Om Sb Tmp Mark ltac:(pose proof(w2n_lt next);lia)Tail)as(A & B & W).
split;[exact A|split;[exact B|]];intros a High Low;change(memory end_ a=memory s a);rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End QbWE.

Module Q9l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import QaEu QJ6 Qee.
Import Qbs QlM QaP Qak Qdw.
Import QbJa QbR2 Qfk Qam Qat Qad QaFy QaN.
Import Qei Qfo Qaf Qac Qkp QbWE.
Definition Ya3R f:=bool_decide(f=strlit "u256_to_digits") || bool_decide(f=strlit "digits_divmod").
Definition YM1(p:prog 64):=match p with panLang.Primitive _ _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Lemma Yaoq {F} root(start:state 64 F)P p:YM1 p=true ->YEH root start P p.
Proof. destruct p;try discriminate;intros _ s t r R E Good Init;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
try solve[injection E as <- <-;exact Init];destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;exact Init. Qed.
Fixpoint fees_checked(depth:nat)(f:mlstring):bool:=
if Ya3R f || bool_decide(f=strlit "trap_with")then true else match depth with O=>false|S d=>
match FLOOKUP Yi f with Some(_,(p,_))=>checked_frame_control YM1(fees_checked d)p|None=>false end end.
Definition digest_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "mark") && bool_decide(f=strlit "heap_mark")|_=>false end.


Lemma YesV {F} root(start:state 64 F)P d:
code start=Yi ->YwI root start P Ya3R ->YwI root start P(fees_checked d).
Proof.
intros C Writes;induction d as[|d IH];intros f vs p ls rt Safe L;cbn[fees_checked]in Safe;
destruct(Ya3R f || bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply Bool.orb_true_iff in Leaf as[W|T];[exact(Writes _ _ _ _ _ W L)|apply bool_decide_spec in T;subst f;unfold lookup_code in L;rewrite YLJ in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t ret R Run;exact(False_rect _(YNE _ _ _ Run))].
- discriminate Safe.
- destruct(FLOOKUP Yi f)as[[args[b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
intros s t ret R Run;exact(YKw root start P C YM1(fees_checked d)IH(Yaoq root start P)b Safe s t _ R Run Logic.I).
Qed.
End Q9l.

Module Qb8F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import QaEu QJ6 Qee.
Import Qbs QlM QaP Qak Qdw.
Import QbJa QbR2 Qfk Qam Qat Qad QaFy QaN.
Import Qei Qfo Qaf Qac Qkp QbWE.
Import Q9l.
Lemma YfXz {F} (root:prog 64)(start:state 64 F)P:
code start=Yi ->YwI root start P Ya3R ->
forall target u p s,caller_path digest_mark target u p s ->
reached root start p s ->checked_frame_control YM1(fees_checked 9)(before_mark digest_mark p)=true ->
P(Yl s) ->P(Yl u).
Proof.
intros C Writers target u p s Path;induction Path;intros Reach Safe Initial;[exact Initial| | |].
- apply IHPath;[eapply reached_child;[exact Reach|eapply dec_run;eassumption]| |exact Initial].
cbn[before_mark]in Safe;rewrite H in Safe;exact Safe.
- cbn[before_mark]in Safe;rewrite H in Safe;cbn[checked_frame_control YM1]in Safe;apply andb_true_iff in Safe as(A & B).
apply IHPath;[eapply reached_child;[exact Reach|eapply seq_right_run;eassumption]|exact B|].
eapply(YKw root start P C YM1(fees_checked 9) (YesV root start P 9 C Writers)(Yaoq root start P)a A s mid None);[eapply reached_child;[exact Reach|apply seq_left_run]|exact H0|exact Logic.I|exact Initial].
- cbn[before_mark]in Safe;rewrite H in Safe;cbn[checked_frame_control YM1]in Safe;apply andb_true_iff in Safe as(A & B).
apply IHPath;[eapply reached_child;[exact Reach|eapply continuation_run;eassumption]|exact B|].
destruct H0 as(vs & Args & L & Cl);pose proof(YN _ _ C _ _ Reach)as Code;rewrite Code in L.
eapply(YesV root start P 9 C Writers f vs pc ls rt A L(set_locals ls(dec_clock s))mid v);[eapply reached_child;[exact Reach|eapply bound_run with(rt:=rt);exists vs;rewrite Code;repeat split;assumption]|exact H1|exact Initial].
Qed.
Example installed_header_fee_prefix:
prefix_target digest_mark[]Yxo=Some Yhmt /\
checked_frame_control YM1(fees_checked 9)(before_mark digest_mark Yxo)=true.
Proof. vm_compute;auto. Qed.
End Qb8F.

Module Qb8G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import QaEu QJ6 Qee.
Import Qbs QlM QaP Qak Qdw.
Import QbJa QbR2 Qfk Qam Qat Qad QaFy QaN.
Import Qei Qfo Qaf Qac Qkp QbWE.
Import Q9l.
Import Qb8F QfP.
Import ProtectedGlobal Qa2.
Lemma YlIH key:List.In key[strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key(preserves_key key 14)(Yh guestFn_is_valid_versioned_hashes)=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
End Qb8G.

Module Qha.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qan QfP QaKw Qgz QcF Qai Qw7 QaN Qb8G.
Theorem Yd1h {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yqq s ->
reached Yqq s(Yh guestFn_process_unchecked_system_transaction)sys ->
YaG(w2n hdr)(globals s) ->Ycw s hdr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->
exists t,reached QG.entry_call start YtF t /\reached Yqq s YtF t /\reached YtF t(Yh guestFn_process_unchecked_system_transaction)sys /\
Y7 t /\YaG(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) /\Ycw t hdr.
Proof.
intros M Base At Sys(floor & Ptr & Low & Cap)Tab Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YlsY F s sys(proj1 Ms)Sys)as(t & Path & End).
assert(To:reached Yqq s YtF t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(Yb0l start s lower M Base Prior Saved At ltac:(pose proof(YaH _ _ _ _ Sys);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(Yb0m start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(Yre _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(YoS[seq_second;binding_tail;seq_second;seq_second]YapI _ _ _ _ _ YtF s b U(proj1 Ms)Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-;rewrite(proj1 Ms)in L.
destruct(YAB _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YP _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:YbY b Yc3 Yc2 YF).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid);
[rewrite(Qa2.Ybw(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S |rewrite(Qa2.Ybw(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yaa hp(n2w 32))in *;change(w2n hp+32<=w2n next)in Fit.
destruct(YbHI b u(loc "hdr")(loc "bh")next fp sp Yc3 Yc2 YF hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu & Su & W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]YapI Ybps YtF)by(exact(proj2(proj2 U))).
pose proof(YP _ _ _ _ Hash Mb)as Mu.
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_ & Prefix & Mg).
assert(Same:Yx t=Yx u)by(rewrite <-Mg;exact(Yf6 _ Ybmr _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
exists t;split;[exact(Yn _ _ _ _ _ _ At To)|split;[exact To|split;[exact End|split]]].
- exists next,fp,sp;split;[unfold YaL;rewrite Gt;exact Pu|exact Om].
- split.
+ exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]].
+ split;[exact Si|split;[exact Keep|]].
apply(Yqm s t hdr hdr Tab(N.le_refl _));[|rewrite(proj2(path_mapped _ _ _ _ Ms To));exact(eq_sym(proj2 Ms))|exact Keep].
rewrite Gt;transitivity(FLOOKUP(globals b)(strlit "bs")).
* exact(Yao _ _(proj1 block_pointer_after_init)(discard "header_hash"[loc "hdr";loc "bh"],b)(proj1 Mb)eq_refl _ _ Hash).
* change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
exact(Qa2.Ybw(strlit "bs")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run).
Qed.

Theorem Yd1g {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yqq s ->
reached Yqq s(Yh guestFn_process_unchecked_system_transaction)sys ->
YaG(w2n hdr)(globals s) ->Ycw s hdr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->
exists t,reached QG.entry_call start YtF t /\reached YtF t(Yh guestFn_process_unchecked_system_transaction)sys /\
Y7 t /\YaG(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) /\Ycw t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(Yd1h start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)
as(t & Reach & _ & Path & Arenas & Credit & Si & Keep & Table).
exists t;exact(conj Reach(conj Path(conj Arenas(conj Credit(conj Si(conj Keep Table)))))).
Qed.

Theorem YluR {F}(start s sys:state 64 F)hdr lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yqq s ->
reached Yqq s(Yh guestFn_process_unchecked_system_transaction)sys ->
YaG(w2n hdr)(globals s) ->Ycw s hdr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->
exists t,reached QG.entry_call start YtF t /\reached YtF t(Yh guestFn_process_unchecked_system_transaction)sys /\
Y7 t /\YaG(w2n hdr)(globals t) /\Ycw t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(Yd1g start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)as(t & Reach & Path & Arenas & Fw & _ & _ & Result);exists t;auto 8.
Qed.
End Qha.

Module Qhb.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Theorem Yd1f {F}(start b sys:state 64 F)hdr:
mapped start ->reached QG.entry_call start YtF b ->reached YtF b(Yh guestFn_process_unchecked_system_transaction)sys ->
Y7 b ->YaG(w2n hdr)(globals b) ->Ycw b hdr ->
exists s,reached QG.entry_call start YnQ s /\reached YtF b YnQ s /\reached YnQ s(Yh guestFn_process_unchecked_system_transaction)sys /\
Y7 s /\YaG(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\Ycw s hdr.
Proof.
intros M V Sys(hp & fp & sp & Ptr & Order) (floor & Hp & Low & High)Table;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(YlsX F b sys(proj1 Mb)Sys)as(s & Steps & End).
assert(To:reached YtF b YnQ s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
pose proof(Yre _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(YoS[seq_second;seq_second;seq_second] (Ylj "validate_header")_ _ _ _ _ YnQ b c U(proj1 Mb)Bound)as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yai b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Init:Ya7r entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(Ycdw entry entry mid hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & Gr & Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in * end.
assert(Mc:mapped c)by(exact(YP _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ylj "validate_header")YbAT YnQ)by(exact(proj2 U)).
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last & Prefix & Mg).
assert(Same:Yx s=Yx mid)by(rewrite <-Mg;exact(Yf6 no_reads YgZ _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists s;split;[exact(Yn _ _ _ _ _ _ V To)|split;[exact To|split;[exact End|split]]].
- exists fin,fp,sp;split;[unfold YaL;rewrite Gl;exact Pf|exact Ofn].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[exact Si|split;[intros;rewrite Mem;apply Cells;lia|]].
apply(Yqm b s hdr hdr Table(N.le_refl _));[|rewrite(proj2(path_mapped _ _ _ _ Mb To));exact(eq_sym(proj2 Mb))|intros;rewrite Mem;apply Cells;lia].
rewrite Gl;exact(Yao _ _(proj1 block_pointer_after_init)(Yh guestFn_is_valid_versioned_hashes,entry)(proj1 Mb)eq_refl _ _ Run).
Qed.

Theorem Yd1e {F}(start b sys:state 64 F)hdr:
mapped start ->reached QG.entry_call start YtF b ->reached YtF b(Yh guestFn_process_unchecked_system_transaction)sys ->
Y7 b ->YaG(w2n hdr)(globals b) ->Ycw b hdr ->
exists s,reached QG.entry_call start YnQ s /\reached YnQ s(Yh guestFn_process_unchecked_system_transaction)sys /\
Y7 s /\YaG(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\Ycw s hdr.
Proof.
intros M V Sys Arenas Floor Tab.
destruct(Yd1f start b sys hdr M V Sys Arenas Floor Tab)
as(s & Reach & _ & Path & A & Credit & Si & Keep & Table).
exists s;exact(conj Reach(conj Path(conj A(conj Credit(conj Si(conj Keep Table)))))).
Qed.

Theorem YluP {F}(start b sys:state 64 F)hdr:
mapped start ->reached QG.entry_call start YtF b ->reached YtF b(Yh guestFn_process_unchecked_system_transaction)sys ->
Y7 b ->YaG(w2n hdr)(globals b) ->Ycw b hdr ->
exists s,reached QG.entry_call start YnQ s /\reached YnQ s(Yh guestFn_process_unchecked_system_transaction)sys /\
Y7 s /\YaG(w2n hdr)(globals s) /\Ycw s hdr.
Proof.
intros M V Sys A Floor Tab.
destruct(Yd1e start b sys hdr M V Sys A Floor Tab)as(t & Reach & Path & Arenas & Fw & _ & _ & Result);exists t;auto 8.
Qed.
End Qhb.

Module Qhe.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Theorem Yjd8 input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists s hdr,reached QG.entry_call start YnQ s /\reached YnQ s(Yh guestFn_process_unchecked_system_transaction)sys /\
Y7 s /\YaG(w2n hdr)(globals s) /\Ycw s hdr.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yjee input ctxt s0 k sys D Sys)as(h & hdr & ret & fin & Bind & At & End & Floor & Produce).
specialize(Produce lower Cut Prior Saved).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
change(reached(Seq panLang.Skip Yqq)out(Yh guestFn_process_unchecked_system_transaction)sys)in End.
destruct(Yccr panLang.Skip Yqq out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s & Skip & Hit & Next).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(YluR start out sys hdr lower M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At Hit)Next Floor Produce Prior Saved Cut)as(v & Visit & Rest & Av & Fv & Tv).
destruct(YluP start v sys hdr M Visit Rest Av Fv Tv)as(last & Reach & Tail & A & F & T).
exists last,hdr;auto 8.
Qed.
End Qhe.

Module QHH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QfI Qag Qcv QpY Qkp QnH QU Qg1 QbP.
Open Scope N_scope.

Import lemmas.
Import extra.
Import QrR.
Import QcpR Qaa QAq QZ QasH.






Section Workspace.
Context {F:Type} (root:prog 64) (start:state 64 F) (ws:N).






End Workspace.
End QHH.

Module QcqF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import QaEu QJ6 Qee.
Import Qbs QlM QaP Qak Qdw.
Import QbJa Qfk Qam Qat Qad QaFy QaN.
Import Qei Qfo Qac Qkp QbWE.
Import Q9l.
Import Qb8F QfP.
Import QHH Qaf QbR2.


Example digit_writer_keys f key:Ya3R f=true ->List.In key YcJS ->preserves_key key 9 f=true.
Proof. unfold Ya3R;intros A K;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst;
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
End QcqF.

Module Qw0.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QaM QbY Qaw QbP.

Import QBu Qc8 Qef Qba Qan Qab Qdb QaS.
Import Qdo Qats Qdq.
Theorem YljZ {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs ws,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals t)Yg3=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Proof.
intros M Base Zero Site Run;set(root:=Yh guestFn_state_init)in *.
destruct(YgP _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u & last & Path & At & _ & Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YhLP start u YMT M Base Zero eq_refl Visit)as(ws & W & bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaB(Yk2(strlit "bs")80)YAa u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(Yr6 u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YAa,mid) (proj1(YP _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(Yao _ _ workspace_table_checked(YAa,mid)(proj1(YP _ _ _ _ Alloc Mu))eq_refl _ _ Init);cbn[snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.
End Qw0.

Module QcM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo Qbk QaU Qez QbB QaB.
Definition Yedp {F}(s:state 64 F):=exists bs ws,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)Yg3=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Theorem Yb1f input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->Yedp st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YljZ start _ _ _ M(Yad _ _ _ D) (YGk _ _ D)E Run).
Qed.
Example validation_after_init_checked:
forallb(cut_entry Yd6(Ylj "validate_header")YLF)(functions guestAst)=true /\
Ye0 Yd6(Ylj "validate_header")YLF QG.entry_call=true /\
Ye0 Yd6(Ylj "validate_header")YLF YnQ=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ygbi input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YnQ s ->Yedp s.
Proof.
intros D start Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct validation_after_init_checked as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Reach & From).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yb1f input ctxt s0 k st D Reach)as(bs & ws & B & W & Room).
pose proof(YN _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B|].
split;[rewrite(proj2(Yam _ _ workspace_table_checked Yec st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End QcM.

Module QcU3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF.
Lemma Yg9m {F}(s t:state 64 F)(bs hp next:word 64):
Ycw s hp ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ycw t next.
Proof.
intros(owner & tab & B & (D & Slot) & Low & Gap & Fit & Empty)Ptr Grow G Dom Mem;rewrite Ptr in B;injection B as <-.
exists bs,tab;split;[rewrite G;exact Ptr|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Mem;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yj;rewrite Mem;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QcU3.

Module Qg8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import QaEu QJ6 Qee.
Import Qbs QlM QaP Qak Qdw.
Import QbJa Qfk Qam Qat Qad QaFy QaN.
Import Qei Qfo Qac Qkp QbWE.
Import Q9l.
Import QfP.
Import Qaf QbR2.
Import QcqF QcM QcU3 QcF Qan Qmv Qah Qb8F QHH.
Definition YbHP {F}(s:state 64 F)(ws:word 64):=forall f(vs:list(panSem.v 64))pc ls sh,Ya3R f=true ->
lookup_code Yi f vs=Some(pc,(ls,sh)) ->forall u v rv,reached Yxo s pc u ->evaluate(pc,u)=(Some(panSem.Return rv),v) ->
forall a,w2n ws+640<=w2n a ->memory v a=memory u a.


Theorem Ybke {F}(s t:state 64 F)(hdr:word 64)ws hp fp sp ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->w2n hdr<=w2n hp ->
YbY s Yc3 Yc2 YF ->
YbHP s ws ->evaluate(Yxo,s)=(Some(panSem.Return ret),t) ->
YaG(w2n hdr)(globals t) /\forall a,w2n ws+640<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Proof.
intros M Ptr Order Floor S Writes Run.
set(I:=fun u:state 64 F=>YaL u hp fp sp /\YbY u Yc3 Yc2 YF /\
forall a,w2n ws+640<=w2n a ->w2n a+8<=w2n hdr ->memory u a=memory s a).
assert(Writers:YwI Yxo s I Ya3R).
{ intros f vs pc ls sh H L u v val R E(P & Sc & Old).
assert(Keys:forall key,List.In key YcJS ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)
by(intros key K;exact(Qa2.Ybw key 9 f(digit_writer_keys f key H K)vs pc ls sh L u v _(YN _ _(proj1 M)_ _ R)E)).
unfold I,YaL,YbY in *;change(globals(Yl v))with(globals v).
rewrite !Keys by(simpl;auto 6);split;[exact P|split;[exact Sc|]].
intros a Low High;change(memory v a=memory s a);rewrite(Writes _ _ _ _ _ H L _ _ _ R E a ltac:(lia));exact(Old _ Low High). }
destruct installed_header_fee_prefix as(Route & Check).
destruct(YgP _ _ _ _ Route _ _ _ _ _(reached_root Yxo s)Run)as(u & last & Path & Reach & _ & End).
destruct(YfXz Yxo s I(proj1 M)Writers _ _ _ _ Path(reached_root _ _)Check ltac:(unfold I;auto 6))as(Pu & Su & Old).
destruct(YgnH u last hp fp sp _ _ _ ret(path_mapped _ _ _ _ M Reach)Pu Order Su End)as(Pl & Sc & Keep).
destruct(YrI _ _ _ _ _ Path _ _ End)as(z & Body & Data);rewrite Run in Body;injection Body as <-.
pose proof(f_equal snd Data)as G;change(globals t=globals last)in G.
pose proof(f_equal fst Data)as Mem;change(memory t=memory last)in Mem.
split;[exists hp;rewrite G;split;[exact(proj1 Pl)|split;[exact Floor|exact(proj1(proj2 Order))]]|].
intros a A Above U;rewrite Mem,Keep by lia;exact(Old a A U).
Qed.
Theorem YdS9 {F}(s t:state 64 F)hdr bs ws hp fp sp ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->w2n hdr<=w2n hp ->
YbY s Yc3 Yc2 YF ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n ws+640<=w2n bs ->Ycw s hdr ->
YbHP s ws ->evaluate(Yxo,s)=(Some(panSem.Return ret),t) ->
YaG(w2n hdr)(globals t) /\Ycw t hdr.
Proof.
intros M Ptr Order Floor S B Room Tab Writes Run.
destruct(Ybke s t hdr ws hp fp sp ret M Ptr Order Floor S Writes Run)as(H & Keep).
split;[exact H|apply(Yg9m s t bs hdr hdr Tab B(N.le_refl _))].
- exact(Yao _ _(proj1 block_pointer_after_init)(Yxo,s)(proj1 M)eq_refl _ _ Run).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- destruct Tab as(bs' & tab & B' & Slot & Base & _);rewrite B in B';injection B' as <-.
intros a A U;apply Keep;lia.
Qed.
End Qg8.

Module QgN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import QdB.
Import QaB QfP QcL Qai Qw7 QjC QnT Qjm.
Definition YexX:=Ylj "validate_header".
Example early_validation_exclusion:forallb(YaE YexX YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YecF {F} a b(s u:state 64 F):code s=Yi ->YexX(Seq a b)=false ->excludes_site YexX YIr a=true ->
reached(Seq a b)s YnQ u ->exists t,evaluate(a,s)=(None,t) /\reached b t YnQ u.
Proof.
intros C Off Clean Path;destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[rewrite Eq in Off;discriminate Off|].
inversion Edge;subst;[pose proof(YaT _ _ early_validation_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem YaVZ {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
reached QG.entry_call s YnQ u ->YbY u Yc3 Yc2 YF.
Proof.
intros M Base Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x YnQ u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YecF Yf2 _ entry u C eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YecF Ymg _ a u Ca eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YecF YmB _ b u Cb eq_refl eq_refl T2)as(c & Sponge & T3).
exact(Yaaj entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End QgN.

Module Qdls.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq Qav.
Theorem Yjcl input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists en out hdr ws,reached QG.entry_call start Yxo en /\FLOOKUP(globals en)Yg3=Some(ValWord ws) /\
reached QG.entry_call start Yo0 out /\reached Yo0 out(Yh guestFn_process_unchecked_system_transaction)sys /\
(YbHP en ws ->YaG(w2n hdr)(globals out) /\Ycw out hdr).
Proof.
intros D start Sys Cut Prior Saved.
destruct(Yjd8 input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & Visit & Next & (hp & fp & sp & P & O) & (floor & Ptr & Low & High) & T).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(Ygbi input ctxt s0 k s D Visit)as(bs & ws & B & W & Room).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YaVZ start s M(Yad _ _ _ D)Visit)as Sc.
change(reached(Seq YK1 Yo0)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 header_excludes_system)YK1 _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YK1,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxo,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached QG.entry_call start Yxo en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Normal)]]. }
eexists en,_,hdr,ws;split;[exact At|split;[exact W|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
intro Words;exact(YdS9 en mid hdr bs ws hp fp sp rv Ms P O Low Sc B Room T Words Body).
Qed.
End Qdls.

Module QGc.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.



















Definition YcAs:=match YafJ with Seq(If(Cmp _(panLang.Load _ a)_)_ _)_=>a|_=>Const(n2w 0)end.
End QGc.

Module QHC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QN QU QaP Qag QfI Qzq QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YaaH {F} key limit p:=forall(s t:state 64 F)base r,
mapped s ->Ya s key base ->w2n base+limit<dimword 64 ->
evaluate(p,s)=(r,t) ->forall a,w2n a<w2n base ->memory t a=memory s a.

Fixpoint lower_check key(leaf:prog 64->bool) (pure:mlstring->bool) (p:prog 64) :=
if leaf p then true else match p with
| Seq h t=>framed key h && lower_check key leaf pure h && lower_check key leaf pure t
| If _ a b=>lower_check key leaf pure a && lower_check key leaf pure b
| Dec k _ _ t=>negb(bool_decide(key=k)) && lower_check key leaf pure t
| DecCall k _ f _ t=>negb(bool_decide(key=k)) && pure f && lower_check key leaf pure t
| _=>false end.

Lemma Yb3j {F} key limit leaf pure :
(forall p,leaf p=true ->@YaaH F key limit p) ->
@read_env F pure -> forall p,lower_check key leaf pure p=true ->@YaaH F key limit p.
Proof.
intros Leaf Pure p;induction p;intro Q;cbn[lower_check]in Q;
match type of Q with context[if leaf ?x then _ else _] =>
destruct(leaf x)eqn:B;[exact(Leaf _ B)|]end;try discriminate Q.
all:intros st t base r M K Room E a Low;apply andb_true_iff in Q as(First & Last);
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as <- <-;reflexivity];match type of E with context[if ?b then _ else _]=>destruct b end;[|injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:Sub;injection E as <- <-.
apply Bool.negb_true_iff in First;assert(Ne:key<>m)by(intro Eq;assert(Bb:bool_decide(key=m)=true)by(apply bool_decide_spec;exact Eq);congruence).
match type of Sub with evaluate(_,?entry)=_=>eapply(IHp Last entry _ base _ M ltac:(unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K)Room Sub _ Low)end.
- apply andb_true_iff in First as(Slot & Head).
destruct(evaluate(p1,st))as[o u]eqn:H.
pose proof(IHp1 Head _ _ _ _ M K Room H a Low)as Mem.
destruct o;[injection E as <- <-;exact Mem|].
rewrite(IHp2 Last u t base _(YP _ _ _ _ H M)ltac:(unfold Ya;rewrite(Ybl _ _ Slot _ _ _ H Logic.I);exact K)Room E a Low);exact Mem.
- destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[eapply IHp1|eapply IHp2];eassumption.
- apply andb_true_iff in First as(Diff & Ok).
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;reflexivity].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[o u]eqn:H.
pose proof(Pure _ Ok _ _ _ _ L(set_locals ls(dec_clock st))_ _(proj1 M)H)as Data.
assert(Mem:memory u=memory st)by exact(f_equal fst Data).
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;apply equal_f;exact Mem].
destruct(_ && _)%bool;[|injection E as <- <-;apply equal_f;exact Mem].
destruct(evaluate(p,_))as[o vstate]eqn:T;injection E as <- <-.
match type of T with evaluate(_,?entry)=_=>set(child:=entry)in * end.
apply Bool.negb_true_iff in Diff;assert(Ne:key<>m)by(intro Eq;assert(Bb:bool_decide(key=m)=true)by(apply bool_decide_spec;exact Eq);congruence).
change(memory vstate a=memory st a);rewrite(IHp Last child vstate base _(YP _ _ _ _ H M)ltac:(unfold child,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K)Room T a Low);apply equal_f;exact Mem.
Qed.
End QHC.

Module QH9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qag QfI Qzq QQ QHC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition pt:=strlit "pt".
Definition YeAb:prog 64:=Call(Some(None,None)) (strlit "ec_set_infinity") [Var Local pt].
Lemma YjaV {F}:@YaaH F pt 95 YeAb.
Proof.
intros s t base r M K Room E a Low.
unfold YeAb in E;rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval]in E.
unfold Ya in K;rewrite K in E;cbn[option.OPTION_BIND]in E.
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
assert(D:FLOOKUP Yi(strlit "ec_set_infinity")=Some([(pt,One)],(Yh guestFn_ec_set_infinity,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite D in L.
match type of L with(if ?test then _ else _)=_=>destruct test eqn:Shapes end.
2:discriminate L.
injection L as <- <- <-.
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(_,_))as[o u]eqn:H.
match type of H with evaluate(_,?entry)=_=>set(child:=entry)in * end.
assert(P:Ya child pt base)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YeRP _ child u base o(or_introl eq_refl)M P ltac:(lia)H a Low)as Keep.
destruct o as[res|];[destruct res|];try destruct(negb _);injection E as <- <-;exact Keep.
Qed.

Definition YeB3(p:prog 64):=match p with
|Call(Some(None,None))f[Var Local k]=>bool_decide(f=strlit "ec_set_infinity") && bool_decide(k=pt)
|_=>false end.
Lemma Yjja p:YeB3 p=true ->p=YeAb.
Proof.
destruct p;cbn[YeB3];try discriminate.
destruct o as[[[dest|][handler|]]|];try discriminate.
destruct l as[|x[|y ys]];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intro H;apply andb_true_iff in H as(A & B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Definition YdMp(p:prog 64):bool :=
stores_at_offsets pt 95 p || (YeB3 p || arithmetic_body(arithmetic_function 5)p).
Lemma YgDK {F} p:YdMp p=true ->@YaaH F pt 95 p.
Proof.
unfold YdMp;intros H;apply Bool.orb_true_iff in H as[Stores|Other].
- exact(YfbK pt 95 p Stores).
- apply Bool.orb_true_iff in Other as[I|Pure].
+ apply Yjja in I;subst p;apply YjaV.
+ intros s t base r M K Room E a Low.
exact(f_equal(fun x=>fst x a) (YRz _(@YsA F 5)_ Pure _ _ _(proj1 M)E)).
Qed.
Theorem Yizc {F}:@YaaH F pt 95(Yh guestFn_ec_double).
Proof.
apply(Yb3j pt 95 YdMp(arithmetic_function 5) (@YgDK F) (@YsA F 5)).
vm_compute;reflexivity.
Qed.
End QH9.

Module Qx7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qag QfI Qzq QQ QHC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QH9.
Definition YdMo {F} f :=
forall(base:word 64)vs body ls sh,lookup_code Yi f(ValWord base::vs)=Some(body,(ls,sh)) ->
FLOOKUP ls pt=Some(ValWord base) /\ @YaaH F pt 95 body.
Lemma Yeul {F} key f es : @YdMo F f ->
@YaaH F key 95(Call(Some(None,None))f(Var Local key::es)).
Proof.
intros Fn s t base r M K Room E a Low.
rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval]in E;unfold Ya in K;rewrite K in E.
cbn[option.OPTION_BIND]in E;destruct(OPT_MMAP(eval s)es)as[vs|];[|injection E as <- <-;reflexivity].
cbn[option.OPTION_BIND]in E;rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:H;destruct(Fn _ _ _ _ _ L)as(Ptr & Frame).
pose proof(Frame(set_locals ls(dec_clock s))u base o M Ptr Room H a Low)as Keep.
destruct o as[res|];[destruct res|];try destruct(negb _);injection E as <- <-;exact Keep.
Qed.

Lemma Y8x f params(b:prog 64)rt:
FLOOKUP Yi f=Some(params,(b,rt)) ->forall(vs:list(v 64))body ls sh,
lookup_code Yi f vs=Some(body,(ls,sh)) ->
body=b /\ ls=(FEMPTY |++ list.ZIP(List.map fst params,vs)).
Proof.
intros D vs body ls sh L;unfold lookup_code in L;rewrite D in L.
match type of L with(if ?test then _ else _)=_=>destruct test end;[injection L as <- <- <-;auto|discriminate].
Qed.
Definition Ye5z f:=bool_decide(f=strlit "ec_double") || bool_decide(f=strlit "ec_set_affine").
Lemma Ye5y {F} f:Ye5z f=true ->@YdMo F f.
Proof.
intros Ok base vs body ls sh L;apply Bool.orb_true_iff in Ok as[Double|Affine].
- apply bool_decide_spec in Double;subst f.
assert(D:FLOOKUP Yi(strlit "ec_double")=Some([(pt,One)],(Yh guestFn_ec_double,One)))by(vm_compute;reflexivity).
destruct(Y8x _ _ _ _ D _ _ _ _ L)as(-> & ->).
split;[destruct vs;cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|apply Yizc].
- apply bool_decide_spec in Affine;subst f.
set(wide:=Comb[One;One;One;One]).
assert(D:FLOOKUP Yi(strlit "ec_set_affine")=Some([(pt,One);(strlit "x",wide);(strlit "y",wide)],(Yh guestFn_ec_set_affine,One)))by(vm_compute;reflexivity).
destruct(Y8x _ _ _ _ D _ _ _ _ L)as(-> & ->).
split.
+ destruct vs as[|v[|w rest]];cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
+ intros s t ptr r M K Room E a Low;eapply(YeRP _ _ _ _ _(or_intror eq_refl));eassumption || lia.
Qed.

Definition Yeuk(p:prog 64):=match p with
|Call(Some(None,None))f(Var Local k::es)=>bool_decide(k=pt) && Ye5z f
|_=>false end.
Lemma YiO8 {F} p:Yeuk p=true ->@YaaH F pt 95 p.
Proof.
destruct p;cbn[Yeuk];try discriminate.
destruct o as[[[dest|][handler|]]|];try discriminate.
destruct l as[|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as(K & Ok);apply bool_decide_spec in K;subst;apply Yeul,Ye5y,Ok.
Qed.
Definition Yd9e p:=YdMp p || Yeuk p.
Lemma Yfod {F} p:Yd9e p=true ->@YaaH F pt 95 p.
Proof. intro H;apply Bool.orb_true_iff in H as[A|B];[apply YgDK,A|apply YiO8,B]. Qed.
Theorem Yizb {F}:@YaaH F pt 95(Yh guestFn_ec_add_affine).
Proof.
apply(Yb3j pt 95 Yd9e(arithmetic_function 5) (@Yfod F) (@YsA F 5)).
vm_compute;reflexivity.
Qed.
Theorem YfSx {F}:@YaaH F pt 95(Yh guestFn_ec_to_affine).
Proof.
apply(Yb3j pt 95 Yd9e(arithmetic_function 7) (@Yfod F) (@YsA F 7)).
vm_compute;reflexivity.
Qed.
End Qx7.

Module QFS.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq QEG Qx7.
Definition YbKX:=Seq Ybvz YbkC.



Definition Yab1(off:N):exp 64:=Op asm.Add[Var Global(strlit "u256_ws");Const(n2w off)].
Lemma Yaiq {F} (s:state 64 F)ws off:
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->
eval s(Yab1 off)=Some(ValWord(ws+n2w off)%w).
Proof.
intros W;cbn[Yab1 eval OPT_MMAP];rewrite W.
change(Some(ValWord(ws+(n2w off+n2w 0))%w)=Some(ValWord(ws+n2w off)%w));rewrite(proj1 lemmas.WORD_ADD_0);reflexivity.
Qed.
End QFS.

Module QGd.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import QGc Qag Qcv QaP Qwi.
Import lemmas.
Definition YamG(base:word 64)(i:N):=(base+n2w(8*i))%w.
Lemma Yk1f {F}(s:state 64 F)base i:
i<8 ->Ya s(strlit "p")base ->Ya s(strlit "n")(n2w(i+1)) ->
eval s YcAs=Some(ValWord(YamG base i)).
Proof.
intros B P Num;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7)by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
cbn[YcAs YafJ Yh guestFn_digits_len body eval OPT_MMAP];rewrite P,Num;reflexivity.
Qed.
Lemma Ykb4 {F}(s:state 64 F)base i w:
i<8 ->Ya s(strlit "p")base ->Ya s(strlit "n")(n2w(i+1)) ->
memaddrs s(YamG base i) ->memory s(YamG base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(YafJ,s)=(Some(panSem.Return(ValWord(n2w(i+1)))),empty_locals s).
Proof.
intros B P Num Dom Cell Nz;pose proof(Yk1f s base i B P Num)as A.
assert(Read:eval s(panLang.Load One YcAs)=Some(ValWord w)).
{ cbn[eval];rewrite A;cbn[ValWord is_wf_shape];unfold mem_load;cbn[mem_load_f ValWord];destruct(classical_dec(pred_set.IN(YamG base i) (memaddrs s)))as[In|Out];[rewrite Cell;reflexivity|contradiction]. }
change YafJ with(Seq(If(Cmp asm.NotEqual(panLang.Load One YcAs)(Const(n2w 0)))(panLang.Return(Var Local(strlit "n")))Skip)(Ywp(strlit "n"))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
assert(Test:eval s(Cmp asm.NotEqual(panLang.Load One YcAs)(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ remember(panLang.Load One YcAs)as expr in Read |- *;cbn[eval];rewrite Read;cbn[ValWord asm.word_cmp];rewrite bool_decide_eq_false_2 by exact Nz;reflexivity. }
rewrite Test,(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];rewrite Num;reflexivity.
Qed.
Definition Ydr4:=While(positive_guard(strlit "n"))YafJ.
Lemma Yg1u {F}(s t:state 64 F)base i w n r:
code s=Yi ->i<8 ->i<w2n n ->Ya s(strlit "p")base ->Ya s(strlit "n")n ->
memaddrs s(YamG base i) ->memory s(YamG base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(Ydr4,s)=(r,t) -> (r=None \/exists v,r=Some(panSem.Return v)) ->
exists k,r=Some(panSem.Return(ValWord k)) /\i<w2n k.
Proof.
remember(clock s)as c;revert s n Heqc;induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s n -> C B Above P Num Dom Cell Nz E OK.
assert(G:eval s(positive_guard(strlit "n"))=Some(ValWord(n2w 1))).
{ cbn[positive_guard eval];rewrite Num;cbn[ValWord asm.word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64))with 0.
destruct(N.ltb_spec 0(w2n n));[reflexivity|lia]. }
unfold Ydr4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G,fix_clock_evaluate in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E.
destruct(clock s=?0)eqn:Cl;[injection E as <- <-;destruct OK as[Bad|[v Bad]];discriminate|apply N.eqb_neq in Cl].
destruct(evaluate(YafJ,dec_clock s))as[[x|]u]eqn:Step.
- destruct(YfPV(dec_clock s)u n x Num Step)as[->| ->];injection E as <- <-;[exists n;auto|destruct OK as[Bad|[v Bad]];discriminate].
- assert(Next:i+1<w2n n).
{ destruct(N.eq_dec(i+1)(w2n n))as[Eq|Diff];[|lia].
assert(Slot:Ya(dec_clock s)(strlit "n")(n2w(i+1)))by(rewrite Eq,n2w_w2n;exact Num).
rewrite(Ykb4(dec_clock s)base i w B P Slot Dom Cell Nz)in Step;discriminate. }
pose proof(YeoA(dec_clock s)n Num)as Delta;rewrite Step in Delta.
pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock u<=clock s-1)in Time.
apply(IH(clock u)ltac:(lia)u(n-n2w 1)%w eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)B).
+ rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n n);lia].
+ unfold Ya;rewrite(Ybl(strlit "p")YafJ eq_refl _ _ _ Step Logic.I);exact P.
+ exact Delta.
+ rewrite(proj1(evaluate_invariants _ _ _ _ Step));exact Dom.
+ pose proof(Yf6 no_reads YgZ YafJ eq_refl(dec_clock s)u _ C Step)as Pure.
rewrite(f_equal fst Pure:memory u=memory(dec_clock s));exact Cell.
+ exact Nz.
+ exact E.
+ exact OK.
Qed.
Theorem Ygsw {F}(s t:state 64 F)base i w ret:
code s=Yi ->i<8 ->Ya s(strlit "p")base ->Ya s(strlit "n")(n2w 8) ->
memaddrs s(YamG base i) ->memory s(YamG base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(Yh guestFn_digits_len,s)=(Some(panSem.Return ret),t) ->
exists k,ret=ValWord k /\ i<w2n k<=8.
Proof.
intros C B P Num Dom Cell Nz Run.
destruct(Ydr7 s t(n2w 8)ret Num Run)as(k & -> & Hi).
exists k;split;[reflexivity|split;[|exact Hi]].
change(Yh guestFn_digits_len)with(Seq Ydr4(panLang.Return(Const(n2w 0))))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ydr4,s))as[[r|]u]eqn:L.
- injection Run as -> ->.
destruct(Yg1u s t base i w(n2w 8)_ C B B P Num Dom Cell Nz L(or_intror(ex_intro _ _ eq_refl)))as(v & [= ->] & V);exact V.
- destruct(Yg1u s u base i w(n2w 8)_ C B B P Num Dom Cell Nz L(or_introl eq_refl))as(v & Bad & _);discriminate.
Qed.
End QGd.

Module QH0.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import QGc Qag Qcv QaP Qwi.
Import lemmas.
Import QGd QZ.
Definition YbhY i:exp 64:=let limb:=RField(i/2)(Var Local(strlit "a"))in
if N.odd i then panLang.Shift ast.Lsr limb(Const(n2w 32))else Op asm.And[limb;Const(n2w 4294967295)].
Definition YjnV i(p:prog 64):=match p with Seq(Store a _)_=>match YyK(strlit "p")a with Some off=>off=?8*i|_=>false end|_=>false end.
Lemma Yj0B i:i<8 ->exists a tail offsets,
prefix_target(YjnV i)[strlit "p";strlit "a"](Yh guestFn_u256_to_digits)=Some(Seq(Store a(YbhY i))tail) /\
YyK(strlit "p")a=Some(8*i) /\fixed_stores(strlit "p")tail=Some offsets /\
forallb(fun j=> (8*i<?j) && (j<=?56))offsets=true.
Proof.
intro B;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7)by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];eexists;eexists;eexists;repeat split;reflexivity.
Qed.
Theorem Yj0L {F}(s t:state 64 F)base i w ret:
i<8 ->w2n base+64<=dimword 64 ->Ya s(strlit "p")base ->eval s(YbhY i)=Some(ValWord w) ->
evaluate(Yh guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->
memaddrs t(YamG base i) /\memory t(YamG base i)=panSem.Word w.
Proof.
intros B Room Base Value Run;destruct(Yj0B i B)as(a & tail & offsets & Route & Addr & Stores & More).
destruct(YgP _ _ _ _ Route _ _ _ _ _(reached_root _ s)Run)as(u & last & Path & R & Slots & End).
destruct(YrI _ _ _ _ _ Path _ _ End)as(orig & Total & Same);rewrite Run in Total;injection Total as <-.
destruct(YcM _ _ _ _ _ _ End)as(z & Write & Tail).
assert(P:Ya u(strlit "p")base)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Base).
assert(A:eval u(YbhY i)=Some(ValWord w)).
{ unfold YbhY in *;destruct(N.odd i);cbn[eval OPT_MMAP]in Value |- *;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Value. }
destruct(YbE _ _ _ _ _ _(YamU _ _ _ _ _ Addr P)A Write)as(Dom & Written & _).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run)),<-(YbN _ _ _ _ R);exact Dom|].
rewrite(f_equal fst Same:memory t=memory last).
assert(Pz:Ya z(strlit "p")base)by(unfold Ya;rewrite(Ybl(strlit "p")(Store a(YbhY i))eq_refl _ _ _ Write Logic.I);exact P).
rewrite(Ycnd _ _ _ Stores z last base(YamG base i) (Some(panSem.Return ret))Pz);[exact Written| |exact Tail].
intros j In Eq;apply forallb_forall with(x:=j)in More;[|exact In];apply andb_true_iff in More as(Lt & Le);apply N.ltb_lt in Lt;apply N.leb_le in Le.
apply(f_equal w2n)in Eq;unfold YamG in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End QH0.

Module QGq.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import QGc Qag Qcv QaP Qwi.
Import lemmas.
Import QGd QH0.
Definition Ycrh j:=RField j(Var Local(strlit "a")):exp 64.
Lemma YjsX {F}(s:state 64 F)j x:j<4 ->eval s(Ycrh j)=Some(ValWord x) ->
eval s(YbhY(2*j))=Some(ValWord(n2w(w2n x mod 2^32))) /\
eval s(YbhY(2*j+1))=Some(ValWord(word_lsr x 32)).
Proof.
intros B V;assert(Shape:YbhY(2*j)=Op asm.And[Ycrh j;Const(n2w 4294967295)] /\YbhY(2*j+1)=panLang.Shift ast.Lsr(Ycrh j)(Const(n2w 32))).
{ assert(j=0 \/j=1 \/j=2 \/j=3)by lia;destruct H as[->|[->|[->| ->]]];split;reflexivity. }
destruct Shape as[-> ->];split;cbn[eval OPT_MMAP];rewrite V;[|reflexivity].
change(Some(ValWord(word_and x(n2w 4294967295)))=Some(ValWord(n2w(w2n x mod 2^32)))).
unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones;reflexivity.
Qed.
Lemma YjOm {F}(s:state 64 F)j x:j<4 ->eval s(Ycrh j)=Some(ValWord x) ->x<>n2w 0 ->
exists i w,i<8 /\eval s(YbhY i)=Some(ValWord w) /\w<>n2w 0.
Proof.
intros J E Nz;destruct(YjsX s j x J E)as(Low & High).
destruct(decide(n2w(w2n x mod 2^32)=n2w 0:>word 64))as[Z|N].
- exists(2*j+1),(word_lsr x 32);split;[lia|split;[exact High|]];intro Hz.
apply(f_equal w2n)in Z,Hz;rewrite w2n_lsr in Hz;change(w2n(n2w 0:word 64))with 0 in Z,Hz.
rewrite w2n_n2w,N.mod_small in Z by(pose proof(N.mod_lt(w2n x)(2^32)ltac:(discriminate));change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in *;lia).
pose proof(N.div_mod(w2n x)(2^32)ltac:(discriminate))as Parts;apply Nz;rewrite <-(n2w_w2n x)at 1;f_equal;lia.
- exists(2*j),(n2w(w2n x mod 2^32));split;[lia|auto].
Qed.
Theorem YjOn {F}(s t:state 64 F)base j x ret:
j<4 ->eval s(Ycrh j)=Some(ValWord x) ->x<>n2w 0 ->
w2n base+64<=dimword 64 ->Ya s(strlit "p")base ->
evaluate(Yh guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->
exists i w,i<8 /\memaddrs t(YamG base i) /\memory t(YamG base i)=panSem.Word w /\w<>n2w 0.
Proof.
intros J E Nz Room P Run;destruct(YjOm s j x J E Nz)as(i & w & B & Value & Nonzero).
destruct(Yj0L s t base i w ret B Room P Value Run);exists i,w;auto.
Qed.
End QGq.

Module QEL.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq QEG Qx7.
Import QFS QGd QGq.
Definition YNW {F}(s:state 64 F)key:=exists j x,j<4 /\eval s(RField j(Var Local key))=Some(ValWord x) /\x<>n2w 0.
End QEL.

Module QGX.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq QEG Qx7.
Import QFS QGd QGq.
Import QEL QcN QaZ Qbz QbB.
Definition YbFV:=Yh guestFn_u256_divmod.
Definition YepG:=match YbFV with Seq g _=>g|_=>panLang.Skip end.
Definition YbIr i:exp 64:=RField i(Var Local(strlit "b")).
Lemma Yj6q {F}(s t:state 64 F):
evaluate(YepG,s)=(None,t) ->YNW s(strlit "b").
Proof.
change YepG with(If(Cmp asm.Equal(Op asm.Or[YbIr 0;YbIr 1;YbIr 2;YbIr 3])(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip).
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
destruct(eval s(YbIr 0))as[a|]eqn:A;[|discriminate E].
destruct(eval s(YbIr 1))as[b|]eqn:B;[|discriminate E].
destruct(eval s(YbIr 2))as[c|]eqn:C;[|discriminate E].
destruct(eval s(YbIr 3))as[d|]eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0))as[->|X];[|exists 0,x;split;[lia|auto]].
destruct(decide(y=n2w 0))as[->|Y];[|exists 1,y;split;[lia|auto]].
destruct(decide(z=n2w 0))as[->|Z];[|exists 2,z;split;[lia|auto]].
destruct(decide(w=n2w 0))as[->|W];[|exists 3,w;split;[lia|auto]].
change(evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;lazymatch type of E with context[eval ?st ?ex]=>destruct(eval st ex)end;[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.
End QGX.

Module QGe.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq QEG Qx7.
Import QFS QGd QGq.
Import QEL QcN QaZ Qbz QbB.
Import QGX QG QN.
Definition YaXG:=match find_binding(strlit "r")YbFV with Some q=>q|_=>panLang.Skip end.
Definition YaXF(p:prog 64):=match p with DecCall k _ f[_;Const w;Var Local b]_=>
bool_decide(f=strlit "digits_divmod") &&bool_decide(k=strlit "r") &&bool_decide(b=strlit "b") &&bool_decide(w=n2w 8)|_=>false end.
Definition Ytt:=[seq_second;binding_tail;seq_second;seq_second;declaration_tail;seq_second].
Example reached_pack_route:unique_route Ytt YaXF YbFV YaXG /\
slot_route(strlit "b")Ytt YbFV=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdO0 {F}(start s:state 64 F):code start=Yi ->
reached QG.entry_call start YaXG s ->YNW s(strlit "b").
Proof.
intros C At;destruct reached_pack_route as(U & Slot).
destruct(Ye9 _ _ _ _ _ _ U C At)as(v & V & Path).
pose proof(Yre _ _ _ _ _ _ _ U Slot(YN _ _ C _ _ V)Path)as Same.
destruct Path as(q & u & [= <-] & Edge & _).
assert(Selected:evaluate(YepG,v)=(None,u))by(inversion Edge;subst;assumption).
destruct(Yj6q _ _ Selected)as(j & x & J & D & X).
exists j,x;split;[exact J|split;[cbn[eval]in D |- *;rewrite Same;exact D|exact X]].
Qed.
End QGe.

Module Qdlt.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak Qe7 Qfk Qbl QDR QFD Qzp QbD QaC.
Import Qaa QGc QAq QEG Qx7.
Import QFS QGd QGq.
Import QbN Qex QfI Qag QaP Qg1 QaF QaY QzV Qwi QaL.
Local Lemma YjOx {F} key sh f es tail(s t:state 64 F)vs pc ls rt val mid:
evaluate(DecCall key sh f es tail,s)=(None,t) ->OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->shape_of val=sh.
Proof.
intros R Args L D;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite Args,L in R;destruct(clock s=?0);[discriminate R|].
rewrite fix_clock_evaluate,D in R;destruct(_ && _)%bool eqn:Sh;[apply Bool.andb_true_iff in Sh as(X & _);apply bool_decide_spec in X;exact X|discriminate R].
Qed.
Definition YeVn(q j:word 64):=Ygh q j 8.
Theorem YlbT {F}(s t:state 64 F)q j:
code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "j")j ->0<w2n j ->
evaluate(Seq(Ywp(strlit "j"))Yc9y,s)=(None,t) ->
Ya t(strlit "j")(j-n2w 1)%w /\Ya t(strlit "q")q /\
(exists k,Ya t(strlit "k")k) /\
forall addr,addr<>YeVn q(j-n2w 1)%w ->memory t addr=memory s addr.
Proof.
intros C Q J Pos Run;destruct(Ya3 _ _ _ _ Run)as(u & Sub & Rest).
pose proof(YcMD(strlit "j")Yc9y s t j None eq_refl J Run(or_introl eq_refl))as Jt.
destruct(YcU _ _ _ _ Sub)as(value & Read & ->).
pose proof(YfbX(strlit "j")s j J)as Ju;rewrite Sub in Ju.
set(u:=set_var(strlit "j")value s)in *.
assert(Qu:Ya u(strlit "q")q)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q).
destruct(Yhj _ _ _ _ _ _ _ Rest)as(vs & pc & ls & rt & val & z & end_ & Args & L & D & Tail & ->).
assert(Shape:shape_of val=Comb[One;One])by(eapply YjOx;[exact Rest|exact Args|exact L|exact D]).
destruct(YKh val Shape)as[a[b ->]].
assert(Pure:Yx z=Yx u).
{ exact(YsA 5(strlit "div64by32")ltac:(vm_compute;reflexivity)vs pc ls rt ltac:(rewrite <-C;exact L) (set_locals ls(dec_clock u))z _ C D). }
lazymatch type of Tail with evaluate(_,?en)=_=>set(en_:=en)in * end.
destruct(Ya3 _ _ _ _ Tail)as(v & Store & Assign).
assert(Qe:Ya en_(strlit "q")q /\Ya en_(strlit "j")(j-n2w 1)%w)by(unfold en_,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Pair:FLOOKUP(locals en_)(strlit "qr")=Some(panSem.RStruct[ValWord a;ValWord b]))by(unfold en_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:eval en_(RField 0(local_arg "qr"))=Some(ValWord a))by(cbn[local_arg eval];rewrite Pair;reflexivity).
destruct(YbE _ _ _ _ _ _(Yud en_(strlit "q")(strlit "j")q(j-n2w 1)%w 8(proj1 Qe)(proj2 Qe))A Store)as(_ & _ & Frame).
destruct(YcU _ _ _ _ Assign)as(k & K & ->).
assert(Pv:FLOOKUP(locals v)(strlit "qr")=FLOOKUP(locals en_)(strlit "qr"))by(lazymatch type of Store with evaluate(?cmd,_)=_=>exact(Ybl(strlit "qr")cmd eq_refl _ _ _ Store Logic.I)end).
cbn[local_arg eval]in K;rewrite Pv,Pair in K;injection K as <-.
split;[exact Jt|split].
- unfold Ya;rewrite(Ybl(strlit "q") (Seq(Ywp(strlit "j"))Yc9y)eq_refl _ _ _ Run Logic.I);exact Q.
- split;[exists b;unfold Ya,YcP;cbn[set_var set_locals locals];rewrite FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;reflexivity|].
intros addr Sep;change(memory v addr=memory s addr);rewrite Frame by exact Sep;change(memory z addr=memory s addr);rewrite(f_equal fst Pure:memory z=memory u);reflexivity.
Qed.
End Qdlt.

Module QbNm.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak Qe7 Qfk Qbl QDR QFD Qzp QbD QaC.
Import Qaa QGc QAq QEG Qx7.
Import QFS QGd QGq.
Import QbN QaU6 QfI Qag QaP Qg1 QaF QaY QzV Qwi QaL.
Import Q4g Qdlt Qdf Qf2.
Import lemmas.
Lemma YgKp q j addr:w2n q+8*w2n j+8<=w2n addr -> YeVn q j<>addr.
Proof.
intros Hi Eq;pose proof(w2n_lt addr)as Fit;pose proof(Ybbu q(w2n j)ltac:(lia))as Pos.
rewrite n2w_w2n in Pos;unfold YeVn in Eq;rewrite Eq in Pos;lia.
Qed.
Theorem YlbG {F}(s t:state 64 F)q j k addr:
code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "j")j ->Ya s(strlit "k")k ->
w2n q+8*w2n j<=w2n addr ->evaluate(YcaT,s)=(None,t) ->
(exists kw,Ya t(strlit "k")kw) /\memory t addr=memory s addr.
Proof.
remember(clock s)as fuel;revert s j k Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s j k -> C Q J K Room Run.
change YcaT with(While(positive_guard(strlit "j"))(Seq(Ywp(strlit "j"))Yc9y))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s _)as[[[v]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Active;[|injection Run as <-;split;[eauto|reflexivity]].
apply Bool.negb_true_iff in Active;destruct(Ybv8 _ _ _ G ltac:(intro Eq;subst v;discriminate Active))as(w & Slot & Pos).
unfold Ya in Slot;rewrite J in Slot;injection Slot as <-.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
destruct(evaluate(Seq _ _,dec_clock s))as[[r|]u]eqn:Body.
- pose proof(YfQ(Seq(Ywp(strlit "j"))Yc9y)eq_refl(dec_clock s)u _ Body)as Flow;destruct r;try contradiction;discriminate Run.
- destruct(YlbT(dec_clock s)u q j C Q J Pos Body)as(Ju & Qu & (kw & Ku) & W).
assert(Decr:w2n(j-n2w 1)%w=w2n j-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n j);lia]).
pose proof(evaluate_clock _ _ _ _ Body)as Time;change(clock u<=clock s-1)in Time.
destruct(IH(clock u)ltac:(lia)u(j-n2w 1)%w kw eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)Qu Ju Ku ltac:(lia)Run)as(Out & Mem).
split;[exact Out|rewrite Mem;apply W;intro Eq;apply(YgKp q(j-n2w 1)%w addr ltac:(lia));symmetry;exact Eq].
Qed.
End QbNm.

Module QbCm.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak Qe7 Qfk Qbl QDR QFD Qzp QbD QaC.
Import Qaa QGc QAq QEG Qx7.
Import QFS QGd QGq.
Import QbN Qex QfI Qag QaP Qg1 QaF QaY QzV Qwi QaL.
Import Qab QbNm Qdf QaX QJ6.
Lemma Ylbt {F}(s t:state 64 F)q r m addr ret:
code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "m")m ->
w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(YdXe,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Q Rem M Above Sep E;destruct(returned_decl _ _ _ _ _ _ _ E)as(d & z & _ & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(k & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st)in * end.
destruct(YaB Ye7N _ h last ret eq_refl Body)as(b & Init & Tail).
destruct(YcU _ _ _ _ Init)as(val & V & ->).
assert(val=ValWord m)by(unfold Ye7N in *;cbn[eval local_arg]in V;unfold h in V;cbn[locals set_var set_locals]in V;rewrite !FLOOKUP_UPDATE,M in V;injection V as <-;reflexivity).
subst val;set(b:=set_var(strlit "j")(ValWord m)h)in *.
destruct(Ydl YcaT short_finish b last ret(fun a z v E=>YfQ YcaT eq_refl a z _ E)Tail)as(u & Loop & End).
assert(Slots:Ya b(strlit "q")q /\Ya b(strlit "r")r /\Ya b(strlit "j")m /\Ya b(strlit "k")(n2w 0))by(unfold b,h,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Qb & Rb & Jb & Kb).
destruct(YlbG b u q m(n2w 0)addr C Qb Jb Kb Above Loop)as((kw & Ku) & Mem).
assert(Ru:Ya u(strlit "r")r)by(unfold Ya;rewrite(Ybl(strlit "r")YcaT eq_refl _ _ _ Loop Logic.I);exact Rb).
destruct(YcM _ _ _ _ _ _ End)as(v & Write & Exit).
destruct(YbE u v(local_arg "r")(local_arg "k")r kw Ru Ku Write)as(_ & _ & Frame).
apply YaDL in Exit;subst last;change(memory v addr=memory s addr);rewrite Frame by congruence;exact Mem.
Qed.
Theorem Ye8b {F}(s t:state 64 F)q r m addr ret:
code s=Yi ->Ya s(strlit "n")(n2w 1) ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "m")m ->
w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(Yh guestFn_divmnu,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Nn Q R M Above Sep E;rewrite div_dispatch_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i & z & [= <-] & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(j & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st)in * end.
assert(Slots:Ya h(strlit "n")(n2w 1) /\Ya h(strlit "q")q /\Ya h(strlit "r")r /\Ya h(strlit "m")m)
by(unfold h,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Nh & Qh & Rh & Mh).
assert(G:eval h Ye7T=Some(ValWord(n2w 1)))by(cbn[Ye7T eval local_arg];rewrite Nh;reflexivity).
rewrite(evaluate_eqn Yepy)in Body;cbn[Yepy evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body.
destruct(evaluate(YdXe,h))as[[exit|]u]eqn:Branch.
- injection Body as -> ->;exact(Ylbt h last q r m addr ret C Qh Rh Mh Above Sep Branch).
- exfalso;exact(YdtH YdXe eq_refl h u Branch).
Qed.
End QbCm.

Module QbCn.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq Qx7.
Import QFS QGd QGq.
Import QEL QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import QbCm QbNm QZ QfI QEG.
Theorem Yixo {F}(s t:state 64 F)q r m n addr:
code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "mm")m ->Ya s(strlit "n")n ->
0<w2n n<=w2n m ->w2n m<=8 ->w2n q+8*w2n m<=w2n addr ->r<>addr ->
(forall en out ret,reached YVP s(Yh guestFn_divmnu)en ->
Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->
evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->
evaluate(YVP,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & ret & mid & Args & L & Body & _ & ->).
assert(Clock:clock s<>0)by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn YVP)in Bad;cbn[YVP evaluate_body]in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn[division_args List.map local_arg OPT_MMAP eval]in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u"))as[inp|]eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v"))as[den|]eqn:V;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "divmnu")=Some(Yajt,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
assert(E:QJ.entry_call s(strlit "divmnu")division_args pc ls rt)by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn[division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(Y8x _ _ _ _ D _ _ _ _ L)as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:Ya en(strlit "q")q /\Ya en(strlit "r")r /\Ya en(strlit "m")m /\Ya en(strlit "n")n)
by(unfold en,Ya;cbn[Yajt set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe & Re & Me & Ne).
destruct(N.eq_dec(w2n n)1)as[One|Many].
- assert(Eq:n=n2w 1)by(rewrite <-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(Ye8b en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.
End QbCn.

Module QbqU.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq Qx7.
Import QFS QGd QGq.
Import QEL QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import QbCm QbNm QZ QfI QEG.
Import QaP QbCn QrR QnH Qdf.
Lemma Yczs {F} key n tail(s t:state 64 F)base addr ret:
key<>strlit "i" ->n<dimword 64 ->Ya s key base ->w2n base+8*n<=w2n addr ->
evaluate(Seq(YcOr key n)tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(YcOr key n,s)=(None,u) /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\memory u addr=memory s addr.
Proof.
intros Diff Small P Above Run.
destruct(Ydl _ _ _ _ _(fun a z v E=>YfQ(YcOr key n)eq_refl a z _ E)Run)as(u & Clear & Tail).
exists u;split;[exact Clear|split;[exact Tail|]];eapply(Yh3D key n s u addr None Diff Small);[|exact Clear].
intros q i Q I;unfold Ya in Q;rewrite P in Q;injection Q as <-;intro Eq;apply(YgKp base i addr ltac:(lia));symmetry;exact Eq.
Qed.
Definition YTi {F}(s:state 64 F)q r m n:=
Ya s(strlit "q")q /\Ya s(strlit "r")r /\Ya s(strlit "mm")m /\Ya s(strlit "n")n.
Lemma YbAx {F} p(s t:state 64 F)q r m n:
(forall key,List.In key[strlit "q";strlit "r";strlit "mm";strlit "n"] ->framed key p=true) ->
evaluate(p,s)=(None,t) ->YTi s q r m n ->YTi t q r m n.
Proof. intros Safe E(Q & R & M & Nn);unfold YTi,Ya;
repeat split;lazymatch goal with |- FLOOKUP _ ?k = _=>rewrite(Ybl k p(Safe k ltac:(simpl;auto))s t None E Logic.I);assumption end. Qed.
Theorem YlRt {F}(s t:state 64 F)q r m n addr ret:
mapped s ->YTi s q r m n ->0<w2n n<=w2n m ->w2n m<=8 ->
w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached division_tail s(Yh guestFn_divmnu)en ->
Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->
evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(YaB YaKd _ s t ret eq_refl Run)as(a & Reset & Rest).
assert(L1:YTi a q r m n)by(eapply(YbAx YaKd s a q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(YRz _(YsA 4)YaKd eq_refl s a _(proj1 M)Reset)as Ga.
assert(Ma:mapped a)by exact(YP _ _ _ _ Reset M).
destruct(Yczs(strlit "r")8 _ a t r addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1(proj2 L1))Rroom Rest)as(b & Clear & Body & W).
assert(L2:YTi b q r m n)by(eapply(YbAx YbEb a b q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2)as(Qb & Rb & Mb & Nb);pose proof(YP _ _ _ _ Clear Ma)as MapB.
destruct(YaB YVP YbGN b t ret eq_refl Body)as(v & Divide & Finish).
assert(Reach:reached division_tail s YVP b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(Yixo b v q r m n addr(proj1 MapB)Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia)
(fun en out rv R=>Multi en out rv(Yn _ _ _ _ _ _ Reach R))Divide)as D.
pose proof(YRz _(YsA 4)YbGN ltac:(vm_compute;reflexivity)v t _(eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB))Finish)as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.
End QbqU.

Module QbtD.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq Qx7.
Import QFS QGd QGq.
Import QEL QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import QbCm QbNm QZ QfI QEG.
Import QaP QbCn QrR QnH Qdf.
Import QbqU QaX.
Theorem Yk24 {F}(s t:state 64 F)q r m n addr ret:
mapped s ->YTi s q r m n ->0<w2n n ->w2n m<=8 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached scan_suffix s(Yh guestFn_divmnu)en ->
Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->
2<=w2n n<=w2n m ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite Yald in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st)in * end.
assert(Lh:YTi h q r m n)by(unfold h,YTi,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(Yczs(strlit "q")16 _ h last q addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1 Lh)Qroom Body)as(g & Clear & GE & ClearMem).
assert(Lg:YTi g q r m n)by(eapply(YbAx YbEa h g q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(YP _ h g _ Clear M)as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last))in GE.
rewrite(evaluate_eqn(Seq _ _))in GE;cbn[evaluate_body]in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g))as[[exit|]u]eqn:Guard.
- injection GE as -> ->;pose proof(YRz _(YsA 4)shorter ltac:(vm_compute;reflexivity)g last _(proj1 Mg)Guard)as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(Yc9C g u m n(conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg)))))Guard)as(-> & Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite Yald;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(YlRt g last q r m n addr ret Mg Lg(conj Pos Le)Cap ltac:(lia)Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv(Yn _ _ _ _ _ _ Reach R)Q Rem Mm Nn);lia || assumption.
Qed.
End QbtD.

Module QIt.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq Qx7.
Import QFS.
Import QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import QbCm QbNm QZ QfI QEG.
Import QaP QbCn QrR QnH Qdf.
Import QbqU QaX.
Import Qag Qcv Qat QbtD QEL QGq QGd QH0.
Lemma YdKr {F}(s t:state 64 F)ptr addr:
code s=Yi ->Ya s(strlit "v")ptr ->YNW s(strlit "d") ->w2n ptr+64<=w2n addr ->
evaluate(Ybvz,s)=(None,t) ->
memory t addr=memory s addr /\exists i w,i<8 /\memaddrs t(YamG ptr i) /\memory t(YamG ptr i)=panSem.Word w /\w<>n2w 0.
Proof.
intros C V(j & limb & J & Read & Nz)Room Pack.
destruct(YbI _ _ _ _ _ Pack Logic.I)as(vs & pc & ls & sh & ret & z & Args & L & Run & _ & ->).
cbn[OPT_MMAP eval local_arg]in Args;rewrite V in Args;destruct(FLOOKUP(locals s)(strlit "d"))as[den|]eqn:Ord;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(Y8x _ _ _ _ D _ _ _ _ L)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st)in * end.
assert(P:Ya child(strlit "p")ptr)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- apply(Ycnd(strlit "p")_ _ digit_offsets child z ptr addr(Some(panSem.Return ret))P);[|exact Run].
intros off In Eq;assert(off<=56)by(cbn in In;intuition lia);pose proof(w2n_lt addr);apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
- apply(YjOn child z ptr j limb ret J);[|exact Nz|pose proof(w2n_lt addr);lia|exact P|exact Run].
cbn[eval]in Read;rewrite Ord in Read;unfold child,Ycrh;cbn[eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read.
Qed.
Lemma YcAB {F}(s t:state 64 F)key ptr len tail p n ret:
code s=Yi ->Ya s(strlit ptr)p ->eval s len=Some(ValWord n) ->
evaluate(YbgD key ptr len tail,s)=(Some(panSem.Return ret),t) ->
exists w mid last,w2n w<=w2n n /\Yx mid=Yx s /\
(forall i digit,n=n2w 8 ->i<8 ->memaddrs s(YamG p i) ->memory s(YamG p i)=panSem.Word digit ->digit<>n2w 0 ->i<w2n w) /\
reached(YbgD key ptr len tail)s tail(set_var(strlit key)(ValWord w)(set_locals(locals s)mid)) /\
evaluate(tail,set_var(strlit key)(ValWord w)(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C P Nn Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & body & ls & rt & val & mid & last & Args & L & Scan & Next & ->).
assert(Entry:QJ.entry_call s(strlit "digits_len")[local_arg ptr;len]body ls rt).
{ exists vs;split;[exact Args|split;[exact L|]];intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn(YbgD key ptr len tail))in Bad;
cbn[YbgD evaluate_body]in Bad;rewrite Args,L,Zero in Bad;discriminate Bad. }
cbn[OPT_MMAP]in Args;change(eval s(local_arg ptr)=Some(ValWord p))in P;rewrite P,Nn in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_digits_len,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(Y8x _ _ _ _ D _ _ _ _ L)as(-> & ->).
lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Slots:Ya en(strlit "p")p /\Ya en(strlit "n")n)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Slots as(Pe & Ne);destruct(Ydr7 en mid n val Ne Scan)as(w & -> & Bound).
exists w,mid,last;split;[exact Bound|split;[exact(Yf6 no_reads YgZ(Yh guestFn_digits_len)eq_refl en mid _ C Scan)|split]].
- intros i digit Eq I Dom Cell Nz;rewrite Eq in Ne;destruct(Ygsw en mid p i digit _ C I Pe Ne Dom Cell Nz Scan)as(x & [= <-] & X);lia.
- split;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Scan|reflexivity|change(One=rt);unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;congruence]]|auto].
Qed.
End QIt.

Module QcgE.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq Qx7.
Import QFS.
Import QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import QbCm QbNm QZ QfI QEG.
Import QaP QbCn QrR QnH Qdf.
Import QbqU QaX.
Import QbtD QEL QGq QGd QH0.
Import QIt Qab.
Definition YeHa {F} root(s:state 64 F)q r addr:=forall en out ret m n,
reached root s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->
Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n<=w2n m ->w2n m<=8 ->
evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr.
Theorem YixD {F}(s t:state 64 F)q r v u m addr ret:
mapped s ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "v")v ->Ya s(strlit "u")u ->
Ya s(strlit "m")m ->YNW s(strlit "d") ->w2n m<=8 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->w2n v+64<=w2n addr ->
YeHa YbKX s q r addr ->evaluate(YbKX,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Q Rem V U Mm Nz Cap Qroom Rroom Vroom Multi Run.
destruct(YaB Ybvz YbkC s t ret eq_refl Run)as(a & Pack & Pair).
destruct(YdKr s a v addr(proj1 M)V Nz Vroom Pack)as(Mem & i & digit & I & Dom & Cell & Nonzero).
pose proof(Yhv _ _ _ _ Pack)as La;pose proof(YP _ _ _ _ Pack M)as Ma.
assert(Va:Ya a(strlit "v")v)by(unfold Ya;rewrite La;exact V).
destruct(YcAB a t "n" "v" (panLang.Const(n2w 8))_ v(n2w 8)ret(proj1 Ma)Va eq_refl Pair)as(n & mid & z & Nbound & Mg & Positive & Nsite & Tail & End).
specialize(Positive i digit eq_refl I Dom Cell Nonzero).
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ Ma Nsite)).
assert(Bm:Ya b(strlit "m")m /\Ya b(strlit "u")u)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
destruct Bm as(Bm & Bu).
destruct(YcAB b z "mm" "u" (local_arg "m")scan_suffix u m ret(proj1 Mb)Bu Bm Tail)as(mm & mid2 & last & Mbound & Mg2 & _ & Msite & End2 & Ez).
lazymatch type of End2 with evaluate(_,?en)=_=>set(c:=en)in * end.
assert(MapC:mapped c)by(exact(path_mapped _ _ _ _ Mb Msite)).
assert(Lc:YTi c q r mm n)by(unfold YTi,c,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
assert(Reach:reached YbKX s scan_suffix c)by(eapply Yn;[eapply Yn;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]|exact Nsite]|exact Msite]).
rewrite End,Ez,(Yk24 c last q r mm n addr ret MapC Lc ltac:(lia)ltac:(lia)Qroom Rroom).
- change(memory mid2 addr=memory s addr);rewrite(f_equal fst Mg2:memory mid2=memory b);change(memory mid addr=memory s addr);rewrite(f_equal fst Mg:memory mid=memory a);exact Mem.
- intros en out rv R Qe Re Me Ne B;exact(Multi en out rv mm n(Yn _ _ _ _ _ _ Reach R)Qe Re Me Ne B ltac:(lia)).
- exact End2.
Qed.
End QcgE.

Module QbWF.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Import asm.
Import Qwi QbBT QbvG QaP Qa6m QbN.
Import QbBU Qjl Qab Qdx Qu6 Qaix Qrp.
Import QbML QAq Qbhr.
Local Opaque evaluate.
Import QbWu QbWv Qb79 QaC QaY Qbi Qaa.
Definition YaAT {F}(key:mlstring)(m n:word 64)(lo hi:N)(s:state 64 F):=
code s=Yi /\Ya s(strlit "m")m /\Ya s(strlit "n")n /\
forall w,Ya s key w ->lo<=w2n w<=hi.
Definition Ybc7 key(g:exp 64):(N*N):=match g with
|Cmp asm.Lower(panLang.Const z)(Var Local k)=>if decide(z=n2w 0 /\k=key)then(1,16)else(0,16)
|Cmp asm.Lower(Var Local k)(Var Local bound)=>if decide(k=key /\(bound=strlit "m" \/bound=strlit "n"))then(0,8)else(0,16)
|_ =>(0,16)end.
Lemma Yixq {F}(s:state 64 F)key m n lo hi g w:
w2n m<=8 ->w2n n<=8 ->hi<=16 ->YaAT key m n lo hi s ->
eval s g=Some(ValWord w) ->w<>n2w 0 ->
let '(l,h):=Ybc7 key g in YaAT key m n(N.max lo l)(N.min hi h)(dec_clock s).
Proof.
intros M N H(C & Mm & Nn & R)G Nz.
assert(Default:YaAT key m n(N.max lo 0)(N.min hi 16)(dec_clock s)).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros v V;destruct(R _ V);lia. }
unfold Ybc7;destruct g;try exact Default.
destruct c;try exact Default;destruct g1;try exact Default.
- destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & ->)|];[|exact Default].
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(Ya s key a)in A;destruct(R _ A)as(L & U).
cbn[eval]in G;rewrite A in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 0:word 64))with 0 in G.
destruct(N.ltb_spec 0(w2n a));[lia|injection G as <-;contradiction].
- destruct v;try exact Default;destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & [->| ->])|];try exact Default.
all:split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(Ya s key a)in A;destruct(R _ A)as(L & U);
cbn[eval]in G;rewrite A in G;rewrite Mm in G || rewrite Nn in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;
lazymatch type of G with context[(w2n a <? ?v)%N]=>destruct(N.ltb_spec(w2n a)v)end;[lia|injection G as <-;contradiction].
Qed.
End QbWF.

Module Qb8H.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Import asm.
Import Qwi QbBT QbvG QaP Qa6m QbN.
Import QbBU Qjl Qab Qdx Qu6 Qaix Qrp.
Import QbML QAq Qbhr.
Local Opaque evaluate.
Import QbWF QbWu QbWv QaC QaY Qbi Qax.
Section Flow.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(YaAT(F:=F)key m n).
Definition YcjJ p l h:=if framed key p then St l h else St 0 16.
Definition YaGm p l h:=Yapo p(St l h) (YcjJ p l h) (St 0 16).
Lemma Yd5b l h s:h<=16 ->St l h s ->St 0 16 s.
Proof. intros Cap(C & M & Nn & V);split;[exact C|split;[exact M|split;[exact Nn|]]];intros w H;destruct(V _ H);lia. Qed.
Lemma YbpP p l h s:h<=16 ->YcjJ p l h s ->St 0 16 s.
Proof. unfold YcjJ;destruct(framed key p);intros H S;[apply(Yd5b l h s H S)|exact S]. Qed.
Lemma YbGL p l h:Yapo p(St l h)(St 0 16)(St 0 16) ->YaGm p l h.
Proof.
intros(Post & Obs);split;[|exact Obs];intros s t H E;pose proof(Post _ _ H E)as W.
unfold YcjJ;destruct(framed key p)eqn:Frame;[|exact W].
destruct W as(C & M & Nn & _);destruct H as(_ & _ & _ & R);split;[exact C|split;[exact M|split;[exact Nn|]]].
intros a A;apply R;unfold Ya in *;rewrite <-(Ybl _ _ Frame _ _ _ E Logic.I);exact A.
Qed.
Lemma YfIo p l h:
framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->
forall s t,St l h s ->evaluate(p,s)=(None,t) ->St l h t.
Proof.
intros K M Nn s t(C & Mm & N & R)E;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
split;[unfold Ya;rewrite(Ybl _ _ M _ _ _ E Logic.I);exact Mm|].
split;[unfold Ya;rewrite(Ybl _ _ Nn _ _ _ E Logic.I);exact N|].
intros a A;apply R;unfold Ya in *;rewrite <-(Ybl _ _ K _ _ _ E Logic.I);exact A.
Qed.
Lemma YfIs p l h:excludes_site Ycd8 YbqK p=true ->
framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->YaGm p l h.
Proof.
intros Ex K M Nn;unfold YaGm,YcjJ;rewrite K;apply YfrH;[exact Ex|intros s H;exact(proj1 H)|exact(YfIo p l h K M Nn)].
Qed.
Lemma counter_store a e l h:h<=16 ->YaGm(panLang.Store a e)l h.
Proof. intro Cap;apply YhEX;[intros s;apply(Yd5b l h s Cap)|apply YfIo;reflexivity]. Qed.
Lemma YfIp a b l h:h<=16 ->YaGm a l h ->
YaGm b(if framed key a then l else 0)(if framed key a then h else 16) ->YaGm(Seq a b)l h.
Proof.
intros Cap A B;apply YbGL;eapply YhEW;[exact A|].
destruct(framed key a)eqn:K;unfold YcjJ at 1;rewrite K.
- refine(YbCo b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(YbpP b l h s Cap Q)].
- refine(YbCo b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(YbpP b 0 16 s(N.le_refl _)Q)].
Qed.
End Flow.
End Qb8H.

Module QcDi.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Import asm.
Import Qwi QbBT QbvG QaP Qa6m QbN.
Import QbBU Qjl Qab Qdx Qu6 Qaix Qrp.
Import QbML QAq Qbhr.
Local Opaque evaluate.
Import QbWF Qb79 QbWu QbWv QaC QaY Qbi.
Definition Ybda {F} (key:mlstring)(m n:word 64)l h(e:exp 64):=
forall(s:state 64 F)w,YaAT key m n l h s ->eval s e=Some(ValWord w) ->w2n w<=16.
Lemma YfIh {F} key m n l h:@Ybda F key m n l h(panLang.Const(n2w 0)).
Proof. intros s w _[= <-];change(0<=16);lia. Qed.
Lemma YfIk {F} key m n l h k:
(k=strlit "m" \/k=strlit "n") ->w2n m<=8 ->w2n n<=8 ->@Ybda F key m n l h(Var Local k).
Proof. intros[-> | ->]M N s w(_ & Mm & Nn & _)E;cbn[eval]in E;rewrite Mm in E || rewrite Nn in E;injection E as <-;lia. Qed.
Lemma Yicl {F} key m n l h k:
((k=key /\0<l /\h<=16) \/(k=strlit "m" /\1<=w2n m<=8) \/(k=strlit "n" /\1<=w2n n<=8)) ->
@Ybda F key m n l h(Op asm.Sub[Var Local k;panLang.Const(n2w 1)]).
Proof.
intros Bound s w(_ & M & Nn & K)E.
cbn[eval extra.OPT_MMAP]in E;destruct(FLOOKUP(locals s)k)as[[[a]| |]|]eqn:A;try discriminate E;injection E as <-.
assert(Fit:1<=w2n a<=16).
{ destruct Bound as[(-> & L & H)|[(-> & L)|(-> & L)]].
- destruct(K a A);lia.
- change(Ya s(strlit "m")a)in A;unfold Ya in M,A;rewrite M in A;injection A as <-;lia.
- change(Ya s(strlit "n")a)in A;unfold Ya in Nn,A;rewrite Nn in A;injection A as <-;lia. }
change(w2n(a-n2w 1)%w<=16);rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n a);lia].
Qed.
Lemma YfIn {F} key m n l h:
h<16 ->@Ybda F key m n l h(increment key(n2w 1)).
Proof.
intros H s w(_ & _ & _ & Range)E;cbn[increment eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals s)key)as[[[a]| |]|]eqn:A;try discriminate E;injection E as <-;destruct(Range a A)as(_ & Cap).
rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.le_trans with(w2n a+1);[apply N.Div0.mod_le|lia].
Qed.
Lemma Yich {F} key m n l h:
w2n n<=w2n m<=8 ->@Ybda F key m n l h Qb79.count_expr.
Proof.
intros MN s w(_ & M & Nn & _)E;change(eval s(Op asm.Add[Op asm.Sub[Var Local(strlit "m");Var Local(strlit "n")];panLang.Const(n2w 1)])=Some(ValWord w))in E;cbn[eval extra.OPT_MMAP]in E;rewrite M,Nn in E.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some(ValWord w))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
rewrite count_value;[lia|lia|change(w2n m+1<18446744073709551616);lia].
Qed.
End QcDi.

Module QcU4.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Import asm.
Import Qwi QbBT QbvG QaP Qa6m QbN.
Import QbBU Qjl Qab Qdx Qu6 Qaix Qrp.
Import QbML QAq Qbhr.
Local Opaque evaluate.
Import QbWF QcDi Qb8H QbWu QbWv QaC QaY Qbi Qax.
Section Scopes.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(YaAT(F:=F)key m n).
Local Abbreviation Aud:=(YaGm(F:=F)key m n).
Lemma YfIf(s t:state 64 F)name v l h: name<>strlit "m" ->name<>strlit "n" ->name<>key ->
code t=code s ->St l h s ->St l h(set_var name v(set_locals(locals s)t)).
Proof.
intros Nm Nn Nk C(Cs & M & Nw & R).
split;[exact(eq_trans C Cs)|];unfold Ya in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);congruence || auto.
Qed.
Lemma Yekk(s t:state 64 F)name l h:name<>strlit "m" ->name<>strlit "n" ->
h<=16 ->St l h s ->St 0 16 t ->St 0 16(YcP s t name).
Proof.
intros Nm Nn Cap(Cs & M & Nw & R)(Ct & Mt & Nt & Rt);split;[exact Ct|].
split;[exact(YcI s t name _ _ Nm Mt)|split;[exact(YcI s t name _ _ Nn Nt)|]].
intros w W;unfold Ya,YcP in W;cbn[set_locals locals]in W;unfold res_var in W.
destruct(FLOOKUP(locals s)name)eqn:Old;rewrite FLOOKUP_UPDATE in W || rewrite DOMSUB_FLOOKUP_THM in W;
destruct(decide _)as[Eq|Ne];try solve[apply Rt;exact W|discriminate W].
subst name;injection W as W;rewrite W in Old;destruct(R _ Old);lia.
Qed.
Lemma YfIi name sh e b l h:
name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->
Aud b l h ->Aud(Dec name sh e b)l h.
Proof.
intros Nm Nn Nk Cap Body;apply YbGL.
eapply YfrG;[intros;eapply(YfIf _ _ name);eauto|exact Body|].
intros s t H T;apply(Yekk s t name l h Nm Nn Cap H);exact(YbpP key m n b l h t Cap T).
Qed.
Lemma YfIg name sh f args b l h:
name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->YbqK f=true ->
Aud b l h ->Aud(DecCall name sh f args b)l h.
Proof.
intros Nm Nn Nk Cap Read Body;apply YbGL.
eapply YhEU;[exact Read|intros s H;exact(proj1 H)| |exact Body|].
- intros s vs pc ls rt v z H _ E;apply(YfIf s z name v l h Nm Nn Nk);[exact(evaluate_code_invariant _ _ _ _ E)|exact H].
- intros s t H T;apply(Yekk s t name l h Nm Nn Cap H);exact(YbpP key m n b l h t Cap T).
Qed.
Lemma YfIq s keyval l h:key<>strlit "m" ->key<>strlit "n" ->St l h s ->
(forall w,keyval=ValWord w ->w2n w<=16) ->St 0 16(set_var key keyval s).
Proof.
intros Nm Nn(C & M & Nw & _)Range;split;[exact C|];unfold Ya in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);try congruence;split;[exact M|split;[exact Nw|]];intros w Eq;injection Eq as Ev;split;[lia|apply Range;exact Ev].
Qed.
Lemma YfIe e l h:key<>strlit "m" ->key<>strlit "n" ->Ybda(F:=F)key m n l h e ->
Aud(Assign Local key e)l h.
Proof.
intros Nm Nn R;apply YbGL;apply YfrH;[reflexivity|intros s H;exact(proj1 H)|].
intros s t H E;destruct(YcU _ _ _ _ E)as(v & A & ->).
apply(YfIq s v l h Nm Nn H);intros w ->;exact(R s w H A).
Qed.
Lemma YfIj sh e b l h:key<>strlit "m" ->key<>strlit "n" ->h<=16 ->Ybda(F:=F)key m n l h e ->
Aud b 0 16 ->Aud(Dec key sh e b)l h.
Proof.
intros Nm Nn Cap R Body;apply YbGL;eapply YfrG;[|exact Body|].
- intros s v H A;apply(YfIq s v l h Nm Nn H);intros w ->;exact(R s w H A).
- intros s t H T;apply(Yekk s t key l h Nm Nn Cap H);exact(YbpP key m n b 0 16 t(N.le_refl _)T).
Qed.
End Scopes.
End QcU4.

Module QcU5.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Import asm.
Import Qwi QbBT QbvG QaP Qa6m QbN.
Import QbBU Qjl Qab Qdx Qu6 Qaix Qrp.
Import QbML QAq Qbhr.
Local Opaque evaluate.
Import QbWF Qb8H QbWu QbWv Qdf.
Section Control.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(YaAT(F:=F)key m n).
Local Abbreviation Aud:=(YaGm(F:=F)key m n).
Lemma YfIl g a b l h:h<=16 ->Aud a l h ->Aud b l h ->Aud(If g a b)l h.
Proof.
intros Cap A B;apply YbGL;apply YhEV.
- refine(YbCo a _ _ _ _ _ _ _ A);[intros s H;exact(proj1 H)|intros s P;exact(YbpP key m n a l h s Cap P)].
- refine(YbCo b _ _ _ _ _ _ _ B);[intros s H;exact(proj1 H)|intros s P;exact(YbpP key m n b l h s Cap P)].
Qed.
Lemma Yicm g b l h:w2n m<=8 ->w2n n<=8 ->h<=16 ->ordinary_with_bytes b=true ->
Aud b(fst(Ybc7 key g))(snd(Ybc7 key g)) ->Aud(While g b)l h.
Proof.
intros M N Cap O B;apply YbGL;refine(YbCo(While g b) (St 0 16)(St 0 16)(St 0 16)(St l h)(St 0 16)_ _ _);[intros s P;exact(Yd5b key m n l h s Cap P)|intros;assumption|].
eapply YfrI with(T:=St(fst(Ybc7 key g))(snd(Ybc7 key g)));[|exact O|].
- intros s w H G Nz;pose proof(Yixq s key m n 0 16 g w M N(N.le_refl _)H G Nz)as On.
destruct(Ybc7 key g)as[lo hi];cbn[fst snd]in *;destruct On as(C & Mm & Nn & Bounds).
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;destruct(Bounds a A);lia.
- refine(YbCo b _ _ _ _ _ _ _ B);[intros;assumption|].
intros s Q;apply(YbpP key m n b(fst(Ybc7 key g))(snd(Ybc7 key g))s);[|exact Q].
unfold Ybc7;destruct g;try reflexivity;destruct c;try reflexivity;destruct g1;try reflexivity;
destruct g2;try reflexivity;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;cbn;lia.
Qed.
End Control.
End QcU5.

Module QcDj.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Import asm.
Import Qwi QbBT QbvG QaP Qa6m QbN.
Import QbBU Qjl Qab Qdx Qu6 Qaix Qrp.
Import QbML QAq Qbhr.
Local Opaque evaluate.
Import QbWF QcDi Qb8H QcU4 QcU5 QbWu.
Ltac closed_nat_range:=first[lia|solve[vm_compute;discriminate || reflexivity]].
Ltac divider_assignment:=
first[apply YfIh
|apply YfIk;[left;reflexivity|lia|lia]
|apply YfIk;[right;reflexivity|lia|lia]
|apply Yicl;first[solve[left;split;[reflexivity|split;closed_nat_range]]|solve[right;left;split;[reflexivity|lia]]|solve[right;right;split;[reflexivity|lia]]]
|apply YfIn;closed_nat_range
|apply Yich;lia].
Ltac divider_audit_step:=
first[solve[apply YfIs;vm_compute;reflexivity]
|apply counter_store;closed_nat_range
|apply YfIe;[discriminate|discriminate|divider_assignment]
|apply YfIp;[closed_nat_range| |]
|apply YfIl;[closed_nat_range| |]
|apply Yicm;[lia|lia|closed_nat_range|vm_compute;reflexivity|]
|apply YfIj;[discriminate|discriminate|closed_nat_range|divider_assignment|]
|apply YfIi;[discriminate|discriminate|discriminate|closed_nat_range|]
|apply YfIg;[discriminate|discriminate|discriminate|closed_nat_range|reflexivity|]].
Theorem Yixr {F} m n:2<=w2n n<=w2n m ->w2n m<=8 ->
YaGm(F:=F)(strlit "i")m n(Yh guestFn_divmnu)0 16 /\
YaGm(F:=F)(strlit "j")m n(Yh guestFn_divmnu)0 16.
Proof.
intros Low Cap;split;cbn[Yh guestFn_divmnu body];repeat divider_audit_step.
Qed.
End QcDj.

Module QcU6.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq Qx7.
Import QFS.
Import QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import QbCm QbNm QZ QfI QEG.
Import QaP QbCn QrR QnH Qdf.
Import QbqU QaX.
Import QbtD QEL QGq QGd QH0.
Import QIt.
Import QcgE.
Import lemmas.
Import QbWv Qah Qdq Qax Qbz.
Definition Yd55(e:exp 64):option N:=match e with
|Op asm.Add[Var Global g;panLang.Const w]=>if decide(g=Yg3)then Some(w2n w)else None|_=>None end.
Lemma YlRy {F}(s:state 64 F)ws e off w:
FLOOKUP(globals s)Yg3=Some(ValWord ws) ->Yd55 e=Some off ->
eval s e=Some(ValWord w) ->w2n w<=w2n ws+off.
Proof.
intros G K E;unfold Yd55 in K;destruct e;try discriminate K;destruct b;try discriminate K;
destruct l as[|a[|c[|other rest]]];try discriminate K;destruct a;try discriminate K;destruct v;try discriminate K;
destruct c;try discriminate K;destruct(decide _)as[->|];[injection K as <-|discriminate K].
cbn[eval extra.OPT_MMAP]in E;rewrite G in E;injection E as <-;rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;apply N.Div0.mod_le.
Qed.
Definition Yd6Q(key:mlstring)cap(name:mlstring)e:=if decide(key=name)then
match Yd55 e with Some off=>off<=?cap|None=>false end else true.
Lemma YhN2 {F}(s:state 64 F)ws key cap e w:
FLOOKUP(globals s)Yg3=Some(ValWord ws) ->Yd6Q key cap key e=true ->
eval s e=Some(ValWord w) ->w2n w<=w2n ws+cap.
Proof. intros G K E;unfold Yd6Q in K;destruct(decide(key=key));[|contradiction].
destruct(Yd55 e)as[off|]eqn:Off;[apply N.leb_le in K|discriminate K].
pose proof(YlRy s ws e off w G Off E);lia. Qed.
Fixpoint pointer_stays_bounded key cap(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>pointer_stays_bounded key cap a &&pointer_stays_bounded key cap b
|While _ b=>pointer_stays_bounded key cap b
|Dec name _ e b=>Yd6Q key cap name e &&pointer_stays_bounded key cap b
|DecCall name _ f _ b=>negb(bool_decide(key=name)) &&YbqK f &&pointer_stays_bounded key cap b
|panLang.Call(Some(None,None))f _=>YbqK f
|panLang.Call _ _ _=>false
|_=>framed key p end.
Lemma YkaU key cap p:pointer_stays_bounded key cap p=true ->framed key p=true.
Proof.
induction p;cbn[pointer_stays_bounded framed];intros H;try assumption;
repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end;try solve[auto|apply andb_true_iff;auto].
destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate;reflexivity.
Qed.
Definition Ybzb {F}(s:state 64 F)key cap:=forall w,Ya s key w ->w2n w<=cap.
Lemma YgDP {F} p(s t:state 64 F)r key cap bound:
pointer_stays_bounded key cap p=true ->evaluate(p,s)=(r,t) ->resumes r ->Ybzb s key bound ->Ybzb t key bound.
Proof. intros P E Good B w H;apply B;unfold Ya in *;rewrite <-(Ybl key p(YkaU key cap p P)s t r E Good);exact H. Qed.
Lemma YfwU {F}(start:state 64 F)root ws key cap:
code start=Yi ->FLOOKUP(globals start)Yg3=Some(ValWord ws) ->keeps_key Yg3 YJm root=true ->
pointer_stays_bounded key cap root=true ->Ybzb start key(w2n ws+cap) ->
forall a e u,reached root start(panLang.Store a e)u ->Ybzb u key(w2n ws+cap).
Proof.
intros C W Stable OK Init.
assert(All:forall p s,reached root start p s ->(pointer_stays_bounded key cap p=true /\Ybzb s key(w2n ws+cap)) \/excludes_site Ycd8 YbqK p=true).
{ intros p s R;induction R as[|p s q u At IH Edge];[left;auto|].
pose proof(YN _ _ C _ _ At)as Cs.
destruct IH as[(P & B)|Ex];[|right;exact(YDk _ _ divider_reads_closed _ _ _ _ Cs Edge Ex)].
assert(G:FLOOKUP(globals s)Yg3=Some(ValWord ws))by(rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _ C Stable At));exact W).
destruct Edge;cbn[pointer_stays_bounded]in P;
repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end.
- left;split;[assumption|intros w L];unfold Ya in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L.
destruct(decide _)as[Eq|Ne];[subst x|apply B;exact L].
injection L as L;subst val;eapply(YhN2 s ws key cap e w);eassumption.
- left;auto.
- left;split;[assumption|eapply YgDP;[|eassumption|exact Logic.I|exact B];eassumption].
- left;destruct(negb _);auto.
- right;assert(Allow:YbqK f=true)by(destruct kind as[[dst handler]|];[destruct dst,handler|];try discriminate P;exact P).
match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>exact(Yeh _ _ divider_reads_closed _ _ _ _ _ _ Cs A Allow)end.
- right;match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>exact(Yeh _ _ divider_reads_closed _ _ _ _ _ _ Cs A ltac:(assumption))end.
- left;auto.
- left;split;[exact P|eapply YgDP;[exact P|eassumption| |exact B]].
match goal with H:_=None \/_=Some panSem.Continue|-_=>destruct H as[->| ->];exact Logic.I end.
- destruct dst;discriminate P.
- left;split;[assumption|intros w L];unfold Ya in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;destruct(decide _)as[Eq|Ne];[subst;exfalso;match goal with X:negb(bool_decide _)=true|-_=>rewrite bool_decide_eq_true_2 in X by reflexivity;discriminate X end|apply B;exact L]. }
intros a e u R;destruct(All _ _ R)as[(_ & B)|Ex];[exact B|discriminate Ex].
Qed.
End QcU6.

Module QcU7.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq QEG Qx7.
Import QFS QGd QGq.
Import QEL QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import Qch Qax.
Definition YdsI(p:prog 64):=match p with
|Dec i One _(Dec j One _(Seq(If(Cmp asm.Equal(Var Local n)(panLang.Const w)) (Dec d One(panLang.Load One(Var Local v)) (Dec k One _ _))_) (Dec un One _(Dec vn One _ _))))=>
bool_decide(i=strlit "i" /\j=strlit "j" /\n=strlit "n" /\d=strlit "d" /\v=strlit "v" /\k=strlit "k" /\un=strlit "un" /\vn=strlit "vn" /\w=n2w 1)|_=>false end.
Definition YfRn f:=bool_decide(f=strlit "divmnu").
Example divider_entry_shape:YdsI(Yh guestFn_divmnu)=true /\
forallb(YqF YdsI YfRn)(functions guestAst)=true /\
forallb(YaE(YhI YdsI(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. split;[reflexivity|split].
- vm_compute;reflexivity.
- vm_compute;reflexivity.
Qed.
Theorem YfRm {F}(s en:state 64 F):code s=Yi ->
reached scan_body s(Yh guestFn_divmnu)en ->
forall key,List.In key(map strlit["i";"j";"un";"vn"]) ->FLOOKUP(locals en)key=None.
Proof.
intros C R key Member;destruct divider_entry_shape as(Mark & Decls & Parents).
destruct(Ygb YdsI(fun _=>false)YfRn Decls Parents scan_body s en(Yh guestFn_divmnu)C eq_refl eq_refl R Mark)
as(p & u & At & _ & [Bad|(f & args & ls & rt & Filt & _ & (vs & A & Look & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Filt;subst f.
assert(Fn:FLOOKUP Yi(strlit "divmnu")=Some(Yajt,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as LS SH;subst|discriminate Look].
destruct vs as[|a[|b[|c[|d[|e[|f rest]]]]]];
destruct Member as[<-|[<-|[<-|[<-|[]]]]];reflexivity.
Qed.
End QcU7.

Module QcqG.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq Qx7.
Import QFS.
Import QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import QbCm QbNm QZ QfI QEG.
Import QaP QbCn QrR QnH Qdf.
Import QbqU QaX.
Import QbtD QEL QGq QGd QH0.
Import QIt.
Import QcgE.
Import QbWF Qb8H QcDj QcU6 QcU7 Qdq Qah QcpR QasH.
Import lemmas.
Theorem Yjx8 {F}(s:state 64 F)ws addr:
mapped s ->FLOOKUP(globals s)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
YeHa QAq.scan_body s(ws+n2w 216)%w(ws+n2w 352)%w addr.
Proof.
intros M W Room en out ret m n At Q R Mm Nn Length Cap Run.
set(div:=Yh guestFn_divmnu)in *.
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Stable:keeps_key Yg3 YJm div=true)by reflexivity.
assert(We:FLOOKUP(globals en)Yg3=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _ workspace_table_checked QAq.scan_body s div en(proj1 M)eq_refl At));exact W. }
pose proof(YfRm s en(proj1 M)At)as Fresh.
assert(Free:forall key,List.In key(map strlit["i";"j";"un";"vn"]) ->forall cap,Ybzb en key cap).
{ intros key In bound w H;unfold Ya in H;rewrite(Fresh _ In)in H;discriminate. }
assert(Ptrs:forall key off,((key=strlit "q" /\off=216) \/(key=strlit "r" /\off=352) \/(key=strlit "un" /\off=0) \/(key=strlit "vn" /\off=144)) ->
forall a e u,reached div en(panLang.Store a e)u ->Ybzb u key(w2n ws+off)).
{ intros key off Choices;apply(YfwU en div ws key off C We Stable).
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];vm_compute;reflexivity.
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
+ intros w H;unfold Ya in Q,H;rewrite Q in H;injection H as <-;rewrite Yq by(pose proof(w2n_lt addr);lia);lia.
+ intros w H;unfold Ya in R,H;rewrite R in H;injection H as <-;rewrite Yq by(pose proof(w2n_lt addr);lia);lia.
+ apply Free;simpl;auto.
+ apply Free;simpl;auto. }
destruct(Yixr(F:=F)m n Length Cap)as(I & J).
assert(Idx:forall k,k=strlit "i" \/k=strlit "j" ->forall a e u,reached div en(panLang.Store a e)u ->YaAT k m n 0 16 u).
{ intros k K;assert(S:YaAT k m n 0 16 en).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros w H;split;[lia|apply(Free k ltac:(destruct K as[->| ->];simpl;auto)16 w H)]. }
destruct K as[->| ->];[exact(fun a e u=>proj2 I en u a e S)|exact(fun a e u=>proj2 J en u a e S)]. }
apply(Yhlb en out(w2n ws)addr(Some(panSem.Return ret))C Room);[|exact Run].
intros pat e u dst Member Site Dest key b w Bound H.
destruct(Idx _(or_introl eq_refl)_ _ _ Site)as(_ & Mu & Nu & Ui).
unfold Ycls,YdsL in Bound.
destruct(decide(key=strlit "q"))as[->|Nq];[injection Bound as <-;exact(Ptrs _ _(or_introl(conj eq_refl eq_refl))_ _ _ Site w H)|].
destruct(decide(key=strlit "r"))as[->|Nr];[injection Bound as <-;exact(Ptrs _ _(or_intror(or_introl(conj eq_refl eq_refl)))_ _ _ Site w H)|].
destruct(decide(key=strlit "vn"))as[->|Nv];[injection Bound as <-;exact(Ptrs _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))_ _ _ Site w H)|].
destruct(decide(key=strlit "un"))as[->|Nu0];[injection Bound as <-;exact(Ptrs _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))_ _ _ Site w H)|].
destruct(decide(key=strlit "n"))as[->|Nn0];[injection Bound as <-;unfold Ya in H,Nu;rewrite Nu in H;injection H as <-;cbn[YbNZ fst snd];lia|].
cbn[List.existsb]in Bound.
destruct(bool_decide(key=strlit "i"))eqn:Ki;[apply bool_decide_spec in Ki;subst key;injection Bound as <-;exact(proj2(Ui _ H))|].
destruct(bool_decide(key=strlit "j"))eqn:Kj;[apply bool_decide_spec in Kj;subst key;injection Bound as <-;exact(proj2(proj2(proj2(proj2(Idx _(or_intror eq_refl)_ _ _ Site)))_ H))|].
destruct(bool_decide(key=strlit "m"))eqn:Km;[apply bool_decide_spec in Km;subst key;injection Bound as <-;unfold Ya in H,Mu;rewrite Mu in H;injection H as <-;cbn[YbNZ fst snd];lia|discriminate Bound].
Qed.
End QcqG.

Module QcqH.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq Qx7.
Import QFS.
Import QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import QbCm QbNm QZ QfI QEG.
Import QaP QbCn QrR QnH Qdf.
Import QbqU QaX.
Import QbtD QEL QGq QGd QH0.
Import QIt.
Import QcgE.
Theorem Yiud {F}(s t:state 64 F)ws u m addr ret:
mapped s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->Ya s(strlit "u")u ->
Ya s(strlit "m")m ->YNW s(strlit "d") ->w2n m<=8 ->w2n ws+640<=w2n addr ->
YeHa scan_body s(ws+n2w 216)%w(ws+n2w 352)%w addr ->
evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M W U Mm(j & limb & J & Read & Nz)Cap Room Multi E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(q & z & Q & T1 & ->).
change(eval s(Yab1 216)=Some q)in Q;rewrite(Yaiq s ws 216 W)in Q;injection Q as <-.
destruct(returned_decl _ _ _ _ _ _ _ T1)as(r & z2 & Rr & T2 & ->).
lazymatch type of Rr with eval ?st _=_=>change(eval st(Yab1 352)=Some r)in Rr;rewrite(Yaiq st ws 352 W)in Rr end;injection Rr as <-.
destruct(returned_decl _ _ _ _ _ _ _ T2)as(v & z3 & Pv & T3 & ->).
lazymatch type of Pv with eval ?st _=_=>change(eval st(Yab1 560)=Some v)in Pv;rewrite(Yaiq st ws 560 W)in Pv end;injection Pv as <-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(h:=st)in * end.
assert(Reach:reached scan_body s YbKX h).
{ unfold h;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;[exact(Yaiq s ws 216 W)|reflexivity]]|apply dec_run;[exact(Yaiq _ ws 352 W)|reflexivity]]|apply dec_run;[exact(Yaiq _ ws 560 W)|reflexivity]]. }
assert(Slots:Ya h(strlit "q")(ws+n2w 216)%w /\Ya h(strlit "r")(ws+n2w 352)%w /\Ya h(strlit "v")(ws+n2w 560)%w /\Ya h(strlit "u")u /\Ya h(strlit "m")m /\FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals s)(strlit "d"))by(unfold h,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 7).
destruct Slots as(Qh & Rh & Vh & Uh & Mh & D).
assert(Nh:YNW h(strlit "d"))by(exists j,limb;split;[exact J|split;[cbn[eval]in Read |- *;rewrite D;exact Read|exact Nz]]).
pose proof(w2n_lt addr)as Fit.
eapply(YixD h z3 _ _ _ _ _ addr ret M Qh Rh Vh Uh Mh Nh Cap);try solve[rewrite Yq by lia;lia].
- intros en out rv mm n R;apply(Multi en out rv mm n(Yn _ _ _ _ _ _ Reach R)).
- exact T3.
Qed.
End QcqH.

Module QIa.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq Qx7.
Import QFS QGd QGq.
Import QEL QcN QaZ Qbz QbB.
Import QGX QG QN.

Import Qdq QGe QEG.
Definition YcOs(numerator:bool):=strlit(if numerator then "u" else "v").
Definition Ydr3(numerator:bool):=strlit(if numerator then "a" else "d").
Definition Ybqr(numerator:bool):N:=if numerator then 424 else 560.
Definition Yaxb(numerator:bool):prog 64:=panLang.Call(Some(None,None))(strlit "u256_to_digits")[Var Local(YcOs numerator);Var Local(Ydr3 numerator)].
Definition YeOA num(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[Var Local k;Var Local x]=>bool_decide(f=strlit "u256_to_digits" /\k=YcOs num /\x=Ydr3 num)
|_=>false end.
Definition Yj0v(num:bool):=if num then YaXG else YbkC.
Definition Yj0C num:=Dec(YcOs num)One(Yab1(Ybqr num))(Seq(Yaxb num)(Yj0v num)).
Example pack_buffer_route num:unique_route[declaration_tail;seq_first](YeOA num)(Yj0C num)(Yaxb num).
Proof. destruct num;vm_compute;repeat split;reflexivity. Qed.
Theorem YgL4 {F}num(start s:state 64 F)ws:
code start=Yi ->reached QG.entry_call start(Yaxb num)s ->FLOOKUP(globals s)Yg3=Some(ValWord ws) ->
Ya s(YcOs num)(ws+n2w(Ybqr num))%w.
Proof.
intros C Site W;destruct(Ye9 _ _ _ _ _ _(pack_buffer_route num)C Site)
as(p & At & b & t & [= <-] & Edge & q & u & [= <-] & Step & _ & ->).
inversion Edge;subst;inversion Step;subst.
match goal with A:eval ?st ?e=Some ?v|-_=>change(eval st(Yab1(Ybqr num))=Some v)in A;assert(G:FLOOKUP(globals st)Yg3=Some(ValWord ws))by exact W;rewrite(Yaiq st ws _ G)in A;injection A as <- end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
all:destruct num;discriminate.
Qed.
End QIa.

Module QHO.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR QnH Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq QEG Qx7.
Import QFS QGd QGq.
Import QEL QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import Qch Qax.
Import QIa QaB QaU Qao.
Definition Yfg7 f:=existsb(fun x=>bool_decide(f=strlit x))
["alloc";"bit_length64";"calculate_base_fee_per_gas";"calculate_blob_gas_price";"calculate_excess_blob_gas";"check_gas_limit";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"encode_header";"header_hash";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"memcpy";"memeq";"memzero";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_put_u256";"rlp_write_header";"taylor_exponential";"trap_with";"u256_add";"u256_bit_length";"u256_byte_length";"u256_div";"u256_divmod";"u256_eq";"u256_from_word";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mul";"u256_mul_full";"u256_sub";"u256_to_be_min";"u256_to_digits";"udiv";"udivmod";"validate_header"].
Definition Ybqs p:=YeOA true p ||YeOA false p.
Definition YbZm(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>
if decide(f=strlit "digits_divmod")then negb(YaXF p)else
if decide(f=strlit "u256_to_digits")then negb(Ybqs p)else false
|_=>false end.
Example validation_digit_sites:
forallb(YaE YbZm Yfg7)(functions guestAst)=true /\
excludes_site YbZm Yfg7 Yxo=true /\
YeS Ybqs QG.entry_call=[Yaxb false;Yaxb true] /\
YeS YaXF QG.entry_call=[YaXG].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yj0t(p:prog 64):=match p with
|Seq(panLang.Store(Var Local k)(Op asm.And[RField 0(Var Local a);panLang.Const w]))_=>
bool_decide(k=strlit "p" /\a=strlit "a" /\w=n2w 4294967295)|_=>false end.
Definition YlR4(p:prog 64):=match p with
|Dec q One(Op asm.Add[Var Global g;panLang.Const w]) (Dec r One _(Dec v One _ _))=>
bool_decide(q=strlit "q" /\g=strlit "u256_ws" /\w=n2w 216 /\r=strlit "r" /\v=strlit "v")|_=>false end.
Definition Y3b(pack:bool):=strlit(if pack then "u256_to_digits" else "digits_divmod").
Definition Ybqu(pack:bool):=if pack then Yh guestFn_u256_to_digits else QAq.scan_body.
Definition YafI(pack:bool):=if pack then Yj0t else YlR4.
Example digits_body_origin pack:let mark:=YafI pack in mark(Ybqu pack)=true /\mark Yxo=false /\
forallb(YqF mark(fun f=>bool_decide(f=Y3b pack)))(functions guestAst)=true /\
forallb(YaE(YhI mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI mark(fun _=>false))(fun _=>true)Yxo=true.
Proof. destruct pack;vm_compute;repeat split;reflexivity. Qed.
Theorem Yhmv {F}pack(start en s:state 64 F):
code start=Yi ->reached QG.entry_call start Yxo en ->reached Yxo en(Ybqu pack)s ->
exists p u args ls rt,reached QG.entry_call start p u /\reached Yxo en p u /\
(if pack then p=Yaxb false \/p=Yaxb true else p=YaXG) /\
YJ p(Y3b pack)args /\QJ.entry_call u(Y3b pack)args(Ybqu pack)ls rt /\
s=set_locals ls(dec_clock u).
Proof.
intros C Root R;destruct(digits_body_origin pack)as(Mark & Off & Decls & Parents & No);pose proof(YN _ _ C _ _ Root)as Ce.
destruct(Ygb(YafI pack)(fun _=>false)(fun f=>bool_decide(f=Y3b pack))Decls Parents _ en s _ Ce No Off R Mark)
as(p & u & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
destruct validation_digit_sites as(Closed & Safe & Packs & Wrappers).
pose proof(YaT _ _ Closed Yxo en p u Ce Safe At)as Good.
exists p,u,args,ls,rt;split;[exact Full|split;[exact At|split;[|auto]]].
destruct pack.
- assert(Mp:Ybqs p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with YbZm ?site=false=>change(negb(Ybqs site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(Yc9 Ybqs _ _ _ _ C Full Mp)as In;rewrite Packs in In;destruct In as[<-|[<-|[]]];auto.
- assert(Mp:YaXF p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with YbZm ?site=false=>change(negb(YaXF site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(Yc9 YaXF _ _ _ _ C Full Mp)as In;rewrite Wrappers in In;destruct In as[<-|[]];reflexivity.
Qed.
End QHO.

Module QIb.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QaC.
Import Qaa QGc QAq QEG Qx7.
Import QFS QGd QGq.
Import QEL QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import Qab QbD QZ QcqG QcqH Qdq QIa QnH QaP.
Lemma Ygye {F}num(start call mid:state 64 F)ls rt ws addr ret:
mapped start ->reached QG.entry_call start(Yaxb num)call ->
QJ.entry_call call(strlit "u256_to_digits")[Var Local(YcOs num);Var Local(Ydr3 num)](Yh guestFn_u256_to_digits)ls rt ->
FLOOKUP(globals call)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
evaluate(Yh guestFn_u256_to_digits,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->
memory mid addr=memory call addr.
Proof.
intros M Site(vs & Args & L & _)W Fit Run;pose proof(YgL4 num start call ws(proj1 M)Site W)as Ptr.
cbn[OPT_MMAP eval]in Args;rewrite Ptr in Args;destruct(FLOOKUP(locals call)(Ydr3 num))as[v|]eqn:V;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
rewrite(YN _ _(proj1 M)_ _ Site)in L;destruct(Y8x _ _ _ _ Fn _ _ _ _ L)as(_ & ->).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(P:Ya entry(strlit "p")(ws+n2w(Ybqr num))%w)by reflexivity.
apply(Ycnd _ _ _ digit_offsets entry mid _ addr(Some(panSem.Return ret))P);[|exact Run].
intros off Member Eq;assert(S:off<=56)by(simpl in Member;intuition lia).
assert(O:Ybqr num<=560)by(destruct num;cbn[Ybqr];lia).
pose proof(w2n_lt addr)as Hi;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(rewrite ?Yq by lia;lia);lia.
Qed.
Lemma Ygyu {F}(start call mid:state 64 F)ls rt ws addr ret:
mapped start ->reached QG.entry_call start YaXG call ->
QJ.entry_call call(strlit "digits_divmod")[local_arg "u";panLang.Const(n2w 8);local_arg "b"]QAq.scan_body ls rt ->
FLOOKUP(globals call)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
evaluate(QAq.scan_body,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->
memory mid addr=memory call addr.
Proof.
intros M Site(vs & Args & Lookup & _)Ws Room Run;pose proof(path_mapped _ _ _ _ M Site)as Mc.
pose proof(YdO0 start call(proj1 M)Site)as(j & limb & J & Read & Nz).
cbn[OPT_MMAP local_arg eval]in Args;destruct(FLOOKUP(locals call)(strlit "u"))as[inp|]eqn:Inp;[|discriminate Args].
destruct(FLOOKUP(locals call)(strlit "b"))as[b|]eqn:B;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(QAq.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Fn in Lookup;destruct(_ && _)%bool eqn:Sh;[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Sh as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a x aa xx Shape Rest];subst.
destruct(Ye4 inp(eq_sym Shape))as[u ->].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(D:YNW en(strlit "d")).
{ exists j,limb;split;[exact J|split;[|exact Nz]];cbn[eval]in Read;rewrite B in Read.
unfold en;cbn[eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read. }
exact(Yiud en mid ws u(n2w 8)addr ret Mc Ws eq_refl eq_refl D(N.le_refl _)Room(Yjx8 en ws addr Mc Ws Room)Run).
Qed.
End QIb.

Module QbCo.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QaC.
Import Qaa QGc QAq QEG Qx7.
Import QFS QGd QGq.
Import QEL QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import Qab QbD QZ QcqG QcqH Qdq QIa QnH QaP.
Import QHO QIb Q9l Qg8 Qao.
Lemma YaSw {F}(start en:state 64 F)ws:
mapped start ->reached QG.entry_call start Yxo en ->FLOOKUP(globals en)Yg3=Some(ValWord ws) ->YbHP en ws.
Proof.
intros M Root Ws f vs pc ls sh Writer Lookup u v rv Reach Run a Above.
assert(Keep:forall p call,reached Yxo en p call ->FLOOKUP(globals call)Yg3=Some(ValWord ws)).
{ intros p call At;rewrite(proj2(Yam _ _ workspace_table_checked Yxo en p call(YN _ _(proj1 M)_ _ Root)eq_refl At));exact Ws. }
apply orb_true_iff in Writer as[W|W];apply bool_decide_spec in W;subst f.
- assert(Fn:FLOOKUP Yi(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc;destruct(Yhmv true start en u(proj1 M)Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
assert(S:exists num,p=Yaxb num)by(destruct Sites as[->| ->];[exists false|exists true];reflexivity).
destruct S as[num ->];destruct Here as[_ <-];exact(Ygye num start call v ps rt ws a rv M Full E(Keep _ _ At)Above Run).
- assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(QAq.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc.
destruct(Yhmv false start en u(proj1 M)Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
subst p;destruct Here as[_ <-];exact(Ygyu start call v ps rt ws a rv M Full E(Keep _ _ At)Above Run).
Qed.
End QbCo.

Module Qhf.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qdls QbCo.
Theorem Yjed input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists out hdr,reached QG.entry_call start Yo0 out /\reached Yo0 out(Yh guestFn_process_unchecked_system_transaction)sys /\
YaG(w2n hdr)(globals out) /\Ycw out hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(Yjcl input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & out & hdr & ws & Root & W & Visit & Next & Finish).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exists out,hdr;split;[exact Visit|split;[exact Next|exact(Finish(YaSw start en ws M Root W))]].
Qed.
End Qhf.

Module Qg9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import Qaw Qgz Qgq Qgs Qd5 Qbu Qci QeY QaKw QcL Qai Qw7 QjC QnT Qjm.
Theorem YbYw:YbRo Ya0T Yo0 Yzu.
Proof. unfold Ya0T;repeat first[apply Yfdb|apply Yfda;[reflexivity|vm_compute;reflexivity|]]. Qed.
Definition YiCD(p:prog 64):=match p with Seq panLang.Skip(Seq(panLang.Call(Some(Some(Global,k),None))f[panLang.Const w])_)=>bool_decide(k=strlit "be" /\f=strlit "alloc" /\w=n2w 120)|_=>false end.
Theorem YaG2 {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yo0 s ->lower<=clock s ->Y7 s.
Proof. intros M B Prior Saved At Cut;eapply(YkX YiCD start s Yo0 lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
End Qg9.

Module Qhh.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import QdK QmZ Qhp.
Theorem YjcU input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists t hdr,reached QG.entry_call start Yzu t /\reached Yzu t(Yh guestFn_process_unchecked_system_transaction)sys /\YaG(w2n hdr)(globals t) /\Ycw t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(Yjed input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & Site & Next & (floor & Ptr & Low & High) & Table).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaG2 start s lower M(Yad _ _ _ D)Prior Saved Site ltac:(pose proof(YaH _ _ _ _ Next);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(YbYw _ s sys(proj1 Ms)Next)as(t & Path & Rest).
pose proof(Yd3 _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Ch & _);destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last & Run & Mg).
exists t,hdr;split;[eapply Yn;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite <-(f_equal snd Mg:globals last=globals t);refine(Yp8 _(Ytr _)_(YaHI _) (before_mark(Ylj "execute_block")Yo0)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
apply(Yqm s t hdr hdr Table(N.le_refl _)).
- rewrite <-(f_equal snd Mg:globals last=globals t);exact(Yao _ _(proj1 QeY.block_pointer_after_init) (before_mark(Ylj "execute_block")Yo0,s)(proj1 Ms)eq_refl _ _ Run).
- rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms).
- intros a _ Bound;rewrite <-(f_equal fst Mg:memory last=memory t);apply(YaMq s last hp fp sp Ms P O Run);lia.
Qed.
End Qhh.

Module QagF.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import QaU0 Qc7 QboB Qfe.

Import Qfw Qat Qae QgV Qad QabU Qbd.
Import QacU QkH QaL Qao6 QcB7 QaS QdK QeS QmZ Qhp Qlm.
Inductive block_factory:=BlockAllocate|BlockList|BlockHashTable.
Definition YNN k:=strlit(match k with BlockAllocate=>"alloc"|BlockList=>"lst_new"|BlockHashTable=>"htab_new" end).
Definition Yedw:=Yp4 Ybz0(strlit "lst_new").
Lemma Yfvx {F} low:@YtB(YaG low)F Yedw.
Proof. exact(@YCI _(Ytr low)F Ybz0(strlit "lst_new") (Yd1o low)). Qed.
Lemma YaFL {F}k(s t:state 64 F)args pc ls sh ret low frame:
mapped s ->QJ.entry_call s(YNN k)args pc ls sh ->YaG low(globals s) ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YaG low(globals t) /\holds frame(memory t).
Proof.
intros M Call Floor Cells Held Run;pose proof Call as(vs & Args & L & Tick);rewrite(proj1 M)in L.
split.
- apply(Yfvx low(YNN k)ltac:(destruct k;vm_compute;reflexivity)vs pc ls sh L(dec_clock s)t ret M Floor Run).
- destruct Floor as(hp & Heap & Lo & Hi);assert(Below:owned_below frame hp)by(intros a A;specialize(Cells a A);lia).
destruct k.
+ rewrite(Ya16 _ _ _ _(dec_clock s)t ret L(proj1 M)Run);exact Held.
+ destruct(Yf1o ListHeader s args pc ls sh(proj1 M)Call)as(-> & cap & Cap).
exact(YiSg(set_locals ls(dec_clock s))t hp cap ret frame(proj1 M)Heap Hi Cap Run Below Held).
+ destruct(Yf1o HashTableHeader s args pc ls sh(proj1 M)Call)as(-> & key & cap & Key & Cap).
exact(YiSA(set_locals ls(dec_clock s))t hp key cap ret frame(proj1 M)Heap Hi Key Cap Run Below Held).
Qed.
End QagF.

Module Qf5.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 QcN QhJ QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import QaU0 Qc7 QboB Qfe.

Import Qfw Qat Qae QgV Qad QabU Qbd.
Import QagF QcF QaL QaS ProtectedGlobal Qa2.
Definition Yb66(low:N) (m:YxR):heap_assertion.
Proof. refine {|cells:=fun a=>w2n a+8<=low;holds:=fun h=>forall a,w2n a+8<=low ->h a=m a|}.
intros x y Same H a Low;rewrite Same by exact Low;apply H,Low. Defined.
Definition YL0 {F}(s:state 64 F)(hdr bo:word 64):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\YaG(w2n bo+88)(globals s) /\Ycw s hdr.
Lemma YcgA {F}k(s t:state 64 F)args pc ls sh ret:
code s=Yi ->QJ.entry_call s(YNN k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
forall key,key=strlit "bo" \/ key=strlit "bs" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C(vs & _ & L & _)Run key K;rewrite C in L.
refine(Ybw key 4(YNN k)_ vs pc ls sh L(set_locals ls(dec_clock s))t _ C Run).
destruct K as[->| ->];destruct k;vm_compute;reflexivity. Qed.
Lemma YfW2 {F} k(s t:state 64 F)args pc ls sh ret hdr bo:
mapped s ->YL0 s hdr bo ->QJ.entry_call s(YNN k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YL0 t hdr bo.
Proof.
intros M(Bo & Low & Floor & Tab)Call Run.
destruct(YaFL k s t args pc ls sh ret(w2n bo+88) (Yb66(w2n bo+88)(memory s))M Call Floor ltac:(auto)ltac:(intros a A;reflexivity)Run)as(Ft & Mem).
pose proof(YcgA k s t args pc ls sh ret(proj1 M)Call Run)as Globals.
split;[rewrite Globals by auto;exact Bo|split;[exact Low|split;[exact Ft|]]].
apply(Yqm s t hdr hdr Tab(N.le_refl _));[apply Globals;auto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Mem;lia].
Qed.
Lemma Ygw6 {F}(s t:state 64 F)hdr bo off value:
mapped s ->YL0 s hdr bo ->off<88 ->evaluate(Store(Yfl(strlit "bo")off)value,s)=(None,t) ->YL0 t hdr bo.
Proof.
intros M(Bo & Low & Floor & Tab)Off Run;destruct Floor as(hp & H & End & Cap).
pose proof(proj2(Ybi _ _ _ _ Run))as G.
split;[rewrite G;exact Bo|split;[exact Low|split;[unfold YaG;rewrite G;exists hp;exact(conj H(conj End Cap))|]]].
apply(Yqm s t hdr hdr Tab(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a _ Bound;apply(Ysh s t(Yfl(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(Ydy _ _ _ _ Bo));[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact Run|lia].
Qed.
End Qf5.

Module Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import QagF Qf5 QbR Qgz.
Definition Yw4:=YbD5 "bal_init" YrY.
Definition Ycuh(p:prog 64):=forall F(s sys:state 64 F)hdr bo,mapped s ->YL0 s hdr bo ->reached p s sysbody sys ->
exists t,reached p s Yw4 t /\reached Yw4 t sysbody sys /\YL0 t hdr bo.
Lemma YjYh:Ycuh Yw4.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|auto]. Qed.
Lemma YjYi off value q:off<88 ->Ycuh q ->Ycuh(Seq(Store(Yfl(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(YaT _ _(proj1 header_excludes_system) (Store(Yfl(strlit "bo")off)value)_ _ _(proj1 M)eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>destruct(Next F _ sys hdr bo(YP _ _ _ _ E M)(Ygw6 _ _ _ _ _ _ M Layout Small E)Tail)as(t & At & Rest)end.
exists t;split;[eapply Yn;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Lemma Ygw2 k key sh args q:YUQ(YNN k)=true ->Ycuh q ->
Ycuh(DecCall key sh(YNN k)args q).
Proof.
intros Allowed Next F s sys hdr bo M Layout R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)E Allowed)as No end.
pose proof(YaT _ _(proj1 header_excludes_system)_ _ _ _(Ye5 _ _ _ _(proj1 M)Edge)No Tail);discriminate.
- lazymatch goal with C:QJ.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(YfW2 k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(YP _ _ _ _ E M)as Map;lazymatch type of Tail with reached _ ?entry _ _=>destruct(Next F entry sys hdr bo Map Kept Tail)as(t & At & Rest)end end.
exists t;split;[eapply Yn;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Theorem YgwO:Ycuh YrY.
Proof. repeat first[apply YjYh|apply YjYi;[vm_compute;reflexivity|]|apply(Ygw2 BlockAllocate);[reflexivity|]|apply(Ygw2 BlockList);[reflexivity|]]. Qed.
End Qg3.

Module QbWG.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Theorem YdAG input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists en hdr,reached QG.entry_call start Yjd en /\reached Yjd en(Yh guestFn_process_unchecked_system_transaction)sys /\YaG(w2n hdr)(globals en) /\Ycw en hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(YjcU input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & Visit & Next & T).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YN _ _ Cs _ _ Visit)as C.
change(reached(Seq YoP YamO)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjd,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hdr;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|exact(conj Rest T)].
- pose proof(YaT _ _(proj1 header_excludes_system)YamO _ _ sys(Ye5 _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QbWG.

Module QbJb.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF.
Import QbR Qas7 QO4 Qcql Qaw QbY.
Theorem Ya5c {F}(s a t:state 64 F)hdr hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->w2n hdr<=w2n hp ->Ycw s hdr ->
evaluate(YtI,s)=(None,a) ->evaluate(YpV,a)=(None,t) ->
let next:=Yaa hp(n2w 88)in
FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\w2n hp+88<=w2n next /\YaL t next fp sp /\YbK next fp sp /\Ycw t hdr.
Proof.
intros M P O Low T Alloc Clear next;destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B & Pa & Oa & Room).
pose proof(YP _ _ _ _ Alloc M)as Ma.
destruct(Yr6 s a(strlit "bo")88 hp(proj1 M)(proj1 P)(proj1(proj2 O))ltac:(vm_compute;reflexivity)Alloc)as(_ & _ & _ & G).
pose proof(YdhR s a(strlit "bo")88(proj1 M)Alloc)as Mem.
destruct(YbI _ _ _ _ _ Clear Logic.I)as(vs & pc & ls & rt & rv & mid & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
destruct(Y2T a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma)L(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yaa hp(n2w 88)));lia)Body)as(Globals & Words).
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp));rewrite Globals;exact B|split;[exact Room|split]].
- unfold YaL;change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals;exact Pa.
- split;[exact Oa|];apply(Yqm s(set_locals(locals a)mid)hdr hdr T(N.le_refl _)).
+ change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity.
+ rewrite(proj2(YP _ _ _ _ Clear Ma));symmetry;exact(proj2 M).
+ intros addr _ Bound;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
End QbJb.
