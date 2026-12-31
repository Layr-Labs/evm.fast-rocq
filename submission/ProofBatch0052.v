From Candidate Require Import ProofBatch0004 ProofBatch0002 ProofBatch0000 ProofBatch0044 ProofBatch0051 ProofBatch0028 ProofBatch0003 ProofBatch0005 ProofBatch0011 ProofBatch0032 ProofBatch0001 ProofBatch0010 ProofBatch0045 ProofBatch0006 ProofBatch0027 ProofBatch0021 ProofBatch0039 ProofBatch0023 ProofBatch0007 ProofBatch0012 ProofBatch0049 ProofBatch0033 ProofBatch0009 ProofBatch0040 ProofBatch0046 ProofBatch0038 ProofBatch0042 ProofBatch0024 ProofBatch0020 ProofBatch0013 ProofBatch0035 ProofBatch0041 ProofBatch0036 ProofBatch0014 ProofBatch0043 ProofBatch0050 ProofBatch0034 ProofBatch0017 ProofBatch0025 ProofBatch0026 ProofBatch0022 ProofBatch0029 ProofBatch0037 ProofBatch0018 ProofBatch0047 ProofBatch0008 ProofBatch0030 ProofBatch0031.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
Module QaWk.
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
Import Qa10 QU QaH QaM QT QyZ Qp9 QaWj QaP QaWV.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition Ycmz(k:mlstring):exp 64:=Cmp NotEqual(Const(n2w 0))(Cmp NotEqual(Var Local k)(Const(n2w 0))).
Local Lemma Ycn0:YaFs=If(Op And[Ycmz(strlit "hash");Ycmz(strlit "result")]) (Store(increment(strlit "result")(n2w 24))(Var Local(strlit "hash")))Skip.
Proof. reflexivity. Qed.
Theorem Ycn1 {F}(s t:state 64 F)result:Ya s(strlit "result")result ->evaluate(YaFs,s)=(None,t) ->globals t=globals s/\locals t=locals s/\ ((result<>n2w 0/\forall a,a<>(result+n2w 24)%w ->memory t a=memory s a) \/memory t=memory s).
Proof.
intros R Run;rewrite Ycn0,evaluate_eqn in Run.
cbn[evaluate_body Ycmz eval extra.OPT_MMAP]in Run;rewrite R in Run.
destruct(FLOOKUP(locals s)(strlit "hash"))as[[[hash]| | ]|]eqn:H;try discriminate Run.
cbn[ValWord option.OPTION_BIND word_cmp]in Run.
destruct(bool_decide(hash=n2w 0))eqn:HashZero;destruct(bool_decide(result=n2w 0))eqn:ResultZero;cbn[negb]in Run.
all:assert(A:bool_decide((n2w 0:word 64)=n2w 0)=true)by reflexivity.
all:assert(B:bool_decide((n2w 0:word 64)=n2w 1)=false)by reflexivity.
all:rewrite ?A,?B in Run.
all:cbn[negb andb list.EVERY List.map option_map ValWord wordLang.word_op]in Run.
all:lazymatch type of Run with context[list.FOLDR word_and ?seed ?values] =>let result:=eval vm_compute in(w2n(list.FOLDR word_and seed values))in replace(list.FOLDR word_and seed values)with(n2w result:word 64)in Run by(apply(proj1(w2n_11 _ _));vm_compute;reflexivity)end.
all:cbn[andb ValWord]in Run.
all:assert(C:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
all:rewrite ?A,?C in Run;cbn[negb]in Run.
- rewrite(evaluate_eqn Skip)in Run;injection Run as<-;auto.
- rewrite(evaluate_eqn Skip)in Run;injection Run as<-;auto.
- rewrite(evaluate_eqn Skip)in Run;injection Run as<-;auto.
- assert(Ne:result<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(YbS s t(increment(strlit "result")(n2w 24)) (Var Local(strlit "hash"))_ hash(Ybh s _ _(n2w 24)R)H Run)as(_&_&Other).
destruct(Ybl _ _ _ _ Run)as(L&G).
exact(conj G(conj L(or_introl(conj Ne Other)))).
Qed.
Theorem Ycn2 {F}(s t:state 64 F) (hp result:word 64)lo hi kinds live:Yj0 s hp lo hi kinds live ->YfG live result ->Ya s(strlit "result")result ->evaluate(YaFs,s)=(None,t) ->Yj0 t hp lo hi kinds live/\ globals t=globals s/\locals t=locals s/\ (forall a,memory t a<>memory s a ->exists node,live node/\a=(node+n2w 24)%w).
Proof.
intros(Layout&Graph&Values)Child R Run.
destruct(Ycn1 s t result R Run)as(G&L&Writes).
destruct Writes as[(Nonzero&Keep)|Mem].
- assert(Live:live result)by(destruct Child as[Z|In];[contradiction|exact In]).
assert(Room:24+8<=YcX(kinds result))by(destruct(kinds result);cbn[YcX];lia).
split.
+split;[exact Layout|].
exact(Ycmx(memory s)(memory t)(w2n hp)kinds live result 24 lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live Room(or_intror(or_intror eq_refl))Graph Values Keep).
+split;[exact G|split;[exact L|]].
intros a Change;exists result;split;[exact Live|].
destruct(decide(a=(result+n2w 24)%w))as[Eq|Other];[exact Eq|].
exfalso;exact(Change(Keep a Other)).
- split;[unfold Yj0;rewrite Mem;exact(conj Layout(conj Graph Values))|].
split;[exact G|split;[exact L|intros a Change;rewrite Mem in Change;contradiction]].
Qed.
End QaWk.
Module QaWl.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaWU QaWT QxW Qaa Q8U QyZ Qp9 Qa19 QaP.
Open Scope N_scope.
Definition Ycn3 kinds live(addr:word 64):Prop:=exists node off,live node/\off+8<=YcX(kinds node) /\addr=(node+n2w off)%w.
Theorem Ycn4 {F}(s t:state 64 F)arr count(hp:word 64)lo hi kinds live:Ysv s arr count lo hi ->w2n arr+16*count<=w2n hp ->Yjl(w2n hp)live kinds ->YDE(w2n arr)(w2n arr+16*count)kinds live -> (forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->Ycn3 kinds live a) ->Ysv t arr count lo hi.
Proof.
intros Rows Extent Layout Disjoint Writes.
assert(Keep:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*count ->memory t a=memory s a).
{ intros a Low High;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node&off&In&Room&Eq).
exact(False_rect _(Ycm9 _ _ _ _ _ node a off Layout ltac:(pose proof(w2n_lt hp);lia)In Room Disjoint Low High Eq)). }
intros i I;destruct(Rows i I)as(ptr&len&Data&Span);exists ptr,len;split;[|exact Span].
assert(Start:w2n(Yn3 arr(n2w i))=w2n arr+16*i).
{ rewrite(proj1(YAB arr i 8)),Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Length:w2n(Yn3 arr(n2w i)+n2w 8)%w=w2n arr+16*i+8).
{ rewrite(proj2(YAB arr i 8)),Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct Data as(P&L);unfold descriptor;split.
- rewrite Keep;[exact P|rewrite Start;lia|rewrite Start;lia].
- rewrite Keep;[exact L|rewrite Length;lia|rewrite Length;lia].
Qed.
Theorem Ycn5 {F}(s t:state 64 F)hp lo hi kinds live top frames:active_witness_records s hp lo hi kinds live top frames ->separated_record_arrays(memory s)top frames kinds live ->Yjl(w2n hp)live kinds -> (forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->Ycn3 kinds live a) -> (forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->active_witness_records t hp lo hi kinds live top frames/\ separated_record_arrays(memory t)top frames kinds live.
Proof.
revert top;induction frames as[|frame rest IH];intros top Active SeparatedRanges Layout Writes Keep; [exact(conj Logic.I Logic.I)|].
destruct Active as(arr&prev&Extent& (Pointer&Rows) &Branch&Link&Tail).
destruct SeparatedRanges as(other&earlier&Ptr&L&Range&Ranges).
rewrite Pointer in Ptr;injection Ptr as Eq;subst other.
rewrite Link in L;injection L as Eq;subst earlier.
destruct(IH prev Tail Ranges Layout Writes)as(Remaining&RemainingRanges).
{ intros a Cell;apply Keep;right;right;right;exists prev;exact(conj Link Cell). }
assert(Arr:memory t(top+n2w 24)%w=panSem.Word arr).
{ rewrite Keep;[exact Pointer|right;right;left;reflexivity]. }
assert(Older:memory t top=panSem.Word prev).
{ rewrite Keep;[exact Link|now left]. }
split.
- exists arr,prev;split;[exact Extent|split].
+split;[exact Arr|].
exact(Ycn4 s t arr(YXA frame)hp lo hi kinds live Rows Extent Layout Range Writes).
+split;[|exact(conj Older Remaining)].
destruct frame;[exact Logic.I|].
destruct Branch as(node&In&Kind&Field).
exists node;split;[exact In|split;[exact Kind|]].
rewrite Keep;[exact Field|right;left;reflexivity].
- exists arr,prev;exact(conj Arr(conj Older(conj Range RemainingRanges))).
Qed.
Theorem Ycn6 {F}(s:state 64 F)hp lo hi kinds live top frames:active_witness_records s hp lo hi kinds live top frames ->Yjl(w2n hp)live kinds ->branch_owners(memory s)top frames(w2n hp).
Proof.
revert top;induction frames as[|frame rest IH];intros top Active Layout;[exact Logic.I|].
destruct Active as(arr&prev&_&_&Branch&Link&Tail).
split.
- destruct frame;[exact Logic.I|].
destruct Branch as(node&In&Kind&Field).
exists node;split;[exact Field|].
pose proof(proj1 Layout node In)as Bound;rewrite Kind in Bound;exact Bound.
- exists prev;exact(conj Link(IH prev Tail Layout)).
Qed.
Lemma Ycn7 kinds live(hp child:word 64):32<=w2n hp ->Yjl(w2n hp)live kinds ->YfG live child ->w2n child+32<=w2n hp.
Proof.
intros Min(Fit&_) [->|In];[exact Min|].
specialize(Fit child In);destruct(kinds child);cbn[YcX]in Fit;lia.
Qed.
End QaWl.
Module QaWm.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import QaVk QaVT QaVl QaWU Qae QaS QyZ QaVi QaVj.
Open Scope N_scope.
Definition YBD {F}(s:state 64 F)tab arr n lo hi(end_db:word 64):Prop:=exists keys nodes order cap,Ycjx s tab keys nodes order cap n(Yck4 arr n) /\ 2*n<=cap/\w2n order+(cap+1)*8<=w2n end_db/\ w2n arr+16*n<=w2n end_db/\YGk s arr n lo hi.
Theorem Ycn8 {F}(s:state 64 F)tab arr n lo hi end_db:Yqw s tab arr n lo hi ->Yn s end_db ->w2n arr+16*n<=w2n end_db ->YBD s tab arr n lo hi end_db.
Proof.
intros(keys&nodes&order&cap&Index&Count& (hp&Ptr&Fit) &Rows)End Room.
unfold Yn in End;rewrite End in Ptr;injection Ptr as Same;subst hp.
exists keys,nodes,order,cap;exact(conj Index(conj Count(conj(proj1 Fit)(conj Room Rows)))).
Qed.
Theorem Ycn9 {F}(s:state 64 F)tab arr n lo hi end_db:YBD s tab arr n lo hi end_db ->YaK(w2n end_db)(globals s) ->Yqw s tab arr n lo hi.
Proof.
intros(keys&nodes&order&cap&Index&Count&Fit&_&Rows)(hp&Ptr&Span).
exists keys,nodes,order,cap;split;[exact Index|split;[exact Count|split;[|exact Rows]]].
exists hp;split;[exact Ptr|lia].
Qed.
Theorem YcnA {F}(s t:state 64 F)tab arr n lo hi end_db:YBD s tab arr n lo hi end_db ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n end_db ->memory t a=memory s a) ->YBD t tab arr n lo hi end_db.
Proof.
intros(keys&nodes&order&cap&Index&Count&Extent&Size&Rows)Dom Endian Keep.
exists keys,nodes,order,cap;split.
- exact(Yck8 s t tab keys nodes order cap n _ end_db Index Extent Count Dom Endian(fun a _ Fit=>Keep a Fit)).
- split;[exact Count|split;[exact Extent|split;[exact Size|]]].
exact(YckA s t arr end_db n lo hi Size Rows(fun a _ Fit=>Keep a Fit)).
Qed.
Theorem YcnB {F}(s t:state 64 F)tab arr n lo hi end_db limit kinds live:YBD s tab arr n lo hi end_db ->Yjl limit live kinds ->limit<=dimword 64 ->YDE 0(w2n end_db)kinds live ->memaddrs t=memaddrs s ->be t=be s -> (forall a,memory t a<>memory s a ->exists node off,live node/\off+8<=YcX(kinds node) /\a=(node+n2w off)%w) ->YBD t tab arr n lo hi end_db.
Proof.
intros Db Layout Limit Sep Dom Endian Writes.
apply(YcnA s t tab arr n lo hi end_db Db Dom Endian).
intros a Fits;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a Changed)as(node&off&Live&Room&Eq).
exact(False_rect _(Ycm9 0(w2n end_db)limit kinds live node a off Layout Limit Live Room Sep ltac:(lia)Fits Eq)).
Qed.
End QaWm.
Module QaWn.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qa10 Q8t QkS QaWk QaWl QaWm QaWU QaWT Q8U Qa0X Qgn Qas QaWV QyZ Qp9 QaB Qbc QaZ QU QQ.
Open Scope N_scope.
Local Opaque evaluate.
Definition YcnC frame:prog 64:=match frame with ExtensionFrame=>YaG1|BranchFrame _=>YaFR end.
Local Definition resume_dispatch:prog 64:=match YaFr with Dec _ _ _(Seq _ p)=>p|_=>Skip end.
Local Lemma resume_dispatch_shape:resume_dispatch=If(Cmp asm.Equal(panLang.Load One(increment Ybv(n2w 8))) (Const(n2w 1)))YaG1 YaFR.
Proof. reflexivity. Qed.
Theorem YcnD {F}(s t:state 64 F) (hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv top ->Ya s YeK(n2w 0) ->Ya s(strlit "result")child ->YfG live child ->witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->Yj0 s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(frame::rest) ->separated_record_arrays(memory s)top(frame::rest)kinds live ->YBD s db arr n lo hi end_db ->YDE 0(w2n end_db)kinds live ->evaluate(snd Yis,s)=(None,t) ->exists entry last,evaluate(YcnC frame,entry)=(None,last) /\t=YcU s last(strlit "hash") /\ mapped entry/\YaH entry hp fp sp/\ witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest) /\ Yj0 entry hp lo hi kinds live/\ active_witness_records entry hp lo hi kinds live top(frame::rest) /\ separated_record_arrays(memory entry)top(frame::rest)kinds live/\ YBD entry db arr n lo hi end_db/\ (forall key w,key<>strlit "hash" ->Ya s key w ->Ya entry key w).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Records Separated Db Disjoint Run.
rewrite(YaFt s top Mode Top(proj1 Chain))in Run.
destruct(YdV _ _ _ _ _ _ Run)as(hash&last&_&Body& ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya1 _ _ _ _ Body)as(entry&Store&Dispatch).
assert(S:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w Ne W;unfold start;apply Yat;[congruence|exact W]. }
destruct(Ycn2 start entry hp child lo hi kinds live Forest Live(S(strlit "result")child ltac:(discriminate)Child)Store)as(New&G&L&Writes).
assert(HeadBound:w2n child+32<=w2n sp).
{ destruct Order as(Base&Heap&Fp&Sp&_).
change(2701131776<=w2n hp)in Base.
pose proof(Ycn7 kinds live hp child ltac:(lia)(proj1 Forest)Live);lia. }
destruct(YaFu start entry child sp(S(strlit "result")child ltac:(discriminate)Child)HeadBound Store)as(_&_&Above).
assert(Locs:forall key w,key<>strlit "hash" ->Ya s key w ->Ya entry key w).
{ intros key w Ne W;unfold Ya;rewrite L;exact(S key w Ne W). }
assert(T:Ya entry Ybv top)by exact(Locs Ybv top ltac:(discriminate)Top).
assert(Limit:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Ch:witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest)).
{ apply(YFL _(memory s)_(w2n sp));try assumption;try lia.
intros a(Low&_);apply Above,Low. }
assert(NewWrites:forall a,memory entry a<>memory s a ->Ycn3 kinds live a).
{ intros a Changed;destruct(Writes a Changed)as(node&In&At).
exists node,24;split;[exact In|split;[|exact At]].
destruct(kinds node);cbn[YcX];lia. }
destruct(Ycn5 s entry hp lo hi kinds live top(frame::rest)Records Separated(proj1 Forest)(fun a _=>NewWrites a))as(NewRecords&NewSeparated).
{ intros a A;apply Above.
pose proof(Ycm5 top(frame::rest)(memory s)(w2n sp)scratchEnd a Chain Limit A);lia. }
assert(FinalDb:YBD entry db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dom&_&Endian&_).
exact(YcnB s entry db arr n lo hi end_db(w2n hp)kinds live Db(proj1 Forest)ltac:(pose proof(w2n_lt hp);lia)Disjoint Dom Endian NewWrites). }
assert(Arm:evaluate(YcnC frame,entry)=(None,last)).
{ change(evaluate(resume_dispatch,entry)=(None,last))in Dispatch.
rewrite resume_dispatch_shape in Dispatch.
destruct Ch as(_&_&_&Fields&_).
destruct frame;[eapply YaG3|eapply YaFv]; [exact T|exact Fields|exact Dispatch|exact T|exact(proj1(proj2 Fields))|exact Dispatch]. }
exists entry,last;split;[exact Arm|split;[reflexivity|]].
split;[exact(YI _ _ _ _ Store M)|split;[unfold YaH;rewrite G;exact Arena|]].
exact(conj Ch(conj New(conj NewRecords(conj NewSeparated(conj FinalDb Locs))))).
Qed.
End QaWn.
Module QaWo.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panSem.
Import Qa0w QaWj Qa0v Qa0G Qgn QaWV QbB QyZ QaP QU QaZ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YcnE {F}(s t:state 64 F)key(hp node top:word 64)lo hi kinds live:Ya s key node ->Ya s Ybv top ->live node ->Yj0 s hp lo hi kinds live ->evaluate(YaFJ key,s)=(None,t) ->Yj0 t hp lo hi kinds live/\globals t=globals s/\ (forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w ->memory t a=memory s a).
Proof.
intros Node Top Live(Layout&Graph&Values)Run.
unfold YaFJ in Run.
destruct(Ya1 _ _ _ _ Run)as(u&PutPtr&Rest).
destruct(Ya1 _ _ _ _ Rest)as(v&PutLen&Tail).
destruct(YaFK key 8 48 s u node top Node Top PutPtr)as(Lu&Gu&_&KeepU).
assert(Nu:Ya u key node)by(unfold Ya;rewrite Lu;exact Node).
assert(Tu:Ya u Ybv top)by(unfold Ya;rewrite Lu;exact Top).
destruct(YaFK key 16 56 u v node top Nu Tu PutLen)as(_&Gv&_&KeepV).
assert(Fit:forall off,off<=24 ->off+8<=YcX(kinds node)).
{ intros off H;destruct(kinds node);cbn[YcX];lia. }
destruct(Ycmx(memory s)(memory u)(w2n hp)kinds live node 8 lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live(Fit 8 ltac:(lia)) (or_introl eq_refl)Graph Values KeepU)as(GraphU&ValuesU).
destruct(Ycmx(memory u)(memory v)(w2n hp)kinds live node 16 lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live(Fit 16 ltac:(lia)) (or_intror(or_introl eq_refl))GraphU ValuesU KeepV)as(GraphV&ValuesV).
unfold YaFG,Ya76 in Tail.
destruct(Ya1 _ _ _ _ Tail)as(last&SetTop&SetResult).
destruct(YcZ _ _ _ _ SetTop)as(next&_& ->).
destruct(YcZ _ _ _ _ SetResult)as(result&_& ->).
split;[exact(conj Layout(conj GraphV ValuesV))|].
split;[change(globals v=globals s);congruence|].
intros a Ptr Len;change(memory v a=memory s a).
rewrite KeepV,KeepU;[reflexivity|exact Ptr|exact Len].
Qed.
End QaWo.
Module QaWp.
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
Import Q8t Q8U Qgn Qas Qad QaWV QaWo Q0y Qax Qaa Q3e QT QU QQ QyZ Qp9 QaP QaZ QaB Qbc Qa73 QN Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YcnF {F}(s t:state 64 F)hp fp sp nib len child ret lo hi kinds live:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->YfG live child ->Yj0 s hp lo hi kinds live ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->let ks:=Yf4 kinds hp extension_block in let more:=fun n=>live n \/n=hp in Y3l s t hp 56 ret/\Yj0 t(Yac hp(n2w 56))lo hi ks more.
Proof.
intros M Arena Order Nib Len Child Valid(Blocks&Graph&Values)Run ks more.
assert(Args:Yzs(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAR s t hp ret(proj1 M)(proj1 Arena)(proj1(proj2 Order))Args Run)as Fresh.
destruct(YcHz s t hp nib len child ret(proj1 M)(proj1 Arena)Nib Len Child Run)as(Tag&Link).
split;[exact Fresh|].
destruct Fresh as(_&Extent&_&_&Outside).
assert(Edge:YDD more extension_block(memory t)hp).
{ cbn[YDD];rewrite Link;destruct Valid as[->|In];[left;reflexivity|right;left;exact In]. }
assert(Old:YNy s t hp).
{ intros a Fit;apply Outside;left;lia. }
exact(YcmB(memory s)(memory t)hp(w2n(Yac hp(n2w 56)))lo hi kinds live extension_block Blocks Extent Graph Values Old Tag Edge(fun off H=>False_rect _ ltac:(discriminate H))).
Qed.
Theorem YcnG {F}(s t:state 64 F)hp fp sp top child lo hi kinds live:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv top ->Ya s(strlit "result")child ->YfG live child ->Yj0 s hp lo hi kinds live ->evaluate(YaG1,s)=(None,t) ->let ks:=Yf4 kinds hp extension_block in let more:=fun n=>live n \/n=hp in Yj0 t(Yac hp(n2w 56))lo hi ks more/\ YNy s t hp.
Proof.
intros M Arena Order Top Child Live Forest Run ks more.
destruct(Ya1 _ _ _ _ Run)as(u&Guard&Rest).
pose proof(YIu _ _ s u(proj1 M)Guard)as ->.
destruct(YdV _ _ _ _ _ _ Rest)as(ck&z&_&Tail& ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(Ya1 _ _ _ _ Tail)as(v&Check&Build).
pose proof(YIu _ _ start v(proj1 M)Check)as ->.
destruct(Yhl _ _ _ _ _ _ _ Build)as(args&pc&ls&rt&value&alloc&y&A&L&Call&Finish& ->).
assert(R:Ya start(strlit "result")child).
{ unfold start;exact(Yat s(strlit "ck")ck(strlit "result")child ltac:(discriminate)Child). }
change(extra.OPT_MMAP(eval start) [panLang.Load One(increment Ybv(n2w 64));panLang.Load One(increment Ybv(n2w 72));Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment Ybv(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment Ybv(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(Yhi _ _ _ P)as(nib& ->).
destruct(Yhi _ _ _ Q)as(len& ->).
cbn[eval option.OPTION_BIND]in A;rewrite R in A;injection A as<-.
change(lookup_code(code s) (strlit "node_new_ext")[ValWord nib;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 M),YaFy in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(callee:=set_locals _(dec_clock start))in Call.
assert(Nib:Ya callee(strlit "nib")nib).
{ change(FLOOKUP(FEMPTY|+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len) |+ (strlit "child",ValWord child))(strlit "nib")=Some(ValWord nib)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:Ya callee(strlit "nlen")len).
{ change(FLOOKUP(FEMPTY|+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len) |+ (strlit "child",ValWord child))(strlit "nlen")=Some(ValWord len)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Ch:Ya callee(strlit "child")child).
{ change(FLOOKUP(FEMPTY|+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len) |+ (strlit "child",ValWord child))(strlit "child")=Some(ValWord child)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YcnF callee alloc hp fp sp nib len child value lo hi kinds live M Arena Order Nib Len Ch Live Forest Call)as((-> &Room&_&_&Keep) &Allocated).
set(entry:=set_var(strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:Ya entry(strlit "ex")hp)by apply YaT.
assert(T:Ya entry Ybv top).
{ unfold entry,start,Ya,Ybv;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(YcnE entry y(strlit "ex") (Yac hp(n2w 56))hp top lo hi ks more Ex T(or_intror eq_refl)Allocated Finish)as(End&_&Bound).
split;[exact End|].
intros a Older;change(memory y a=memory s a).
assert(Away:forall i,0<i<=16 ->a<>(hp+n2w i)%w).
{ intros i Pos Eq;subst a;rewrite Yo in Older by(pose proof(w2n_lt(Yac hp(n2w 56)));lia);lia. }
assert(OldAddr:w2n a<w2n hp)by lia.
rewrite Bound by(apply Away;lia);exact(Keep a(or_introl OldAddr)).
Qed.
End QaWp.
Module QaWq.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaWp Q8t Qa1E QaWU QaWm QaWT Q8U Qgn Qas Qad QaWV QyZ Qp9 QQ QU.
Open Scope N_scope.
Theorem YcnH {F}(s t:state 64 F) (hp fp sp top child db arr end_db:word 64)n lo hi rest kinds live:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv top ->Ya s YeK(n2w 0) ->Ya s(strlit "result")child ->YfG live child ->witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->Yj0 s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(ExtensionFrame::rest) ->separated_record_arrays(memory s)top(ExtensionFrame::rest)kinds live ->YBD s db arr n lo hi end_db ->YDE 0(w2n end_db)kinds live ->w2n end_db<=w2n hp ->evaluate(YaG1,s)=(None,t) ->let next:=Yac hp(n2w 56)in let ks:=Yf4 kinds hp extension_block in let more:=fun node=>live node \/node=hp in exists parent,w2n hp<=w2n next/\YaH t next fp sp/\YbA next fp sp/\ Ya t Ybv parent/\Ya t YeK(n2w 0) /\ Ya t(strlit "result")hp/\ witness_chain(memory t)(w2n sp)scratchEnd parent rest/\ Yj0 t next lo hi ks more/\ active_witness_records t next lo hi ks more parent rest/\ separated_record_arrays(memory t)parent rest ks more/\ YBD t db arr n lo hi end_db/\ YDE 0(w2n end_db)ks more.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix DbEnd Run next ks more.
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YcnG s t hp fp sp top child lo hi kinds live M Arena Order Top Child Live Forest Run)as(New&Kept).
destruct(YaG2 s t hp fp sp top scratchEnd rest 0 M Arena Order Top Mode Ceiling Chain Run)as(parent&P&Result&Md&Ptr&Ord&Grow&Ch&_).
destruct Chain as(_&Low&High&_&saved&Link&Tail).
destruct(YaHj s t hp fp sp top saved M Arena Order Top Link Low Run)as(Saved&Above).
assert(Same:parent=saved).
{ unfold Ya in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
subst saved.
destruct Record as(d&prev&_&_&_&Link' &Older).
rewrite Link in Link';injection Link' as Eq;subst prev.
destruct Sep as(_&prev&_&Link' &_&Ranges).
rewrite Link in Link';injection Link' as Eq;subst prev.
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,Yf4;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[YcX]in Fit;lia. }
assert(NewNodes:Ycm7(w2n hp)live more).
{ intros node[In| ->];[now left|right;lia]. }
assert(Scratch:forall a,active_witness_record_cell(memory s)parent rest a ->memory t a=memory s a).
{ intros a A;apply Above.
pose proof(Ycm5 parent rest(memory s)(w2n top+88)scratchEnd a Tail Ceiling A);lia. }
assert(Database:YBD t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(YcnA s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;apply Kept;lia. }
assert(Rise:w2n hp<=w2n next)by(unfold next;lia).
exists parent;split;[exact Rise|split;[exact Ptr|split;[exact Ord|]]].
split;[exact P|split;[exact Md|split;[exact Result|split;[exact Ch|split;[exact New|]]]]].
split.
- apply(Ycm3 s t hp next lo hi kinds live ks more parent rest Older); [exact Rise|intros node In;exact(conj(or_introl In)(OldKinds node In))|exact Kept|exact Scratch].
- split.
+exact(YcmA s t hp lo hi kinds live ks more parent rest Older Ranges NewNodes OldKinds Scratch).
+split;[exact Database|].
exact(Ycm8 0(w2n end_db)(w2n hp)kinds live ks more Prefix DbEnd NewNodes OldKinds).
Qed.
End QaWq.
Module QaWr.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Q0y QaVR QaH QaM QU Qaj QT QN QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcnI off field:prog 64:=Store(increment Yyq(n2w off))(RField field(Var Local YaFT)).
Definition YcnJ:prog 64:=match YaFa with If _(Seq _(Seq _ p))_=>p|_=>Skip end.
Local Example branch_payload_program:YaFa=If(Cmp Equal(RField 0(Var Local YaFT))(Const(n2w 0))) (Seq(YcnI 160 1)(Seq(YcnI 168 2)YcnJ))Skip.
Proof. reflexivity. Qed.
Local Example branch_occupancy_read_only:Ymo(fun _=>false)YcnJ=true.
Proof. reflexivity. Qed.
Theorem YcnK {F}(s t:state 64 F)br tag ptr len total:code s=Yi ->YaFY s br ptr len(ValWord tag)(ValWord total) ->evaluate(YaFa,s)=(None,t) -> (forall a,a<>(br+n2w 160)%w ->a<>(br+n2w 168)%w ->memory t a=memory s a) /\ ((tag=n2w 0/\memory t(br+n2w 160)%w=panSem.Word ptr/\ memory t(br+n2w 168)%w=panSem.Word len) \/ (tag<>n2w 0/\memory t=memory s)).
Proof.
intros C(Node&Fields)Run.
assert(G:eval s(Cmp Equal(RField 0(Var Local YaFT))(Const(n2w 0)))=Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Fields;reflexivity. }
rewrite branch_payload_program,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
destruct(bool_decide(tag=n2w 0))eqn:Kind;cbn[ValWord]in Run.
- apply bool_decide_spec in Kind.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in Run;cbn[negb]in Run.
destruct(Ya1 _ _ _ _ Run)as(u&WritePtr&Rest).
destruct(Ya1 _ _ _ _ Rest)as(v&WriteLen&Finish).
assert(Ptr:eval s(RField 1(Var Local YaFT))=Some(ValWord ptr))by(cbn[eval];now rewrite Fields).
destruct(YbS s u _ _ _ _(Ybh s _ _(n2w 160)Node)Ptr WritePtr)as(_&Cell&KeepPtr).
destruct(Ybl _ _ _ _ WritePtr)as(L&_).
assert(N:Ya u Yyq br)by(unfold Ya;now rewrite L).
assert(Sz:eval u(RField 2(Var Local YaFT))=Some(ValWord len))by(cbn[eval];now rewrite L,Fields).
destruct(YbS u v _ _ _ _(Ybh u _ _(n2w 168)N)Sz WriteLen)as(_&Size&Other).
assert(Cv:code v=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ WriteLen) (eq_trans(evaluate_code_invariant _ _ _ _ WritePtr)C)). }
pose proof(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad)YcnJ branch_occupancy_read_only v t None Cv Finish)as Frame.
pose proof(f_equal fst Frame:memory t=memory v)as Mem.
split.
+intros a P L';rewrite Mem,Other,KeepPtr;assumption||reflexivity.
+left;split;[exact Kind|split;[rewrite Mem,Other;[exact Cell|]|now rewrite Mem]].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- rewrite(proj2(bool_decide_spec _)eq_refl)in Run;cbn[negb]in Run.
rewrite evaluate_eqn in Run;injection Run as<-.
split;[intros;reflexivity|].
right;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|reflexivity].
Qed.
Import extra.
Import Qa0o QaWL QxW QtE Qas QaB QQ Qaa.
Definition YcnL:prog 64:=match YaCg with Seq _(If _ _(Dec _ _ _ p))=>p|_=>Skip end.
Definition YcnM:prog 64:=match YaFc with Dec _ _ _(Seq _ p)=>p|_=>Skip end.
Local Example branch_value_scope_shape:YcnL=DecCall YaFT(Comb[One;One;One;One])(strlit "rlp_item") (Yclg(strlit "arr2")16)YaFc.
Proof. reflexivity. Qed.
Local Example branch_value_tail_shape:YaFc=Dec YaFU One(panLang.Load One(increment(strlit "top")(n2w 40))) (Seq YaFa YcnM).
Proof. reflexivity. Qed.
Theorem YcnN {F}(s t:state 64 F)hp fp sp arr br lo hi:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr2")arr ->Ysv s arr 17 lo hi ->hi<dimword 64 ->Ya s Yyq br ->w2n br+176<=w2n fp ->Ycij lo hi 160(theWord(memory s(br+n2w 160)%w))(theWord(memory s(br+n2w 168)%w)) ->evaluate(YcnL,s)=(None,t) ->exists(written last:state 64 F),Ycij lo hi 160(theWord(memory written(br+n2w 160)%w))(theWord(memory written(br+n2w 168)%w)) /\ Ya written Yyq br/\code written=Yi/\ evaluate(YcnM,written)=(None,last) /\memory t=memory last/\ (forall key word,key<>YaFT ->key<>YaFU ->Ya last key word ->Ya t key word) /\ (forall key word,key<>YaFT ->key<>YaFU ->Ya s key word ->Ya written key word) /\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->a<>(br+n2w 160)%w ->a<>(br+n2w 168)%w ->memory written a=memory s a).
Proof.
intros Map Arena Ord Arr Rows Limit Node Before InitialSpan Run.
rewrite branch_value_scope_shape in Run.
destruct(Yhl _ _ _ _ _ _ _ Run)as(args&body&ls&rt&val&parsed&end_&Args&Look&Parse&Tail& ->).
destruct(Ycli s parsed(strlit "arr2")arr 16 17 lo hi args body ls rt val Map Arr Rows ltac:(lia)Limit Args Look Parse)as(tag&ptr&len&total& -> &Lo&Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:QtE.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(YYk _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)as(Mapped&_&_& (_&_&Keep) &KeptAbove).
rewrite branch_value_tail_shape in Tail.
destruct(YdV _ _ _ _ _ _ Tail)as(occ&last&_&R& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(to_write:=st)in*end.
destruct(Ya1 _ _ _ _ R)as(written&Write&Finish).
assert(B:Ya to_write Yyq br)by(unfold to_write,Ya,Yyq,YaFT,YaFU;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Fields:YaFY to_write br ptr len(ValWord tag)(ValWord total)).
{ split;[exact B|unfold to_write,YaFT,YaFU;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]. }
assert(C:code to_write=Yi)by exact(proj1 Mapped).
pose proof(value_prefix_sound _ YaFb to_write written br ptr len(ValWord tag)(ValWord total)ltac:(pose proof(w2n_lt fp);lia)Fields Write)as Preserved.
pose proof(proj1(YaFZ _ _ _ _ _ _ _ Preserved Fields))as Ws.
assert(Cw:code written=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Write)C).
destruct(YcnK to_write written br tag ptr len total C Fields Write)as(Frame&Choice).
exists written,last;split.
- destruct Choice as[(_&P&N)|(_&Mem)];[rewrite P,N;right;exact(conj Lo Hi)|].
rewrite Mem;change(Ycij lo hi 160(theWord(memory parsed(br+n2w 160)%w))(theWord(memory parsed(br+n2w 168)%w))).
rewrite !Keep by(rewrite Yo by(pose proof(w2n_lt fp);lia);lia).
exact InitialSpan.
- split;[exact Ws|split;[exact Cw|split;[exact Finish|split;[reflexivity|]]]].
split.
+intros key w NotValue NotOcc W.
apply Ycw;[congruence|apply Ycw;[congruence|exact W]].
+split.
*intros key w NotValue NotOcc W;unfold Ya.
destruct Preserved as[L _ _];rewrite L by exact NotOcc.
unfold to_write;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[congruence|].
destruct(decide _)as[E|_];[congruence|exact W].
*intros a[Below|Above]P' N';rewrite Frame by assumption; [exact(Keep a Below)|exact(KeptAbove a Above)].
Qed.
Import Ast.
Import QJ.
End QaWr.
Module QaWs.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QaWr Q0y QaWo Qa0w QaWj QaWV Qaa QT Qa1E QU QaZ Qgn Qas Qad QQ QxW QyZ QaVR QaP.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma branch_fields_suffix:exists guard,YcnM=Seq(If guard(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w 9)])Skip) (YaFJ Yyq).
Proof. eexists;reflexivity. Qed.
Theorem YcnO {F}(s t:state 64 F)hp fp sp arr branch top lo hi kinds live:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr2")arr ->Ysv s arr 17 lo hi ->hi<dimword 64 ->Ya s Yyq branch ->Ya s Ybv top ->live branch ->kinds branch=branch_block ->Yj0 s hp lo hi kinds live ->evaluate(YcnL,s)=(None,t) ->Yj0 t hp lo hi kinds live/\ (forall prev,w2n sp<=w2n top ->memory s top=panSem.Word prev ->Ya t Ybv prev) /\ (forall a,w2n a<w2n hp \/w2n sp<=w2n a ->a<>(branch+n2w 8)%w ->a<>(branch+n2w 16)%w ->a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Arr Rows Hi Br Top Live Kind(Layout&Graph&Values)Run.
assert(Room:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Size;rewrite Kind in Size;exact Size. }
assert(Floor:w2n hp<=w2n fp).
{ destruct Order as(_&Low&High&_);change(w2n Yy)with scratchStart in Low;lia. }
assert(Span:Ycij lo hi 160(theWord(memory s(branch+n2w 160)%w))(theWord(memory s(branch+n2w 168)%w))).
{ exact(Values branch 160 Live ltac:(rewrite Kind;reflexivity)). }
destruct(YcnN s t hp fp sp arr branch lo hi M Arena Order Arr Rows Hi Br ltac:(lia)Span Run)as(written&last&Value&Node&Code&Finish&Mem&Leave&Locals&Keep).
assert(New:Yj0 written hp lo hi kinds live).
{ split;[exact Layout|].
refine(Ycmy(memory s)(memory written)(w2n hp)kinds live branch lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live Kind Graph Values Value _).
intros a Fit P L;apply Keep;[left;lia|exact P|exact L]. }
destruct branch_fields_suffix as(guard&Suffix);rewrite Suffix in Finish.
destruct(Ya1 _ _ _ _ Finish)as(u&Valid&End).
pose proof(YIu _ _ written u Code Valid)as ->.
assert(T:Ya written Ybv top)by exact(Locals Ybv top ltac:(discriminate)ltac:(discriminate)Top).
destruct(YcnE written last Yyq hp branch top lo hi kinds live Node T Live New End)as(Forest&_&Fields).
split;[unfold Yj0;rewrite Mem;exact Forest|].
split.
- intros prev Low Link.
assert(Space:w2n branch+176<=w2n sp).
{ destruct Order as(_&Heap&Fp&Sp&_);lia. }
assert(LinkW:memory written top=panSem.Word prev).
{ rewrite Keep;[exact Link|now right| |].
all:intro E;apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(w2n_lt sp);lia);lia. }
apply Leave;[discriminate|discriminate|].
exact(proj1(YaHi Yyq written last top branch prev(w2n sp)Node T LinkW ltac:(lia)Low End)).
- intros a Position P L V N;rewrite Mem,Fields by assumption.
apply Keep;[destruct Position;[left;lia|now right]|exact V|exact N].
Qed.
End QaWs.
Module QaWt.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaVR QaP Qf8 QyZ Qaa QwY Qqd QkS Qdc QaH QaZ Qp9 QU.
Open Scope N_scope.
Local Lemma YcnP(n:word 64)off kind limit:w2n n+YcX kind<=limit ->limit<=dimword 64 ->off+8<=YcX kind ->w2n(n+n2w off)%w=w2n n+off.
Proof. intros;apply Yo;lia. Qed.
Theorem YcnQ(before after:Yxe)limit kinds live(branch child:word 64)index lo hi:Yjl limit live kinds ->limit<=dimword 64 ->holds(Yk8 kinds live)before ->holds(YLf lo hi kinds live)before ->live branch ->kinds branch=branch_block ->index<16 ->YfG live child ->after(QwY.slot_address branch index)=panSem.Word child -> (forall a,a<>QwY.slot_address branch index ->after a=before a) ->holds(Yk8 kinds live)after/\holds(YLf lo hi kinds live)after.
Proof.
intros(Fit&SeparatedRanges)Limit Graph Values Live Kind Index Child Put Keep.
assert(Width:forall n,live n ->forall off,off+8<=YcX(kinds n) ->w2n(n+n2w off)%w=w2n n+off).
{ intros n In off H;exact(YcnP n off(kinds n)limit(Fit n In)Limit H). }
assert(At:w2n(QwY.slot_address branch index)=w2n branch+32+index*8).
{ unfold QwY.slot_address;rewrite Width;[lia|exact Live|rewrite Kind;cbn[YcX];lia]. }
assert(Different:forall n,live n ->n<>branch ->forall off,off+8<=YcX(kinds n) -> (n+n2w off)%w<>QwY.slot_address branch index).
{ intros n In Ne off H Eq;apply(f_equal w2n)in Eq;rewrite(Width n In off H),At in Eq.
destruct(SeparatedRanges n branch In Live Ne)as[Earlier|Later];[lia|rewrite Kind in Later;cbn[YcX]in Later;lia]. }
split.
- intros n In;destruct(Graph n In)as(Tag&Edges);split.
+rewrite Keep;[exact Tag|intro Eq;apply(f_equal w2n)in Eq;rewrite At in Eq].
destruct(decide(n=branch))as[->|Ne];[lia|].
destruct(SeparatedRanges n branch In Live Ne)as[E|E];[destruct(kinds n);cbn[YcX]in E;lia|].
rewrite Kind in E;cbn[YcX]in E;lia.
+destruct(kinds n)eqn:K;cbn[YDD]in*;try exact I.
*rewrite Keep;[exact Edges|].
apply Different;[exact In|congruence|rewrite K;reflexivity].
*intros j J;unfold YkV.
destruct(decide(QwY.slot_address n j=QwY.slot_address branch index))as[->|Ne].
-- rewrite Put;exact Child.
-- rewrite Keep;[exact(Edges j J)|exact Ne].
- apply(holds_local _ before after);[|exact Values].
intros a(n&off&In&Offset&Seat).
destruct(kinds n)eqn:K;cbn[YTk]in Offset;try discriminate Offset;injection Offset as<-.
all:destruct Seat as[->| ->];apply Keep.
all:try solve[apply Different;[exact In|congruence|rewrite K;cbn[YcX];lia]].
all:destruct(decide(n=branch))as[->|Ne].
all:try solve[apply Different;[exact In|exact Ne|rewrite K;cbn[YcX];lia]].
all:try solve[congruence].
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Width,At in Eq; [lia|exact Live|rewrite Kind;cbn[YcX];lia].
Qed.
Definition YcnR:prog 64:=Store child_address(loc "result").
Theorem YcnS {F}(s t:state 64 F)limit kinds live branch child index lo hi:Yjl limit live kinds ->limit<=dimword 64 ->holds(Yk8 kinds live)(memory s) ->holds(YLf lo hi kinds live)(memory s) ->live branch ->kinds branch=branch_block ->index<16 ->YfG live child ->Ya s(strlit "br")branch ->Ya s(strlit "i")(n2w index) ->Ya s(strlit "result")child ->evaluate(YcnR,s)=(None,t) ->holds(Yk8 kinds live)(memory t) /\ holds(YLf lo hi kinds live)(memory t).
Proof.
intros Layout Limit Graph Values Live Kind Index Child Br I R Put.
destruct(YbS s t child_address(loc "result")_ child(YaFN s branch index Br I)R Put)as(_&Cell&Frame).
exact(YcnQ(memory s)(memory t)limit kinds live branch child index lo hi Layout Limit Graph Values Live Kind Index Child Cell Frame).
Qed.
End QaWt.
Module QaWu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QaWs Qa0o QkS Qa0x Q0y Qgn Qas Q8U QaWt QaWV QaWK QaP QyZ Qp9 QQ QxW QaM QaH Qaa Qam QbB QaZ QU Qbc QaB QwY QeQ QaWU QaWS.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma advancing_branch_occupancy {F}(s t:state 64 F)top guard:Ya s Ybv top ->evaluate(If guard(Store(increment Ybv(n2w 40)) (Op Add[panLang.Load One(increment Ybv(n2w 40));Const(n2w 1)]))Skip,s)=(None,t) ->locals t=locals s/\globals t=globals s/\ (forall a,a<>(top+n2w 40)%w ->memory t a=memory s a).
Proof.
intros Top Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[test]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(Yug _ _ _ _ Run)as(value&Value).
destruct(YBi _ _ _ _ Value)as(x&y&_&_& ->).
destruct(YbS _ _ _ _ _ _(Ybh s _ _(n2w 40)Top)Value Run)as(_&_&Keep).
destruct(Ybl _ _ _ _ Run)as(L&G);exact(conj L(conj G Keep)).
- rewrite(evaluate_eqn Skip)in Run;injection Run as<-;auto.
Qed.
Definition YcnT off:Prop:=off=8 \/off=16 \/off=160 \/off=168.
Theorem YcnU {F}(s t:state 64 F) (hp fp sp branch top arr:word 64)slot lo hi kinds live:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv top ->Ya s Yyq branch ->Ya s(strlit "i")(n2w slot) ->slot<16 ->memory s(top+n2w 24)%w=panSem.Word arr ->Ysv s arr 17 lo hi ->hi<dimword 64 ->live branch ->kinds branch=branch_block ->w2n sp<=w2n top ->w2n top+88<=dimword 64 ->Yj0 s hp lo hi kinds live ->evaluate(YaCg,s)=(None,t) ->Yj0 t hp lo hi kinds live/\ (forall prev,memory s top=panSem.Word prev ->Ya t Ybv(if slot<? 15 then top else prev)) /\ (forall a,w2n a<w2n hp \/w2n sp<=w2n a -> (forall off,YcnT off ->a<>(branch+n2w off)%w) ->a<>(top+n2w 32)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Top Br Idx Index Arr Rows Hi Live Kind Above Room Forest Run.
destruct(Ya1 _ _ _ _ Run)as(u&Inc&Test).
destruct(YcZ _ _ _ _ Inc)as(index&Step& ->).
pose proof(Ybh s _ _(n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in Step;injection Step as<-.
set(start:=set_var(strlit "i")(ValWord(n2w(slot+1)))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(I:Ya start(strlit "i")(n2w(slot+1)))by apply YaT.
assert(T:Ya start Ybv top)by(exact(Yat s(strlit "i")(ValWord(n2w(slot+1)))Ybv top ltac:(discriminate)Top)).
assert(B:Ya start Yyq branch)by(exact(Yat s(strlit "i")(ValWord(n2w(slot+1)))Yyq branch ltac:(discriminate)Br)).
rewrite I in Test;cbn[ValWord word_cmp]in Test.
destruct(N.lt_ge_cases slot 15)as[Small|Last].
- assert(Comparison:word_lt(n2w(slot+1):word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false/\ (slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Comparison in Test.
destruct(Ya1 _ _ _ _ Test)as(v&PutSlot&Finish).
pose proof(Ybh start _ _(n2w 32)T)as Addr;unfold increment,Ybv in Addr.
destruct(YbS start v _(Var Local(strlit "i"))_ _ Addr I PutSlot)as(_&_&Keep).
destruct(Ybl _ _ _ _ PutSlot)as(L&_).
destruct(Ya1 _ _ _ _ Finish)as(z&StepSlot&StepMode).
destruct(YcZ _ _ _ _ StepSlot)as(new_slot&_& ->).
destruct(YcZ _ _ _ _ StepMode)as(new_mode&_& ->).
assert(Old:forall a,w2n a+8<=w2n hp ->memory v a=memory s a).
{ intros a Fit;apply Keep;intros ->;rewrite Yo in Fit by lia.
destruct Order as(_&Heap&Fp&Sp&_);lia. }
destruct Forest as(Layout&Graph&Values).
split.
+split;[exact Layout|].
exact(conj(Y8i _ _ hp _ _ Layout Graph Old) (Y8j _ _ hp lo hi _ _ Layout Values Old)).
+split.
*intros prev _;rewrite(proj2(N.ltb_lt _ _)Small).
unfold Ya,Ybv in*;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,L;exact T.
*intros a _ _ D;exact(Keep a D).
- assert(slot=15)by lia;subst slot.
change(15+1)with 16 in Test.
change(evaluate(YaFf,start)=(None,t))in Test.
destruct(YdV _ _ _ _ _ _ Test)as(src&v&Read&Rest& ->).
rewrite(YSw start top 24 arr src T Arr Read)in Rest.
set(entry:=set_var(strlit "arr2")(ValWord arr)start)in Rest.
assert(A:Ya entry(strlit "arr2")arr)by apply YaT.
assert(T':Ya entry Ybv top)by(exact(Yat start(strlit "arr2")(ValWord arr)Ybv top ltac:(discriminate)T)).
assert(B':Ya entry Yyq branch)by(exact(Yat start(strlit "arr2")(ValWord arr)Yyq branch ltac:(discriminate)B)).
destruct(YcnO entry v hp fp sp arr branch top lo hi kinds live M Arena Order A Rows Hi B' T' Live Kind Forest Rest)as(End&Parent&Keep).
split;[exact End|].
split.
+intros prev Link;change(Ya(YcU start v(strlit "arr2"))Ybv prev).
apply Ycw;[discriminate|exact(Parent prev Above Link)].
+intros a Area Off _;apply Keep;[exact Area|apply Off;now left|apply Off;now right;left|apply Off;now right;right;left|apply Off;now right;right;right].
Qed.
Theorem YcnV {F}(s t:state 64 F) (hp fp sp branch top child arr:word 64)slot lo hi kinds live:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv top ->Ya s(strlit "result")child ->memory s(top+n2w 16)%w=panSem.Word branch ->YI5(memory s)top(BranchFrame slot) ->Ycly s top arr 17 lo hi ->w2n arr+272<=w2n hp ->YDE(w2n arr)(w2n arr+272)kinds live ->hi<dimword 64 ->live branch ->kinds branch=branch_block ->YfG live child ->w2n sp<=w2n top ->w2n top+88<=dimword 64 ->Yj0 s hp lo hi kinds live ->evaluate(YaFR,s)=(None,t) ->Yj0 t hp lo hi kinds live/\ (forall prev,memory s top=panSem.Word prev ->Ya t Ybv(if slot<? 15 then top else prev)) /\ (forall a,w2n a<w2n hp \/w2n sp<=w2n a -> (forall off,YcnT off ->a<>(branch+n2w off)%w) ->a<>slot_address branch slot ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Top Child Br(Index&Tag&Cursor) (Arr&Rows)Extent SeparatedRanges Hi Live Kind Valid Low Upper(Layout&Graph&Values)Run.
assert(Floor:w2n hp<=w2n sp).
{ destruct Order as(_&Heap&Fp&Sp&_);lia. }
destruct(YdV _ _ _ _ _ _ Run)as(b&u&BRead&Body& ->).
rewrite(YSw s top 16 branch b Top Br BRead)in Body.
set(outer:=set_var(strlit "br")(ValWord branch)s)in Body.
assert(T:Ya outer Ybv top)by(exact(Yat s(strlit "br")(ValWord branch)Ybv top ltac:(discriminate)Top)).
destruct(YdV _ _ _ _ _ _ Body)as(i&v&Read&Updates& ->).
rewrite(YSw outer top 32(n2w slot)i T Cursor Read)in Updates.
set(entry:=set_var(strlit "i")(ValWord(n2w slot))outer)in Updates.
assert(Ready:Ya entry Ybv top/\Ya entry(strlit "i")(n2w slot) /\ Ya entry Yyq branch/\Ya entry(strlit "result")child).
{ unfold entry,outer,Ya,Ybv,Yyq;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Ready as(Te&I&B&Ch).
destruct(Ya1 _ _ _ _ Updates)as(linked&PutChild&Rest).
destruct(Ya1 _ _ _ _ Rest)as(ready&Occ&Advance).
destruct(YcnS entry linked(w2n hp)kinds live branch child slot lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Graph Values Live Kind Index Valid B I Ch PutChild)as(Linked&VLinked).
destruct(YbS entry linked child_address(Var Local(strlit "result"))_ child(YaFN entry branch slot B I)Ch PutChild)as(_&_&KeepChild).
destruct(Ybl _ _ _ _ PutChild)as(L&G).
assert(Tl:Ya linked Ybv top)by(unfold Ya;rewrite L;exact Te).
destruct(advancing_branch_occupancy linked ready top _ Tl Occ)as(Lr&Gr&KeepOcc).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room.
change(w2n branch+176<=w2n hp)in Room.
unfold slot_address;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(BranchFits:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room;exact Room. }
assert(KeepHeap:forall a,w2n a+8<=w2n hp ->memory ready a=memory linked a).
{ intros a Fit;apply KeepOcc;intros ->;rewrite Yo in Fit by lia;lia. }
assert(Forest:Yj0 ready hp lo hi kinds live).
{ split;[exact Layout|].
exact(conj(Y8i _ _ hp _ _ Layout Linked KeepHeap) (Y8j _ _ hp lo hi _ _ Layout VLinked KeepHeap)). }
assert(Saved:memory ready(top+n2w 24)%w=panSem.Word arr).
{ rewrite KeepOcc,KeepChild.
- exact Arr.
- change((top+n2w 24)%w<>slot_address branch slot).
intro E;apply(f_equal w2n)in E;rewrite ExactSlot,Yo in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia. }
assert(KeepRow:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+272 ->memory ready a=memory s a).
{ intros a From To;rewrite KeepHeap by lia.
apply KeepChild.
change(a<>(branch+n2w(32+slot*8))%w).
exact(Ycm9(w2n arr)(w2n arr+272)(w2n hp)kinds live branch a(32+slot*8)Layout ltac:(pose proof(w2n_lt hp);lia)Live ltac:(rewrite Kind;cbn[YcX];lia)SeparatedRanges From To). }
assert(ReadyRows:Ysv ready arr 17 lo hi).
{ intros j J;destruct(Rows j J)as(ptr&len&Data&Span).
exists ptr,len;split;[|exact Span].
unfold descriptor in*;rewrite !KeepRow;[exact Data| | | |].
- rewrite(proj2(YAB arr j 8)),Yo by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj2(YAB arr j 8)),Yo by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(YAB arr j 8)),Yo by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(YAB arr j 8)),Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Map:mapped ready)by(exact(YI _ _ _ _ Occ(YI _ _ _ _ PutChild M))).
assert(Ptrs:YaH ready hp fp sp)by(unfold YaH;rewrite Gr,G;exact Arena).
assert(Locs:forall k w,Ya entry k w ->Ya ready k w).
{ intros k w W;unfold Ya;rewrite Lr,L;exact W. }
destruct(YcnU ready v hp fp sp branch top arr slot lo hi kinds live Map Ptrs Order(Locs _ _ Te)(Locs _ _ B)(Locs _ _ I)Index Saved ReadyRows Hi Live Kind Low Upper Forest Advance)as(End&Parent&Last).
split;[exact End|].
split.
- intros prev Link.
assert(Link':memory ready top=panSem.Word prev).
{ rewrite KeepOcc,KeepChild.
- exact Link.
- change(top<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot in E;lia.
- intro E;apply(f_equal w2n)in E;rewrite Yo in E by lia;lia. }
apply Ycw;[discriminate|apply Ycw;[discriminate|exact(Parent prev Link')]].
- intros a In Off Slot Cursor' Occ'.
change(memory v a=memory s a).
rewrite Last by assumption;rewrite KeepOcc by exact Occ';apply KeepChild;exact Slot.
Qed.
End QaWu.
Module QaWv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaWu Qa0z QkS QaWl QaWU QaWm QaWT Q8U Qgn Qas QaWV QyZ Qp9 Qaa QQ QwY QU.
Open Scope N_scope.
Theorem YcnW {F}(s t:state 64 F) (hp fp sp top child db arr end_db:word 64)n lo hi slot rest kinds live:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv top ->Ya s YeK(n2w 0) ->Ya s(strlit "result")child ->YfG live child ->witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->Yj0 s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->separated_record_arrays(memory s)top(BranchFrame slot::rest)kinds live ->YBD s db arr n lo hi end_db ->YDE 0(w2n end_db)kinds live ->hi<=w2n hp ->w2n end_db<=w2n hp ->evaluate(YaFR,s)=(None,t) ->exists parent frames mode,Ya t Ybv parent/\Ya t YeK(n2w mode) /\ YaH t hp fp sp/\ witness_chain(memory t)(w2n sp)scratchEnd parent frames/\ Yj0 t hp lo hi kinds live/\ active_witness_records t hp lo hi kinds live parent frames/\ separated_record_arrays(memory t)parent frames kinds live/\ YBD t db arr n lo hi end_db/\ ((mode=0/\exists node,Ya t(strlit "result")node/\YfG live node) \/ (mode=2/\exists j,frames=BranchFrame j::rest/\Ya t(strlit "slot")(n2w j))).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix Hi DatabaseEnd Run.
pose proof Record as(ds&saved&Extent&Desc& (branch&Branch&Kind&Br) &Link&Older).
pose proof Desc as(Ds&_).
pose proof Sep as(ds' &saved' &D&L&Ranges&OlderRanges).
rewrite Ds in D;injection D as Eq;subst ds'.
rewrite Link in L;injection L as Eq;subst saved'.
pose proof Chain as(_&Low&High&Fields&_).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(HP:w2n hp<=w2n sp)by(destruct Order as(_&Heap&Fp&Sp&_);lia).
assert(Width:w2n branch+176<=w2n hp).
{ pose proof(proj1(proj1 Forest)branch Branch)as Size;rewrite Kind in Size;exact Size. }
destruct(YcnV s t hp fp sp branch top child ds slot lo hi kinds live M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(pose proof(w2n_lt hp);lia)Branch Kind Live Low ltac:(lia)Forest Run)as(New&Parent&Keep).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ unfold slot_address;rewrite Yo by(pose proof(w2n_lt hp);destruct Fields;lia);lia. }
assert(OffsetRoom:forall off,YcnT off ->off+8<=YcX(kinds branch)).
{ intros off H;unfold YcnT in H;rewrite Kind;cbn[YcX].
destruct H as[->|[->|[->| ->]]];lia. }
assert(Writes:forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->Ycn3 kinds live a).
{ intros a Fit Changed.
destruct(decide(a=slot_address branch slot))as[EqSlot|Other].
- exists branch,(32+slot*8);split;[exact Branch|split;[|exact EqSlot]].
destruct Fields as(Index&_);rewrite Kind;cbn[YcX];lia.
- destruct(classical_dec(exists off,YcnT off/\a=(branch+n2w off)%w))as[(off&Off&Equal)|Outside].
+exists branch,off;exact(conj Branch(conj(OffsetRoom off Off)Equal)).
+exfalso;apply Changed,Keep;[left;lia| |exact Other| |].
*intros off Off Eq;apply Outside;exists off;auto.
*intros ->;rewrite Yo in Fit by lia;lia.
*intros ->;rewrite Yo in Fit by lia;lia. }
assert(Scratch:forall a,active_witness_record_cell(memory s)top(BranchFrame slot::rest)a ->memory t a=memory s a).
{ intros a A.
destruct(Ycm5 top(BranchFrame slot::rest) (memory s)(w2n sp)scratchEnd a Chain Ceiling A)as(Above&_).
apply Keep;[now right| | | |].
- intros off Off ->;rewrite Yo in Above by(pose proof(OffsetRoom off Off);rewrite Kind in*;cbn[YcX]in*;lia).
pose proof(OffsetRoom off Off)as Room;rewrite Kind in Room;cbn[YcX]in Room;lia.
- intros ->;rewrite ExactSlot in Above;destruct Fields as(I&_);lia.
- exact(Ycm6 _ _ _ _ _ _ _ 32 Chain Ceiling A(or_introl eq_refl)).
- exact(Ycm6 _ _ _ _ _ _ _ 40 Chain Ceiling A(or_intror(or_introl eq_refl))). }
destruct(Ycn5 s t hp lo hi kinds live top(BranchFrame slot::rest)Record Sep(proj1 Forest)Writes Scratch)as(After&Separated).
assert(Database:YBD t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(YcnA s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node&off&In&Space&Eq).
exact(False_rect _(Ycm9 0(w2n end_db)(w2n hp)kinds live node a off(proj1 Forest)ltac:(pose proof(w2n_lt hp);lia)In Space Prefix ltac:(lia)Fit Eq)). }
destruct(YaFq s t hp fp sp scratchEnd branch top child slot rest 0 M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)as(parent&frames&mode&P&Md&End&Current&_&Cases).
pose proof(Parent saved Link)as Saved.
assert(ParentEq:parent=(if slot<? 15 then top else saved)).
{ unfold Ya in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
exists parent,frames,mode;split;[exact P|split;[exact Md|split;[exact End|split;[exact Current|split;[exact New|]]]]].
destruct Cases as[(Small&Slot& -> & ->)|(Last&Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in ParentEq;subst parent.
split;[exact(Ycm4 _ _ _ _ _ _ _ _ slot(slot+1)After)|].
split;[exact Separated|split;[exact Database|right;split;[reflexivity|exists(slot+1);auto]]].
- assert(LtFalse:(slot<? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in ParentEq;subst parent.
destruct After as(_&older&_&_&_&Stored&Tail).
assert(Link':memory t top=panSem.Word saved)by(rewrite Scratch;[exact Link|now left]).
rewrite Link' in Stored;injection Stored as Eq;subst older.
destruct Separated as(_&older&_&Stored&_&TailRanges).
rewrite Link' in Stored;injection Stored as Eq;subst older.
split;[exact Tail|split;[exact TailRanges|split;[exact Database|left;split;[reflexivity|]]]].
exists branch;split;[exact Result|now right].
Qed.
End QaWv.
Module QaWw.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaWn QaWq QaWv Qa10 Q8U Qgn Qas Qad Qa0X QaWV QaWU QaWm QaWT QyZ Qp9 QaWi QaB QU QaO QQ.
Open Scope N_scope.
Theorem YcnX {F}(s t:state 64 F) (hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv top ->Ya s YeK(n2w 0) ->Ya s(strlit "result")child ->YfG live child ->Ya s(strlit "db")db ->Ya s go_key(n2w 1) ->witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->Yj0 s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(frame::rest) ->separated_record_arrays(memory s)top(frame::rest)kinds live ->YBD s db arr n lo hi end_db ->YDE 0(w2n end_db)kinds live ->hi<=w2n hp ->w2n end_db<=w2n hp ->evaluate(snd Yis,s)=(None,t) ->exists next parent frames mode ks more,w2n hp<=w2n next/\YaH t next fp sp/\YbA next fp sp/\ Ya t Ybv parent/\Ya t YeK(n2w mode) /\ Ya t(strlit "db")db/\Ya t go_key(n2w 1) /\ witness_chain(memory t)(w2n sp)scratchEnd parent frames/\ Yj0 t next lo hi ks more/\ active_witness_records t next lo hi ks more parent frames/\ separated_record_arrays(memory t)parent frames ks more/\ YBD t db arr n lo hi end_db/\ YDE 0(w2n end_db)ks more/\ ((mode=0/\exists node,Ya t(strlit "result")node/\YfG more node) \/ (mode=2/\exists f tail,frames=f::tail/\Ya t(strlit "slot")(n2w(Ycmq f)))).
Proof.
intros M Arena Order Top Mode Child Live Db Go Chain Forest Records Separated Owned Prefix Hi End Run.
destruct(YcnD s t hp fp sp top child db arr end_db n lo hi frame rest kinds live M Arena Order Top Mode Child Live Chain Forest Records Separated Owned Prefix Run)as(entry&last&Arm&Exit&Map&Ptrs&Ch&Trees&Records' &Sep&Owned' &Locals).
assert(Final:forall name w,name<>strlit "hash" ->Ya last name w ->Ya t name w).
{ intros name w Ne W;rewrite Exit;apply Ycw;[congruence|exact W]. }
assert(RecordLeave:forall heap ks more parent frames,active_witness_records last heap lo hi ks more parent frames ->active_witness_records t heap lo hi ks more parent frames).
{ intros heap ks more parent frames Recorded.
apply(Ycm3 last t heap heap lo hi ks more ks more parent frames Recorded); [reflexivity|intros node In;auto|intros a _;rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(DatabaseLeave:YBD last db arr n lo hi end_db ->YBD t db arr n lo hi end_db).
{ intros H;apply(YcnA last t db arr n lo hi end_db H); [rewrite Exit;reflexivity|rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
rewrite(YaFt s top Mode Top(proj1 Chain))in Run.
assert(Db':Ya t(strlit "db")db).
{ unfold Ya;rewrite(QaO.Ybf(strlit "db")YaFr eq_refl s t None Run Logic.I).
exact Db. }
assert(Go':Ya t go_key(n2w 1)).
{ unfold Ya;rewrite(QaO.Ybf go_key YaFr eq_refl s t None Run Logic.I).
exact Go. }
assert(T:Ya entry Ybv top)by exact(Locals Ybv top ltac:(discriminate)Top).
assert(Md:Ya entry YeK(n2w 0))by exact(Locals YeK(n2w 0)ltac:(discriminate)Mode).
assert(R:Ya entry(strlit "result")child)by exact(Locals(strlit "result")child ltac:(discriminate)Child).
destruct frame as[|slot].
- destruct(YcnH entry last hp fp sp top child db arr end_db n lo hi rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix End Arm)as(parent&Rise&A&O&P&Mode' &Result&C&New&Active&S&Database&Disjoint).
exists(Yac hp(n2w 56)),parent,rest,0,(Yf4 kinds hp extension_block),(fun node=>live node \/node=hp).
split;[exact Rise|split;[rewrite Exit;exact A|split;[exact O|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Disjoint|]]].
left;split;[reflexivity|exists hp;split;[apply Final;[discriminate|exact Result]|right;right;reflexivity]].
- destruct(YcnW entry last hp fp sp top child db arr end_db n lo hi slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix Hi End Arm)as(parent&frames&mode&P&Mode' &A&C&New&Active&S&Database&Cases).
exists hp,parent,frames,mode,kinds,live.
split;[reflexivity|split;[rewrite Exit;exact A|split;[exact Order|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Prefix|]]].
destruct Cases as[(-> &node&Node&In)|(-> &j&Frames&Slot)].
+left;split;[reflexivity|exists node;split;[apply Final;[discriminate|exact Node]|exact In]].
+right;split;[reflexivity|exists(BranchFrame j),rest;split;[exact Frames|]].
apply Final;[discriminate|exact Slot].
Qed.
End QaWw.
Module QaWx.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaWc QaWi QaWw QaWV QaWl QaWU QaWm QaVk QaWT Qa1J QcE Qa0Y Q8U Qgn Qa0X Qas Qa0n QyZ Qp9 QU Qbc QQ Qa73 QbB.
Open Scope N_scope.
Local Opaque evaluate.
Definition YcnY {F}(s:state 64 F)lo hi live frames mode:Prop:= (mode=0/\exists child,Ya s(strlit "result")child/\YfG live child) \/ (mode=1/\exists p n,Ya s(strlit "cur_p")p/\Ya s(strlit "cur_n")n/\ lo<=w2n p/\w2n p+w2n n<=hi) \/ (mode=2/\exists frame rest,frames=frame::rest/\ Ya s(strlit "slot")(n2w(Ycmq frame))).
Record witness_assembly {F}(s:state 64 F)db arr end_db n lo hi fp hp sp top frames mode kinds live:Prop:={
assembly_mapped:mapped s;assembly_pointers:YaH s hp fp sp;assembly_order:YbA hp fp sp;assembly_top:Ya s Ybv top;assembly_mode:Ya s YeK(n2w mode);assembly_go:Ya s go_key(n2w 1);assembly_db_word:Ya s(strlit "db")db;assembly_chain:witness_chain(memory s)(w2n sp)scratchEnd top frames;assembly_forest:Yj0 s hp lo hi kinds live;assembly_records:active_witness_records s hp lo hi kinds live top frames;assembly_ranges:separated_record_arrays(memory s)top frames kinds live;assembly_db:YBD s db arr n lo hi end_db;assembly_db_range:YDE 0(w2n end_db)kinds live;assembly_end:w2n end_db<=w2n hp;assembly_cap:hi<=w2n hp;assembly_payload:YcnY s lo hi live frames mode }.
Definition YcnZ {F}(s:state 64 F)db arr end_db n lo hi fp:Prop:=exists hp sp top frames mode kinds live,witness_assembly s db arr end_db n lo hi fp hp sp top frames mode kinds live.
Definition Ycna {F}(s:state 64 F) (end_db fp:word 64)lo hi:Prop:=exists hp sp kinds live root,YaH s hp fp sp/\YbA hp fp sp/\ Yj0 s hp lo hi kinds live/\ YDE 0(w2n end_db)kinds live/\ Ya s go_key(n2w 0) /\Ya s(strlit "result")root/\YfG live root.
Local Lemma witness_database_rows_fit {F}(s:state 64 F)db arr n lo hi end_db:YBD s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_&_&_&_&_&_&_&Fit&_);exact Fit. Qed.
Theorem Ycnb {F}(s t:state 64 F)db arr end_db n lo hi fp:YcnZ s db arr end_db n lo hi fp ->evaluate(snd Yis,s)=(None,t) ->YcnZ t db arr end_db n lo hi fp \/Ycna t end_db fp lo hi.
Proof.
intros(hp&sp&top&frames&mode&kinds&live& [M Arena Ord Top Mode Go DbWord Chain Forest Records Ranges Db DbRange End Cap Payload])Run.
assert(Map:mapped t)by exact(YI _ _ _ _ Run M).
assert(DbFit:w2n arr+16*n<=w2n hp)by(pose proof(witness_database_rows_fit _ _ _ _ _ _ _ Db);lia).
assert(Owned:Yqw s db arr n lo hi).
{ apply(Ycn9 _ _ _ _ _ _ _ Db).
exists hp;split;[exact(proj1 Arena)|split;[exact End|exact(proj1(proj2 Ord))]]. }
assert(KeepDb:YNy s t hp ->YBD t db arr n lo hi end_db).
{ intros Kept;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(YcnA s t db arr n lo hi end_db Db Dom Endian).
intros a Below;apply Kept;lia. }
destruct Payload as[(-> &child&Result&Live)|[(-> &p&length&P&N&Lo&Hi)|(-> &frame&rest& -> &Slot)]].
- destruct frames as[|frame rest].
+change(top=n2w 0)in Chain;subst top.
rewrite(YaAB s Mode Top)in Run.
destruct(YcZ _ _ _ _ Run)as(value& [= <-] & ->).
right;exists hp,sp,kinds,live,child.
split;[exact Arena|split;[exact Ord|split;[exact Forest|split;[exact DbRange|split;[apply YaT|]]]]].
split;[exact(Yat _ go_key(ValWord(n2w 0))(strlit "result")child ltac:(discriminate)Result)|exact Live].
+destruct(YcnX s t hp fp sp top child db arr end_db n lo hi frame rest kinds live M Arena Ord Top Mode Result Live DbWord Go Chain Forest Records Ranges Db DbRange Cap End Run)as(next&parent&frames&mode&ks&more&Rise&P&O&T&Md&D&G&Ch&Trees&Rs&S&Database&Sep&Choice).
left;exists next,sp,parent,frames,mode,ks,more.
constructor;try assumption;try lia.
destruct Choice as[Stop|Next];[now left|right;now right].
- assert(Config:Ysa s hp fp sp top frames 1).
{ split;[exact M|split;[exact Arena|split;[exact Ord|split;[exact Top|split;[exact Mode|split;[exact Chain|]]]]]].
split;[exact(Ycn6 s hp lo hi kinds live top frames Records(proj1 Forest))|].
right;right;reflexivity. }
destruct(YcmX s t hp fp sp db arr top p length n lo hi frames kinds live Config Owned DbFit Records Ranges Forest DbWord P N Lo Hi Cap Run)as(next&scratch&parent&frames' &mode&ks&more&Rise& (_&Ptr&Ord' &T&Md&Ch&_&_) &_&Rs&S&Trees&Added&Old&Same&Locals&Choice).
left;exists next,scratch,parent,frames',mode,ks,more.
constructor;try assumption;try lia.
+exact(Locals go_key(n2w 1)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Go).
+exact(Locals(strlit "db")db ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)DbWord).
+exact(KeepDb Old).
+exact(Ycm8 0(w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+destruct Choice as[Child|(-> &f&Frames&Shape&Slot)];[now left|right;right].
split;[reflexivity|exists f,frames;split;[exact Frames|]].
destruct Shape as[->| ->];exact Slot.
- destruct(Ycms s t hp fp sp db arr top n lo hi frame rest kinds live M Arena Ord Owned DbFit Chain Records Ranges Forest Top Mode DbWord Slot Run)as(next&ks&more&descends&Rise&P&O&T&Md&Ch&Rs&S&_&Trees&NewPayload&Added&Old&Same&DbWord' &Go').
left;exists next,sp,top,(frame::rest),(YaCe descends),ks,more.
constructor;try assumption;try lia.
+exact(Go' _ Go).
+exact(KeepDb Old).
+exact(Ycm8 0(w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+destruct descends.
*right;left;exact(conj eq_refl NewPayload).
*left;exact(conj eq_refl NewPayload).
Qed.
Local Lemma Ycnc {F}(s:state 64 F)db arr end_db n lo hi fp:YcnZ s db arr end_db n lo hi fp ->YcnZ(dec_clock s)db arr end_db n lo hi fp.
Proof.
intros(hp&sp&top&frames&mode&kinds&live&Inv).
exists hp,sp,top,frames,mode,kinds,live.
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(Ycm3 s(dec_clock s)hp hp lo hi kinds live kinds live top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.
Theorem Ycnd {F}(s t:state 64 F)db arr end_db n lo hi fp:YcnZ s db arr end_db n lo hi fp ->evaluate(witness_scan,s)=(None,t) ->Ycna t end_db fp lo hi.
Proof.
remember(clock s)as ticks eqn:Tick;revert s t Tick.
induction ticks as[ticks IH]using(well_founded_induction N.lt_wf_0).
intros s t Clock Build Run.
pose proof Build as(_&_&_&_&_&_&_& [_ _ _ _ _ Go _ _ _ _ _ _ _ _ _ _]).
unfold witness_scan in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Guard:eval s(fst Yis)=Some(ValWord(n2w 1))).
{ change(eval s(Cmp asm.NotEqual(Var Local go_key)(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn[eval];rewrite Go;reflexivity. }
rewrite Guard in Run;cbn[ValWord]in Run.
assert(Yes:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by reflexivity.
rewrite Yes in Run.
destruct(clock s=?0)eqn:ClockZero;[discriminate Run|].
apply N.eqb_neq in ClockZero.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(snd Yis,dec_clock s))as[[exit|]u]eqn:Body.
- pose proof(YaUR _ _ _ Body)as Ordinary.
destruct exit;try contradiction;discriminate Run.
- destruct(Ycnb(dec_clock s)u db arr end_db n lo hi fp(Ycnc _ _ _ _ _ _ _ _ Build)Body)as[Next|Finished].
+pose proof(evaluate_clock _ _ _ _ Body)as Used.
cbn[dec_clock set_clock clock]in Used.
exact(IH(clock u)ltac:(lia)u t eq_refl Next Run).
+destruct Finished as(hp&sp&ks&more&root&Arena&Ord&Forest&Sep&Stop&R&Live).
change(evaluate(witness_scan,u)=(None,t))in Run.
rewrite(YaAC u Stop)in Run;injection Run as<-.
exists hp,sp,ks,more,root;exact(conj Arena(conj Ord(conj Forest(conj Sep(conj Stop(conj R Live)))))).
Qed.
End QaWx.
Module QaWy.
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
Import QaWx Qa0Y QcE Qa1J QaWV Qas Q8U Qgn QaWm QaVk QaWU QyZ Qp9 QT QU QQ QdP QaZ QhC Qa1.
Open Scope N_scope.
Local Opaque evaluate.
Definition Ycne {F}(s:state 64 F)program(initial fp:word 64)lo hi:Prop:=forall ret t,evaluate(program,s)=(Some(panSem.Return ret),t) ->exists hp sp kinds live root,ret=ValWord root/\YaH t hp fp sp/\YbA hp fp sp/\ Yj0 t hp lo hi kinds live/\YDE 0(w2n initial)kinds live/\YfG live root.
Local Lemma Ycnf {F} p(s:state 64 F)initial fp lo hi:after_declarations s p(fun u=>Ycne u(drop_declarations p)initial fp lo hi) ->Ycne s p initial fp lo hi.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations].
intros H ret t Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(arg&u&V&Eval& ->).
exact(IH p _(H _ V)ret u Eval).
Qed.
Theorem Ycng {F}(s:state 64 F) (hp fp sp db arr input size:word 64)n lo hi:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yqw s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->Ycne s(Yh guestFn__decode_witness_node_body)hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap.
apply Ycnf.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold Ycne.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp PV curn NV mode[= <-]slot[= <-]go[= <-].
cbn[eval set_var set_locals locals]in PV,NV.
rewrite !FLOOKUP_UPDATE,P in PV;injection PV as<-.
rewrite !FLOOKUP_UPDATE,N in NV;injection NV as<-.
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(T:Ya entry Ybv(n2w 0)).
{ unfold entry,Ya,Ybv;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mode:Ya entry YeK(n2w 1)).
{ unfold entry,Ya,YeK;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Build:YcnZ entry db arr hp n lo hi fp).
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
+split;[intros node[]|intros a b[]].
+split;[intros node[]|intros node off[]].
- exact Logic.I.
- exact Logic.I.
- apply(YcnA s entry db arr n lo hi hp(Ycn8 s db arr n lo hi hp Db(proj1 Arena)Extent));reflexivity.
- intros node[].
- reflexivity.
- exact Cap.
- right;left;split;[reflexivity|exists input,size].
unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
exact(conj eq_refl(conj eq_refl(conj Low High))). }
intros ret t Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:Loop.
- injection Run as Eq _;subst res.
assert(Rank:Y2K entry(YoK(w2n sp-w2n fp)[]1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Ysa;split;[exact M|split;[exact Arena|split;[exact Order|]]].
split;[exact T|split;[exact Mode|split;[reflexivity|split;[exact Logic.I|right;right;reflexivity]]]]. }
assert(Frame:YaUP entry fp)by(exists hp,sp;split;assumption).
destruct(witness_scan_frame _ entry fp Rank Frame _ _ Loop Logic.I)as(Bad&_);discriminate Bad.
- destruct(Ycnd entry u db arr hp n lo hi fp Build Loop)as(next&scratch&kinds&live&root&Pointers&ArenaOrder&Forest&Sep&_&Result&Live).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Result in Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run].
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Pointers(conj ArenaOrder(conj Forest(conj Sep Live))))).
Qed.
End QaWy.
Module QaWz.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWy Qa7O Qas Qad QaVk QaVl QaWU Qae QaWV Qa1 QU QT QN QQ Qaz Qp9 Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma returning_cleanup_arguments {F} dst f args eid key cleanup cleanup_args tail(s t:state 64 F)out:evaluate(Seq(panLang.Call(Some(Some(Local,dst),Some(eid,(key,YaCr eid key cleanup cleanup_args))))f args)tail,s)=(Some(panSem.Return out),t) ->exists vs pc ls rt v z,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(pc,(ls,rt)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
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
destruct(_&&_)%bool;[|discriminate Run].
lazymatch type of Run with context[evaluate(YaCr _ _ _ _,?entry)]=>set(handler:=entry)in*end.
destruct(evaluate(YaCr _ _ _ _,handler))as[[r|]u]eqn:H;[injection Run as -> ->|].
all:exfalso;eapply YaCs;[exact H|exact Logic.I].
Qed.
Local Lemma witness_database_same_frame {F}(s t:state 64 F)hp db arr n lo hi:Yn s hp ->w2n hp<=w2n Yy ->w2n arr+16*n<=w2n hp ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yqw s db arr n lo hi ->Yqw t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(Yck9 s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(YckA s t arr hp n lo hi Fits(proj2(Yck6 s db arr n lo hi Db)) (fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
Theorem Ycnh {F}(s:state 64 F) (hp fp sp db arr input size:word 64)n lo hi:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yqw s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->Ycne s(Yh guestFn__decode_witness_node_mpt)hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap ret t Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd&z&_&Tail& ->).
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)as(args&pc&ls&shape&value&mid&Args&Look&Call&Finish).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,DB,P,N in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)], (Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[set_var set_locals code]in Look;rewrite(proj1 M),Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Dbc:Yqw callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent);try reflexivity;exact Db. }
assert(W:Ya callee(strlit "db")db/\Ya callee(strlit "p")input/\Ya callee(strlit "n")size).
{ unfold callee,Ya;cbn[set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(Ycng callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap value mid Call)as(next&scratch&kinds&live&root& -> &Ptrs&Ord&Forest&Sep&In).
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in*end.
assert(Ret:Ya returning(strlit "nd")root)by(unfold returning,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y8y returning z(strlit "nd")root ret Ret Finish)as(-> & ->).
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Ptrs(conj Ord(conj Forest(conj Sep In))))).
Qed.
Theorem Ycni {F}(s t:state 64 F) (hp fp sp db arr input size:word 64)n lo hi ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yqw s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return ret),t) ->exists next kinds live root,ret=ValWord root/\YaH t next fp sp/\YbA next fp sp/\ Yj0 t next lo hi kinds live/\YDE 0(w2n hp)kinds live/\YfG live root.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&mark&z&u& [= <-] &Look&Call&Rest& ->).
rewrite(proj1 M)in Look.
destruct(mark_result pc ls rt s z sp mark Look(proj2(proj2 Arena))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&exit&_&Tail& ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)as(vs&block&bindings&shape&item&parsed&Args&Lookup&Parse&After).
assert(A:extra.OPT_MMAP(eval start) [Var Local(strlit "db");Var Local(strlit "p");Var Local(strlit "n");Var Local(strlit "mark")]=Some[ValWord db;ValWord input;ValWord size;ValWord sp]).
{ unfold start;cbn[extra.OPT_MMAP eval set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,DB,P,N;reflexivity. }
rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)], (Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Parse with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Dbc:Yqw callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent);try reflexivity;exact Db. }
assert(W:Ya callee(strlit "db")db/\Ya callee(strlit "p")input/\Ya callee(strlit "n")size).
{ unfold callee,Ya;cbn[set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(Ycnh callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap item parsed Parse)as(next&scratch&kinds&live&root& -> &Ptrs&Ord&Forest&Sep&In).
assert(NoReturn:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "mark")],a)<> (Some(panSem.Return w),b)).
{ intros a b w H.
destruct(YbM _ _ _ _ _ H Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_).
discriminate Bad. }
destruct(YdE _ _ _ _ _ NoReturn After)as(released&Rel&Finish).
destruct(YbM _ _ _ _ _ Rel Logic.I)as(args' &pc' &ls' &rt' &value&done0&Args' &Look' &Ran&_& ->).
set(before:=set_var(strlit "nd")(ValWord root)(set_locals(locals start)parsed))in*.
assert(Mark:Ya before(strlit "mark")sp).
{ unfold before,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval before)[Var Local(strlit "mark")]=Some args')in Args'.
cbn[extra.OPT_MMAP eval]in Args';rewrite Mark in Args';injection Args' as<-.
unfold before in Look';cbn[set_var set_locals code]in Look'.
rewrite(proj1(YI _ _ _ _ Parse M))in Look'.
destruct(YaCu _ _ _ _ _ _ _ Look' Ran)as[G Mem].
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in*end.
assert(R:Ya returning(strlit "nd")root).
{ unfold returning,before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Y8y returning exit(strlit "nd")root ret R Finish)as(-> & ->).
exists next,kinds,live,root;split;[reflexivity|split;[|split]].
- change(YaH done0 next fp sp).
destruct Ptrs as(Hp&Fp&_);unfold YaH;rewrite G,!FLOOKUP_UPDATE;exact(conj Hp(conj Fp eq_refl)).
- destruct Ord as(Base&Limit&_&_&_&Al&_).
destruct Order as(_&_&Floor&Between&High' &_&Fp&Sp).
exact(conj Base(conj Limit(conj Floor(conj Between(conj High'(conj Al(conj Fp Sp))))))).
- split;[|exact(conj Sep In)].
change(Yj0 done0 next lo hi kinds live);unfold Yj0 in*.
rewrite Mem;exact Forest.
Qed.
End QaWz.
Module QaX0.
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
Import QaWa QaWV QaWj Qa7O Qgn Qad QaM QaH Qae Qax QU QT QN QaZ QaB Qbc QaD Qbl QJ Qab QqB Qd8 Qbb QyZ Qp9 QaP QaS QaWK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition root_hash_copy:prog 64:=Call(Some(None,None))(strlit "memcpy") [Var Local(strlit "h");Var Local(strlit "root_hash");Const(n2w 32)].
Local Definition root_hash_bind:prog 64:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)] (Seq root_hash_copy(Store(increment(strlit "nd")(n2w 24))(Var Local(strlit "h")))).
Local Definition root_hash_guard:exp 64:=Cmp NotEqual(Var Local(strlit "nd"))(Const(n2w 0)).
Local Lemma witness_suffix_shape:YcmS=Seq(If root_hash_guard root_hash_bind Skip) (panLang.Return(Var Local(strlit "nd"))).
Proof. reflexivity. Qed.
Local Lemma witness_hash_copy_frame {F}(s t:state 64 F)dst src:code s=Yi ->Ya s(strlit "h")dst ->Ya s(strlit "root_hash")src ->w2n dst+32<=dimword 64 ->evaluate(root_hash_copy,s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdS s t(w2n dst)32.
Proof.
intros C D H Space Run.
destruct(Ydi s t None _ _ Run)as(b&ls&rt&rv&z& (args&A&L&_) &Call&Frame&Locals).
cbn[extra.OPT_MMAP eval]in A;rewrite D,H in A;injection A as<-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Destination:Ya callee(strlit "dst")dst).
{ change(FLOOKUP(FEMPTY|+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "dst")=Some(ValWord dst)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Count:Ya callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY|+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:32+32<dimword 64)by(change(64<18446744073709551616);lia).
pose proof(YXV callee z dst 32 rv Destination Count Fits Space Call)as Keep.
split;[exact Locals|split].
- change(globals(Yl t)=globals(Yl callee));rewrite Frame.
exact(YOk callee z _ C Call).
- intros a Away;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Keep a Away).
Qed.
Theorem Ycnj {F}(s t:state 64 F) (hp node hash:word 64)lo hi kinds live ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "nd")node ->Ya s(strlit "root_hash")hash ->YfG live node ->Yj0 s hp lo hi kinds live ->evaluate(YcmS,s)=(Some(panSem.Return ret),t) ->ret=ValWord node/\Yj0 t hp lo hi kinds live/\YaK(w2n hp)(globals t).
Proof.
intros C Hp Limit Nd Hash Live Forest Run.
rewrite witness_suffix_shape in Run.
destruct(YaE(If root_hash_guard root_hash_bind Skip) (panLang.Return(Var Local(strlit "nd")))s t ret eq_refl Run)as(u&Cache&Return).
assert(G:eval s root_hash_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1))).
{ unfold root_hash_guard;cbn[eval];rewrite Nd;cbn[ValWord word_cmp].
destruct(bool_decide(node=n2w 0));reflexivity. }
destruct(bool_decide(node=n2w 0))eqn:IsZero.
- rewrite Ym2 in Cache by exact G.
rewrite(evaluate_eqn Skip)in Cache;injection Cache as<-.
destruct(Y8y s t(strlit "nd")node ret Nd Return)as(-> & ->).
split;[reflexivity|split;[exact Forest|exists hp;exact(conj Hp(conj(N.le_refl _)Limit))]].
- rewrite Yrb in Cache by exact G.
assert(In:live node).
{ destruct Live as[Eq|In];[|exact In].
apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(Yhl _ _ _ _ _ _ _ Cache)as(args&b&ls&rt&v&z&finish&A&L&Alloc&Tail& ->).
injection A as<-.
unfold lookup_code in L;rewrite C,Yex in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Bytes:Ya callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YdU callee z(n2w 32)v C Bytes Alloc)as(allocated&Old&Room&Top& -> &Mem&Global).
change(Yn s allocated)in Old;unfold Yn in Old,Hp;rewrite Hp in Old;injection Old as Eq;subst allocated.
specialize(Room Limit);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt(Yac hp(n2w 32)))as WordLimit.
set(entry:=set_var(strlit "h")(ValWord hp)(set_locals(locals s)z))in Tail.
assert(H:Ya entry(strlit "h")hp)by apply YaT.
assert(Hs:Ya entry(strlit "root_hash")hash)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hash).
assert(Node:Ya entry(strlit "nd")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Cs:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
destruct(Ya1 _ _ _ _ Tail)as(copied&Copy&Put).
destruct(witness_hash_copy_frame entry copied hp hash Cs H Hs ltac:(lia)Copy)as(Loc&CopyG&Keep).
assert(Nc:Ya copied(strlit "nd")node)by(unfold Ya;rewrite Loc;exact Node).
assert(Who:Ya copied(strlit "h")hp)by(unfold Ya;rewrite Loc;exact H).
destruct(YbS copied finish _(Var Local(strlit "h"))_ hp(Ybh copied _ _(n2w 24)Nc)Who Put)as(_&_&Write).
destruct(Ybl _ _ _ _ Put)as(Same&StoreG).
assert(Ret:Ya(YcU s finish(strlit "h"))(strlit "nd")node).
{ apply Ycw;[discriminate|unfold Ya;rewrite Same;exact Nc]. }
destruct(Y8y _ t(strlit "nd")node ret Ret Return)as(-> & ->).
destruct Forest as(Layout&Graph&Values).
assert(OldHeap:forall a,w2n a+8<=w2n hp ->memory copied a=memory s a).
{ intros a Below;rewrite Keep;[change(memory z a=memory s a);rewrite Mem;reflexivity|now left]. }
split;[reflexivity|split].
+split;[exact Layout|].
exact(Ycmx(memory copied)(memory finish)(w2n hp)kinds live node 24 lo hi Layout ltac:(pose proof(w2n_lt hp);lia)In ltac:(destruct(kinds node);cbn[YcX];lia)(or_intror(or_intror eq_refl)) (Y8i _ _ hp _ _ Layout Graph OldHeap) (Y8j _ _ hp lo hi _ _ Layout Values OldHeap)Write).
+exists(Yac hp(n2w 32));split;[|lia].
change(Yn finish(Yac hp(n2w 32))).
unfold Yn;rewrite StoreG,CopyG.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 32)))).
rewrite Global,FLOOKUP_UPDATE;reflexivity.
Qed.
End QaX0.
Module QaX1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaWa QaWz QaX0 Qas QaVk QaWe QtE QaWV QyZ Qp9 QaP QaWU QQ QT QU QaS QaNQ Qae.
Open Scope N_scope.
Theorem Ycnk {F}(s t:state 64 F) (hp fp sp db hash arr:word 64)n lo hi ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yqw s db arr n lo hi ->w2n arr+16*n<=w2n hp ->hi<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->exists bound kinds live root,ret=ValWord root/\YaK(w2n bound)(globals t) /\ Yj0 t bound lo hi kinds live/\YDE 0(w2n hp)kinds live/\YfG live root.
Proof.
intros M Arena Order Db Extent Cap D Hash Run.
destruct(decide(ret=ValWord(n2w 0)))as[->|Nonzero].
- exists hp,(fun _=>hashed_block),(fun _=>False),(n2w 0).
split;[reflexivity|split;[exact(YcQj s t hp fp sp _ M Arena Order Run)|]].
split;[|split;[intros node[]|now left]].
split;[split;[intros node[]|intros a b[]]|split;[intros node[]|intros node off[]]].
- destruct(YcmU s t db hash arr n lo hi ret(proj1 M)D Hash(Yck6 s db arr n lo hi Db)Run Nonzero)as(en&decoded&p&length&child&post&closed&_&DbWord&P&N&Low&High&Decode&Frame&Nd&H&C&Mem&G&Tail&Memory&GlobalEnd).
pose proof(Frame hp fp sp M Arena Order)as Entry.
assert(Dbc:Yqw en db arr n lo hi).
{ exact(Ycma s en hp fp sp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent Db Entry). }
destruct Entry as(Map&Ord&Pointers&_&_).
destruct(Ycni en decoded hp fp sp db arr p length n lo hi child Map Pointers Ord Dbc Extent DbWord P N Low High Cap Decode)as(next&kinds&live&root& -> &Ptrs&O&Forest&Sep&In).
assert(Heap:Yn post next)by(unfold Yn;rewrite G;exact(proj1 Ptrs)).
assert(AtPost:Yj0 post next lo hi kinds live)by(unfold Yj0;rewrite Mem;exact Forest).
destruct(Ycnj post closed next root hash lo hi kinds live ret C Heap(proj1(proj2 O))Nd H In AtPost Tail)as(-> &End&Alloc).
exists next,kinds,live,root;split;[reflexivity|split;[rewrite GlobalEnd;exact Alloc|]].
split;[|exact(conj Sep In)].
unfold Yj0;rewrite Memory;exact End.
Qed.
End QaX1.
Module QaX2.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaWV Qp9 QaWU QaWW QaS Qae Qaa.
Open Scope N_scope.
Definition Y54 {F}(s:state 64 F)(ws:word 64)lo hi:Prop:=exists bound kinds live child,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ memory s(ws+n2w 24)%w=panSem.Word child/\ YaK(N.max(w2n ws+40)(w2n bound))(globals s) /\ Yj0 s bound lo hi kinds live/\ YDE 0(w2n ws+40)kinds live/\ YfG live child.
Lemma Ycnl {F}(s t:state 64 F)(ws hp:word 64)lo hi:Y54 s ws lo hi ->Yn s hp ->YaK(w2n hp)(globals t) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y54 t ws lo hi.
Proof.
intros(bound&kinds&live&child&Ws&Root&Alloc&Forest&Sep&In)Heap(stop&Stop&NoShrink&Ceiling)Key Keep.
destruct Alloc as(base&Base&Space&_).
unfold Yn in Heap;rewrite Heap in Base;injection Base as<-.
exists bound,kinds,live,child;rewrite Key;split;[exact Ws|split].
- rewrite Keep;[exact Root| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[exists stop;split;[exact Stop|lia]|split;[|exact(conj Sep In)]].
apply(YcmE s t bound(w2n ws+40)lo hi kinds live Forest Sep).
intros a Above Below;apply Keep;lia.
Qed.
End QaX2.
Module QaX3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaX2 QaS.
Open Scope N_scope.
Definition YGF {F}(s:state 64 F)(ws hp:word 64)lo hi:Prop:=forall t:state 64 F,YaK(w2n hp)(globals t) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y54 t ws lo hi.
Lemma Ycnm {F}(s t:state 64 F)(ws hp:word 64)lo hi:YGF s ws hp lo hi ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YGF t ws hp lo hi.
Proof.
intros Forest Key Keep u Alloc UKey UKeep.
apply(Forest u Alloc(eq_trans UKey Key)).
intros a Lo Hi;rewrite UKeep,Keep by assumption;reflexivity.
Qed.
End QaX3.
Module QaX4.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaX3 QaX2 QaWW QaWV Qp9 QaWU QaS Qae Qaa.
Open Scope N_scope.
Definition Ysd {F}(s:state 64 F)ws bs lo hi:Prop:=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ YaK(w2n bs)(globals s) /\ YGF s ws bs lo hi/\hi<=w2n ws.
Theorem Ycnn {F}(s:state 64 F)ws bs bound kinds live child lo hi:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YaK(w2n bs)(globals s) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->memory s(ws+n2w 24)%w=panSem.Word child ->N.max(w2n ws+40)(w2n bound)<=w2n bs ->Yj0 s bound lo hi kinds live ->YDE 0(w2n ws+40)kinds live ->YfG live child ->hi<=w2n ws ->Ysd s ws bs lo hi.
Proof.
intros Bs Backed Ws Cell Extent Forest Sep Live InputEnd.
split;[exact Bs|split;[exact Backed|split;[|exact InputEnd]]].
intros t(hp&Hp&Grow&Limit)Key Keep.
exists bound,kinds,live,child;rewrite Key;split;[exact Ws|split].
- rewrite Keep;[exact Cell| |];rewrite Yo by(pose proof(w2n_lt bs);lia);lia.
- split;[exists hp;split;[exact Hp|lia]|split;[|exact(conj Sep Live)]].
apply(YcmE s t bound(w2n ws+40)lo hi kinds live Forest Sep).
intros a Above Below;apply Keep;lia.
Qed.
Lemma Ycno {F}(s:state 64 F)ws bs lo hi:Ysd s ws bs lo hi ->Y54 s ws lo hi.
Proof. intros(_&Alloc&Forest&_);exact(Forest s Alloc eq_refl(fun _ _ _=>eq_refl)). Qed.
Theorem Y2R {F}(s t:state 64 F)ws bs hp lo hi:Ysd s ws bs lo hi ->Yn s hp ->YaK(w2n hp)(globals t) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ysd t ws bs lo hi.
Proof.
intros(Bs& (base&Base&Older&_) &Forest&InputEnd)Ptr(next&Next&Grow&Limit)Key Ws Keep.
unfold Yn in Ptr;rewrite Ptr in Base;injection Base as<-.
split;[now rewrite Key|split].
- exists next;split;[exact Next|lia].
- split;[|exact InputEnd].
apply(Ycnm s t ws bs lo hi Forest Ws).
intros a Low High;apply Keep;lia.
Qed.
End QaX4.
Module QaX5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaNM Qcx QnF QaS Qcm QMc QbJ QaD QaM Qfw Qe2 Qag QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma allocated_block_frontier {F}(s t:state 64 F)low ret:mapped s ->YaK low(globals s) ->evaluate(YP2,s)=(Some(panSem.Return ret),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs/\ YaK(w2n bs)(globals t).
Proof.
intros M(bs&Heap&Low&Ceiling)Run.
destruct(YaE(Yl8(strlit "bs")80)YCc s t ret eq_refl Run)as(mid&Alloc&Fields).
destruct(Ytl s mid(strlit "bs")80 bs(proj1 M)Heap Ceiling eq_refl Alloc)as(_&_&_&Globals).
pose proof(YI _ _ _ _ Alloc M)as Map.
exists bs;split;[|split;[exact Low|]].
2:exact(Y4z s t YP2 _ _ ltac:(vm_compute;reflexivity)M(ex_intro _ bs(conj Heap(conj(N.le_refl _)Ceiling)))Run(or_intror(ex_intro _ ret eq_refl))).
rewrite(Yap _ _ block_state_unchanged_by_tables(YCc,mid)(proj1 Map)ltac:(vm_compute;reflexivity)_ _ Fields).
change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs)).
rewrite Globals,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Ycnp {F}(s t:state 64 F)low ret:mapped s ->YaK low(globals s) ->evaluate(YcQa,s)=(Some(panSem.Return ret),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs/\ YaK(w2n bs)(globals t).
Proof.
intros M Floor Run.
rewrite witness_cache_initializer_shape in Run.
destruct(YaE(Store(YRp(strlit "ws")(n2w 24))(Var Local(strlit "root")))YclU s t ret eq_refl Run)as(cache&Install&Cache).
destruct(Ybl _ _ _ _ Install)as(_&RootGlobals).
pose proof(YI _ _ _ _ Install M)as MapCache.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _(reached_root _ cache)Cache)as(args&body&ls&shape&val&z&last&_&Lookup&_&Call&Scalar&_&Tail& ->).
destruct(YfC val Scalar)as(tab& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 MapCache),Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
set(continued:=set_var(strlit "t")(ValWord tab)(set_locals(locals cache)z))in Tail.
assert(Alloc:YaK low(globals continued)).
{ exact(Y4z callee z(Yh guestFn_htab_new)_ low eq_refl MapCache ltac:(change(YaK low(globals cache));now rewrite RootGlobals)Call(or_intror(ex_intro _ _ eq_refl))). }
destruct(YaE YclT YP2 continued last ret eq_refl Tail)as(block&Store&RunBlock).
destruct(Ybl _ _ _ _ Store)as(_&CacheGlobals).
assert(Mb:mapped block)by exact(YI _ _ _ _ Store(YI _ _ _ _ Call MapCache)).
exact(allocated_block_frontier block last low ret Mb ltac:(rewrite CacheGlobals;exact Alloc)RunBlock).
Qed.
End QaX5.
Module QaX6.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaWY QnX QaX1 QaWX QaNM QaNP QaNQ QaS QaVk Qas Qad QT QU QQ QyZ QaWV Qag QaX4 QaX5 Qaa.
Open Scope N_scope.
Theorem Ycnq {F}(s t:state 64 F) (ws fp sp db hash descriptors:word 64)n lo hi ret:mapped s ->YaH s ws fp sp ->YbA ws fp sp ->Yqw s db descriptors n lo hi ->w2n descriptors+16*n<=w2n ws ->hi<=w2n ws ->Ya s(strlit "nodedb")db ->Ya s(strlit "state_root")hash ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists bs,Ysd t ws bs lo hi/\memory t ws=panSem.Word db.
Proof.
intros M Arena Order Db Extent Cap DbWord Hash Run.
destruct(YcmP s t ws db hash descriptors n lo hi ret M(proj1 Arena)(proj1(proj2 Order))Extent DbWord Hash Db Run)as(en&decoded&value&post&closed&_&DB&H&Owned&Decode&Map&Frame&Room&Ws&DbCell&LocalRoot&MapPost&Mem&G&Finish&FinalMem&FinalG).
set(base:=Yac ws(n2w 40))in*.
destruct(Frame fp sp Arena Order)as(Old&Ord).
destruct(Ycnk en decoded base fp sp db hash descriptors n lo hi value Map Old Ord Owned ltac:(lia)ltac:(lia)DB H Decode)as(bound&kinds&live&root& -> &Alloc&Forest&Sep&In).
assert(W:YaK(w2n ws+40)(globals post)).
{ rewrite G.
destruct(YcQj en decoded base fp sp _ Map Old Ord Decode)as(top&Ptr&Grow&Limit).
exists top;split;[exact Ptr|lia]. }
assert(A:YaK(w2n bound)(globals post))by(rewrite G;exact Alloc).
assert(Post:Ya post(strlit "root")root)by exact LocalRoot.
assert(Where:FLOOKUP(globals post)(strlit "ws")=Some(ValWord ws)).
{ rewrite G;destruct decoder_keeps_ws as(Closed&Check).
rewrite(Yap _ _ Closed(Yh guestFn_decode_witness_to_mpt,en) (proj1 Map)Check _ _ Decode);exact Ws. }
assert(Graph:Yj0 post bound lo hi kinds live)by(unfold Yj0;rewrite Mem;exact Forest).
destruct(YcmJ post closed bound ws root(w2n base)lo hi kinds live ret MapPost A W Where Post Room Graph Sep Finish)as(Stored&FinalForest&Keeps).
assert(Floor:YaK(N.max(w2n ws+40)(w2n bound))(globals post)).
{ destruct W as(h&Heap&WH&Limit);destruct A as(h' &OldHeap&Bound&_).
rewrite Heap in OldHeap;injection OldHeap as<-.
exists h;split;[exact Heap|lia]. }
destruct(Ycnp post closed _ ret MapPost Floor Finish)as(bs&Bs&Older&Backed).
assert(DbCellFinal:memory t ws=panSem.Word db).
{ assert(Apart:forall off,0<off<40 ->ws<>(ws+n2w off)%w).
{ intros off SeparatedRanges E;apply(f_equal w2n)in E.
rewrite Yo in E by(pose proof(w2n_lt base);lia);lia. }
assert(BackedWs:YaK(w2n ws+8)(globals post)).
{ destruct W as(front&HeapFront&Fit&CapTop);exists front;split;[exact HeapFront|lia]. }
assert(NonNull:ws<>(n2w 0+n2w 24)%w).
{ intro E;apply(f_equal w2n)in E;change(w2n ws=24)in E.
pose proof(proj1 Order)as Base;change(2701131776<=w2n ws)in Base;lia. }
rewrite FinalMem,(Keeps ws BackedWs(Apart 24 ltac:(lia))(Apart 32 ltac:(lia))),Mem.
rewrite(YcQi en decoded base fp sp(ValWord root)ws Map Old Ord Decode ltac:(lia)NonNull);exact DbCell. }
exists bs;split;[|exact DbCellFinal].
apply(Ycnn t ws bs bound kinds live root lo hi).
- rewrite FinalG;exact Bs.
- rewrite FinalG;exact Backed.
- rewrite FinalG.
rewrite(Yap(strlit "ws")_ world_state_unchanged_by_tables(YcQa,post)(proj1 MapPost)ltac:(vm_compute;reflexivity)_ _ Finish);exact Where.
- rewrite FinalMem;exact Stored.
- exact Older.
- unfold Yj0;rewrite FinalMem;exact FinalForest.
- intros node Live;destruct(Sep node Live)as[Prev|Next];[now left|right;lia].
- exact In.
- exact Cap.
Qed.
End QaX6.
Module QaX7.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWY QaVk Qgu Qac Qae Qad QQ QN QT QU Qc8 QJ Qaz QaY QaWa QUo Qw4 Qdk QY QaX6 Qas QaWV QyZ QaX4.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Theorem Ycnr {F}(s t:state 64 F) (hp db descriptors:word 64)n lo hi:mapped s ->Y7 s ->Yn s hp ->w2n hp<=w2n Yy ->hi<=w2n hp ->w2n descriptors+16*n<=w2n hp ->Ya s(strlit "nodedb")db ->Yqw s db descriptors n lo hi ->evaluate(discard "state_init"YFD,s)=(None,t) ->exists en last hash root,reached(discard "state_init"YFD)s witness_root_body en/\ code en=Yi/\Ya en(strlit "db")db/\Ya en(strlit "root_hash")hash/\ Yqw en db descriptors n lo hi/\ evaluate(witness_root_body,en)=(Some(panSem.Return root),last) /\ exists bs,Ysd t hp bs lo hi/\memory t hp=panSem.Word db.
Proof.
intros M(base&fp&sp&Arena&Ord)Hp Top Hi Descs Db Owner Run.
assert(base=hp)by(pose proof(proj1 Arena)as H;rewrite Hp in H;now injection H).
subst base.
destruct(YbM _ _ _ _ _ Run Logic.I)as(args&pc&ls&rt&val&u&Args&Look&Call&_& ->).
pose proof Args as ActualArgs.
cbn[YFD extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "nodedb")))with(FLOOKUP(locals s)(strlit "nodedb"))in Args.
change(eval s(Var Local(strlit "codedb")))with(FLOOKUP(locals s)(strlit "codedb"))in Args.
rewrite Db in Args;cbn[option.OPTION_BIND]in Args.
destruct(eval s(Ykf(strlit "parent")32))as[h|]eqn:H in Args;[|discriminate Args].
destruct(Yhi _ _ _ H)as(hash& ->).
destruct(FLOOKUP(locals s)(strlit "codedb"))as[c|]eqn:C in Args;[|discriminate Args].
injection Args as<-.
pose proof Look as EntryLook.
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YcmP entry u hp db hash descriptors n lo hi val M Hp Top Descs eq_refl eq_refl Owner Call)as(en&last&root&post&closed&At&D&Hash&Owned&Decode&_).
assert(First:reached(discard "state_init"YFD)s(Yh guestFn_state_init)entry).
{ eapply reached_child;[apply reached_root|eapply called_run].
exists[ValWord db;ValWord hash;c];split.
- exact ActualArgs.
- split;[exact EntryLook|exact(Ykw _ _ _ _ Run)]. }
assert(Visit:reached(discard "state_init"YFD)s witness_root_body en)by(exact(reached_trans _ _ _ _ _ _ First At)).
exists en,last,hash,root.
split;[exact Visit|split;[exact(proj1(path_mapped _ _ _ _ M Visit))|]].
split;[exact D|split;[exact Hash|split;[exact Owned|split;[exact Decode|]]]].
destruct(Ycnq entry u hp fp sp db hash descriptors n lo hi val M Arena Ord Owner Descs Hi eq_refl eq_refl Call)as(bs&Forest&Pointer).
exists bs;exact(conj Forest Pointer).
Qed.
End QaX7.
Module QaX8.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QaVk QaVl QaS Qae.
Open Scope N_scope.
Definition Ycns {F}(s:state 64 F) (floor db arr:word 64)(low count lo hi:N):Prop:=forall t:state 64 F,YaK(w2n floor)(globals t) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,low<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->Yqw t db arr count lo hi.
Theorem Ycnt {F}(s:state 64 F)floor db arr low count lo hi:Yn s floor ->low<=w2n db -> (0<count ->low<=w2n arr) ->w2n arr+16*count<=w2n floor ->Yqw s db arr count lo hi ->Ycns s floor db arr low count lo hi.
Proof.
intros Heap TableBase RowsBase RowsEnd Owner t Allocated Dom Endian Keep.
pose proof(Yck6 s db arr count lo hi Owner)as(_&Rows).
refine(Yck9 s t db arr count lo hi floor Owner Heap Allocated Dom Endian _ _).
- intros a Above Below;apply Keep;lia.
- destruct(N.eq_dec count 0)as[->|Positive];[intros i Below;lia|].
apply(YckA s t arr floor count lo hi RowsEnd Rows).
specialize(RowsBase ltac:(lia));intros a Above Below;apply Keep;lia.
Qed.
Theorem Ycnu {F}(s t:state 64 F)floor db arr low count lo hi:Ycns s floor db arr low count lo hi ->memaddrs t=memaddrs s ->be t=be s -> (forall a,low<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->Ycns t floor db arr low count lo hi.
Proof.
intros Registry Dom Byte Keep u Alloc EqDom EqByte Words.
refine(Registry u Alloc(eq_trans EqDom Dom)(eq_trans EqByte Byte)_).
intros a Low High;rewrite Words,Keep by assumption;reflexivity.
Qed.
End QaX8.
Module QaX9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QnX QF3 QaVk QaX8 Qas Qad QaS Qae QQ QN QT Qaz Qak QaY Qgu.
Open Scope N_scope.
Lemma Ycnv {F}(s t:state 64 F)hp ret:mapped s ->Y7 s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->YaK(w2n hp)(globals t) /\memaddrs t=memaddrs s/\be t=be s/\ forall a,sourceBase<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Map Arena Heap Limit Run.
assert(Allocated:YaK(w2n hp)(globals s)).
{ exists hp;split;[exact Heap|lia]. }
destruct(YcQz s t(w2n hp)ret Map Arena Allocated Run)as(_&Backed).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Keep:forall a,sourceBase<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low Fit;refine(YcQn s t a ret Map Arena Low _ Run).
exists hp;split;[exact Heap|lia]. }
exact(conj Backed(conj Domain(conj Byte Keep))).
Qed.
Local Opaque evaluate Yi.
Theorem Ycnw {F}(s t:state 64 F)hp db arr low n lo hi:mapped s ->Y7 s ->Yn s hp ->w2n hp<=w2n Yy ->sourceBase<=low ->low<=w2n db ->(0<n ->low<=w2n arr) ->w2n arr+16*n<=w2n hp ->Yqw s db arr n lo hi ->evaluate(discard "state_init"YFD,s)=(None,t) ->Yqw t db arr n lo hi/\Ycns t hp db arr low n lo hi.
Proof.
intros Map Arena Heap Limit Base DbLow RowsLow RowsEnd Owner Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(args&body&ls&sh&ret&u&Args&Lookup&Call&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock s))in Call.
destruct(Ycnv entry u hp ret Map Arena Heap Limit Call)as(Backed&Domain&Byte&Keep).
pose proof(Ycnt s hp db arr low n lo hi Heap DbLow RowsLow RowsEnd Owner)as Registry.
assert(Scoped:forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory s a)by(intros a Above Below;apply Keep;lia).
change(Yqw u db arr n lo hi/\Ycns u hp db arr low n lo hi).
exact(conj(Registry u Backed Domain Byte Scoped) (Ycnu s u hp db arr low n lo hi Registry Domain Byte Scoped)).
Qed.
End QaX9.
Module QaXA.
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
Import QaWF QaVk QaWG QaX7 QaX9 QaX8 QgX QaWC QaW9 Qbg Qgu QaNK QaNL QaND QaVT Qae Qad QQ QN QT QU Qbc Qaa QZ Qw4 QJ QaY QaWV QaX4.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma witness_workspace_frontier {F}(s:state 64 F)low st pad out:Yse s low st pad out ->exists hp,Yn s hp/\sourceBase<=w2n hp<=w2n Yy/\low<=w2n hp/\w2n hp mod 8=0.
Proof.
intros((hp&fp&sp& (Hp&_) &Base&_&_&_&_&Al&_) & (q&Q&Floor&Top) &_).
rewrite Hp in Q;injection Q as<-.
apply aligned_iff in Al.
exists hp;exact(conj Hp(conj(conj Base Top)(conj Floor Al))).
Qed.
Theorem Ycnx {F}(s u:state 64 F) (si descriptors st pad out:word 64)n m lo hi high p:mapped s ->Yse s high st pad out ->Ya s(strlit "si")si ->Yj s si 40=panSem.Word descriptors ->Yj s si 48=panSem.Word(n2w n) ->Yj s si 64=panSem.Word(n2w m) ->n<1073741824 ->m<1073741824 ->YGk s descriptors n lo hi ->sourceBase<=w2n si ->hi<=high ->w2n descriptors+16*n<=high -> (0<n ->w2n si+96<=w2n descriptors) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->reached(YcQH(strlit "nodedb"))s p u ->Yd7 p=true ->exists tab z finish en last hash root,evaluate(discard "state_init"YFD,z)=(None,finish) /\ reached YcR0 finish p u/\code finish=Yi/\ reached(discard "state_init"YFD)z(Yh guestFn_decode_witness_to_mpt)en/\ code en=Yi/\Ya en(strlit "db")tab/\Ya en(strlit "root_hash")hash/\ Yqw en tab descriptors n lo hi/\ evaluate(Yh guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return root),last) /\ exists ws bs,Ysd finish ws bs lo hi/\memory finish ws=panSem.Word tab/\ Yqw finish tab descriptors n lo hi/\ w2n descriptors+16*n<=w2n ws/\ sourceBase<=w2n tab/\(0<n ->sourceBase<=w2n descriptors) /\ Ycns finish ws tab descriptors(w2n si)n lo hi.
Proof.
intros M W Si Ptr N Code SmallN SmallM Rows InputBase Hi Extent Older As Ap St Pad Out Size At Marker.
destruct(witness_workspace_frontier _ _ _ _ _ W)as(tab&Tab&TabRange&High&Al).
pose proof(proj2(proj2 W))as Scratch;destruct Scratch as(StG&PadG&OutG).
rewrite database_bindings_shape in At.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Marker At)as(pc&ls&rt&val&t&Entry&Run&R1).
destruct(YclB s t si descriptors tab st pad out 40 n lo hi pc ls rt val M Si Ptr N SmallN ltac:(lia)Rows Tab TabRange Al StG PadG OutG As Ap ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Entry Run)as(-> &Owner).
lazymatch type of R1 with reached _ ?v _ _=>set(b:=v)in*end.
destruct(YcQU s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt(ValWord tab)M W Si N SmallN As Ap St Pad Out Entry Run)as(Mb&Wb&Frame&Locals).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Locals by discriminate;exact Si).
assert(Count:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Frame;[exact Code| |];rewrite Yo by(pose proof(w2n_lt tab);lia);lia. }
destruct(witness_workspace_frontier _ _ _ _ _ Wb)as(codebase&Base&CodeRange&CodeHigh&CodeAlign).
pose proof(proj2(proj2 Wb))as ScratchB;destruct ScratchB as(StB&PadB&OutB).
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Marker R1)as(pc2&ls2&rt2&codevalue&t2&Entry2&Run2&R2).
pose proof(YclC b t2 si tab descriptors codebase st pad out n m lo hi pc2 ls2 rt2 codevalue Mb Sib Base CodeRange CodeAlign Count SmallM StB PadB OutB As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Owner Entry2 Run2)as Owner2.
lazymatch type of R2 with reached _ ?v _ _=>set(z:=v)in*end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run2 Mb).
pose proof(YcQT b t2 high st pad out _ pc2 ls2 rt2 codevalue(strlit "codedb")Mb Wb Entry2 Run2)as Wz.
destruct(witness_workspace_frontier _ _ _ _ _ Wz)as(hp&Hp&HpRange&HpHigh&_).
assert(DbZ:Ya z(strlit "nodedb")tab).
{ apply Yat;[discriminate|].
unfold Ya;change(FLOOKUP(locals b)(strlit "nodedb")=Some(ValWord tab)).
apply YaT. }
rewrite state_setup_shape in R2.
destruct(Yckw(discard "state_init"YFD)YcR0 z p u eq_refl(proj1 Mz)eq_refl R2 Marker)as(finish&Init&Rest).
destruct(Ycnr z finish hp tab descriptors n lo hi Mz(proj1 Wz)Hp(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(en&last&hash&root&Visit&C&Db&Hash&Owned&Decode&bs&Forest&Pointer).
exists tab,z,finish,en,last,hash,root.
split;[exact Init|split;[exact Rest|split]].
- exact(proj1(YI _ _ _ _ Init Mz)).
- split;[exact Visit|split;[exact C|split;[exact Db|split;[exact Hash|split;[exact Owned|split;[exact Decode|]]]]]].
assert(DbLow:sourceBase<=w2n tab)by exact(proj1 TabRange).
assert(RowsLow:0<n ->sourceBase<=w2n descriptors)by(intro Positive;specialize(Older Positive);lia).
assert(RowsFit:w2n descriptors+16*n<=w2n hp)by lia.
assert(SiTab:w2n si<=w2n tab)by lia.
assert(SiRows:0<n ->w2n si<=w2n descriptors)by(intro Positive;specialize(Older Positive);lia).
destruct(Ycnw z finish hp tab descriptors(w2n si)n lo hi Mz(proj1 Wz)Hp(proj2 HpRange)InputBase SiTab SiRows RowsFit Owner2 Init)as(Registry&Protect).
exists hp,bs;exact(conj Forest(conj Pointer(conj Registry(conj RowsFit(conj DbLow(conj RowsLow Protect)))))).
Qed.
End QaXA.
Module QaXB.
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
Import QN QT QU Qaa QaN QJ QQ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qah Qbo QaS.
Local Opaque guestAst evaluate_decls.
Import Qan QaVD QaVK Qbg QdV QaVp QaVt QaVs QaWB QaWC QaWD Qa8 QaNK QaVm QaXA QaVk QaX8 QaWV QaX4.
Theorem Ycny input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB u ->exists si pl fin key,Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n si+96<=w2n pl/\FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YaK(w2n fin)(globals u) /\Yche u pl fin/\ (exists lo ws bs,sourceBase<=lo/\Ysd u ws bs lo(w2n si) /\ exists tab arr count,memory u ws=panSem.Word tab/\Yqw u tab arr count lo(w2n si) /\ w2n arr+16*count<=w2n ws/\sourceBase<=w2n tab/\(0<count ->sourceBase<=w2n arr) /\ Ycns u ws tab arr(w2n si)count lo(w2n si) /\ (forall digits,Yn(YcG start)digits ->w2n digits+640<=w2n si) /\ (forall hash,FLOOKUP(globals(YcG start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si)).
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd7 YeB=true)by reflexivity.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yci3 HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(YckO input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(YckQ b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yse v(w2n fin)Yc2 Yc1 out)by(unfold Yse;change(Yse b(w2n fin)Yc2 Yc1 out);unfold Yse;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YckS v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycl4 h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yo by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yo by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
pose proof(YckE b db si arr fin count lo ltac:(lia)Extent Slots Rows)as(Small&RowPtr&RowCount&RowData&RowOrder).
destruct(Ycnx db u si arr Yc2 Yc1 out count m lo(w2n si) (w2n fin)YeB Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)as(tab&z0&finish&en&last0&hash&decoded&_&Route&Code&_&_&_&_&_&_&ws&bs&Forest&Pointer&Registry&RegistryRange&RegistryLow&RowsLow&Protect).
pose proof(Ycl7 finish u Code Route)as Equal;subst finish.
destruct(Ycl5 db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycl6 z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycl7 last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,key;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[exact Gap|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Fl|]]]]].
split.
- apply(Ychf b u pl fin fin Desc(N.le_refl _));intros;apply Keep;lia.
- exists lo,ws,bs;split;[exact Lo|split;[exact Forest|]].
exists tab,arr,count.
assert(HashFit:forall hash,FLOOKUP(globals(YcG start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si).
{ intros YGq Binding.
change(FLOOKUP(globals(YcG(set_clock k s0)))(strlit "mpt_hash_scratch")=Some(ValWord YGq))in Binding.
rewrite OutStart in Binding;injection Binding as<-;exact OutRoom. }
exact(conj Pointer(conj Registry(conj RegistryRange(conj RegistryLow(conj RowsLow(conj Protect(conj DigitFit HashFit))))))).
Qed.
Theorem Ycnz input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB u ->exists si pl fin key,Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n si+96<=w2n pl/\FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YaK(w2n fin)(globals u) /\Yche u pl fin/\ (exists lo ws bs,sourceBase<=lo/\Ysd u ws bs lo(w2n si)).
Proof.
intros D start At.
destruct(Ycny input ctxt s0 k u D At)as(si&pl&fin&key&Si&Pl&Obj&Span&Key&Front&Room&Alloc&Desc&lo&ws&bs&Base&Forest&Registry).
exists si,pl,fin,key;repeat first[assumption|split].
exists lo,ws,bs;exact(conj Base Forest).
Qed.
Import Qfh.
Definition Yco0 {F}(s:state 64 F)pl hp:=w2n pl+136<=w2n hp/\exists arr n,memory s(pl+n2w 32)%w=Word arr/\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\ (0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp/\Ycfb s arr hp n.
Theorem Yco1 input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB u ->exists si pl fin key,Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n si+96<=w2n pl/\FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YaK(w2n fin)(globals u) /\Yco0 u pl fin.
Proof.
intros D start At.
destruct(Ycnz input ctxt s0 k u D At)as(si&pl&fin&key&Si&Pl&Obj&Span&Key&Front&Room&Alloc&Desc&_).
destruct Desc as(Size&arr&n&Pa&Nu&N&Order&Fit& [Raw Bounds]).
exists si,pl,fin,key;repeat first[assumption|split];exists arr,n;repeat first[assumption|split].
Qed.
End QaXB.
Module QaXC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX QZ Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdM QfC QaP QaZ QU QbB.
Import asm.
Import Qw4 Qc8.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t QdM Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHy Qc4 QaHz QaI1 QaI2 QaI8 QaHp QaHl QaHn QaHw QaIC QaI5 QaI7 QaI0 QaIB QaID QaIE QaIF QaIG QaIH QaII QaHq QaIK QaIL QaIN QaIM QaIO QaIR Q3n QaGW QaGX QaGY.
Import QaIT QaIU QaGZ QaIS QaIV QaIW QaIX QaIY QaIZ QaGo QaIa QaGk QaIb QaIc QaIM QaIe QaIf QaIg QaIh QaIi QaIj QaIN QaIk QaID QaIl QaIm QaIn QaIJ QaII QaIo QaIH QgJ Qc8 QZ QbB.
Definition Yco2:exp 64:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "ntx")).
Definition Yco3:prog 64:=If(Cmp Equal(panLang.Load One Yc7q)(panLang.Const(n2w 0))) (Raise(strlit "BlockErr")(panLang.Const(n2w 4)))panLang.Skip.
Definition Yco4:prog 64:=Seq Yco3(Assign Local(strlit "i")(Op Add[Var Local(strlit "i");panLang.Const(n2w 1)])).
Definition Y5G:prog 64:=While Yco2 Yco4.
Definition Yco5 {F}(s:state 64 F)arr n:=forall j,j<n ->exists w,memory s(Ypl arr j)=Word w/\ w<>n2w 0.
Lemma Yco6 {F}(s:state 64 F)i n:i<=n ->n<9223372036854775808 ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "ntx")(n2w n) ->eval s Yco2=Some(ValWord(if i<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I K;cbn[Yco2 eval];rewrite I,K;cbn[word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N i)(Z.of_N n)),(N.ltb_spec i n);lia||reflexivity.
Qed.
Lemma Yco7 {F}(s t:state 64 F)arr i:Ya s(strlit "txs")arr ->Ya s(strlit "i")(n2w i) ->evaluate(Yco4,s)=(None,t) ->exists w,memory s(Ypl arr i)=Word w/\w<>n2w 0/\t=set_var(strlit "i")(ValWord(n2w(i+1)))s.
Proof.
intros A I E;destruct(Ya1 _ _ _ _ E)as(u&Check&Inc).
unfold Yco3 in Check;rewrite evaluate_eqn in Check;cbn[evaluate_body]in Check.
assert(U:forall e:exp 64,eval s(Cmp Equal e(panLang.Const(n2w 0)))=match eval s e with Some(Val(Word w))=>Some(ValWord(if bool_decide(w=n2w 0)then n2w 1 else n2w 0))|_=>None end).
{ intro e;cbn[eval];destruct(eval s e)as[[[w]| |]|];reflexivity. }
rewrite U in Check.
destruct(eval s(panLang.Load One Yc7q))as[v|]eqn:R;[|discriminate Check].
destruct(Yhi _ _ _ R)as(w& ->);cbn[ValWord word_cmp]in Check.
destruct(bool_decide(w=n2w 0))eqn:Z.
- change(evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 4)),s)=(None,u))in Check;rewrite evaluate_eqn in Check;cbn[evaluate_body eval]in Check;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));repeat match type of Check with context[if ?b then _ else _]=>destruct b eqn:? end;discriminate Check.
- change(evaluate(panLang.Skip,s)=(None,u))in Check;rewrite evaluate_eqn in Check;injection Check as<-.
exists w;split;[exact(Ym0 _ _ _ _(Yc7x s arr i A I)R)|split;[intro Eq;subst w;discriminate Z|]].
destruct(YcZ _ _ _ _ Inc)as(val&Read& ->);cbn[eval extra.OPT_MMAP]in Read;rewrite I in Read;injection Read as<-;rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Theorem Yco8 {F}(s t:state 64 F)arr n:n<9223372036854775808 ->Ya s(strlit "txs")arr ->Ya s(strlit "ntx")(n2w n) ->Ya s(strlit "i")(n2w 0) ->evaluate(Y5G,s)=(None,t) ->Yco5 t arr n/\memory t=memory s.
Proof.
intros Cap;assert(All:forall fuel st i,clock st=fuel ->i<=n ->Ya st(strlit "txs")arr ->Ya st(strlit "ntx")(n2w n) ->Ya st(strlit "i")(n2w i) ->Yco5 st arr i ->evaluate(Y5G,st)=(None,t) ->Yco5 t arr n/\memory t=memory st).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i<- Le A K I Prior E.
unfold Y5G in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yco6 st i n Le Cap I K)in E.
destruct(N.ltb_spec i n)as[Less|Done].
- cbn[ValWord bool_decide]in E;destruct(clock st=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yco4,dec_clock st))as[[o|]u]eqn:Row;[pose proof(YfQ Yco4 eq_refl _ _ _ Row)as Fw;destruct o;try contradiction;discriminate E|].
destruct(Yco7(dec_clock st)u arr i A I Row)as(w&Cell&Nz& ->).
set(next:=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock st))in*.
apply(IH(clock next)ltac:(change(clock st-1<clock st);lia)next(i+1)eq_refl ltac:(lia)).
+unfold Ya,next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
+unfold Ya,next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
+reflexivity.
+intros j J;destruct(N.eq_dec j i)as[->|Ne];[exists w;auto|exact(Prior j ltac:(lia))].
+exact E.
- assert(i=n)by lia;subst i;injection E as<-;auto. }
intros A K I E;exact(All(clock s)s 0 eq_refl(N.le_0_l _)A K I ltac:(intros j J;lia)E).
Qed.
End QaXC.
Module QaXD.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo QgJ QaXC QhJ Qfh.
Theorem Yco9 {F}(before after:state 64 F)arr h next n:Ycfb before arr h n ->Yco5 after arr n ->w2n h<=w2n next ->w2n arr+16*n<=w2n next -> (forall j,j<n ->memory after(arr+n2w(16*j))%w=memory before(arr+n2w(16*j))%w/\memory after(Ypl arr j)=memory before(Ypl arr j)) ->Yod after arr next n.
Proof.
intros Raw Positive Grow Room Words j J;destruct(Raw j J)as(ptr&len&P&L&V);destruct(Positive j J)as(w&Cell&Nz);destruct(Words j J)as(Pj&Lj).
rewrite Lj,L in Cell;injection Cell as<-;exists ptr,len;rewrite Pj,Lj;exact(conj P(conj L(conj(Ycfd h next ptr len Grow V)Nz))).
Qed.
End QaXD.
Module Qgb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qa8 Qaj QY Qgj QaX.
Import SourceSemantics.
Import QaT Qbo.
Local Opaque guestAst Yi.
Example block_pointer_after_init:forallb(Qag.entry_ok(strlit "bs")Ydu)(functions guestAst)=true/\keeps_key(strlit "bs")Ydu YeB=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qgo QaO QcY Qgj Qab Qaj.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaXC QU Qc8 QZ.
Definition YcoA:=Seq panLang.Skip(Dec(strlit "txs")One(panLang.Load One(increment(strlit "pl")(n2w 32))) (Dec(strlit "ntx")One(panLang.Load One(increment(strlit "pl")(n2w 40))) (Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Y5G(Seq panLang.Skip Yyb))))).
Example checked_header_scan_shape:YeB=YcoA.
Proof. reflexivity. Qed.
Lemma YcoB {F} p q(s sys:state 64 F):YII(Seq p q)=false ->excludes_site YII(fun _=>false)p=true ->code s=Yi ->reached(Seq p q)s system_body sys ->exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t/\reached q t system_body sys.
Proof.
intros Off Ex C Visit;destruct(Ya4 _ _ _ _ Visit)as[(Eq&_)|(r&st&Edge&Sub)].
{ assert(Bad:YII system_body=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(YaS YII(fun _=>false)ltac:(vm_compute;reflexivity)_ _ _ _ C Ex Sub);discriminate|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma YcoC {F} k e p(s sys:state 64 F):YII(Dec k One e p)=false ->reached(Dec k One e p)s system_body sys ->exists v,eval s e=Some v/\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)system_body sys.
Proof.
intros Off Path;destruct(Ya4 _ _ _ _ Path)as[(Eq&_)|(r&st&Edge&Sub)].
{ assert(Bad:YII system_body=true)by reflexivity;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem YcoD {F}(s sys:state 64 F)pl arr n:code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<9223372036854775808 ->reached YeB s system_body sys ->exists h,reached YeB s Yyb h/\reached Yyb h system_body sys/\Yco5 h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold YcoA in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(YcoB a b st sys eq_refl eq_refl C Path)as(s1&Skip&R1&P1)end;rewrite evaluate_eqn in Skip;injection Skip as<-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YcoC k e b st sys eq_refl P1)as(v&Read&R2&P2)end.
destruct(Yhi _ _ _ Read)as(w& ->);pose proof(Ym0 _ _ _ _(Ybh _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YcoC k e b st sys eq_refl P2)as(v&ReadN&R3&P3)end.
destruct(Yhi _ _ _ ReadN)as(w& ->);pose proof(Ym0 _ _ _ _(Ybh _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YcoC k e b st sys eq_refl P3)as(v& [= <-] &R4&P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in*end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(YcoB a b st sys eq_refl eq_refl C P4)as(mid&Scan&R5&Suffix)end.
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(Yco8 entry mid arr n Cap T Nn I Scan)as(Pos&Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(YcoB a b st sys eq_refl eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)Suffix)as(h&Final&R6&End)end;rewrite evaluate_eqn in Final;injection Final as<-.
exists mid;split;[rewrite checked_header_scan_shape;unfold YcoA;eapply reached_trans;[exact R1|];eapply reached_trans;[exact R2|];eapply reached_trans;[exact R3|];eapply reached_trans;[exact R4|];eapply reached_trans;[exact R5|exact R6]|].
pose proof(Ygj _(@YhD F)Y5G eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybf(strlit "si")Y5G eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qgb.
Module Qip.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qbg QY QaV Qgj QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcG Qgo QaV Qbg Qff QgU QhG Qfh Qan QaXB QaVD QaXD Qgb.
Theorem YcoE input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->exists h hdr si pl arr n,reached QG.entry_call start Yyb h/\ reached Yyb h(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn h hdr/\w2n hdr<=w2n Yy/\Ycz h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\w2n YG<=w2n pl/\w2n pl+48<=w2n hdr/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\ (0<n ->w2n YG<=w2n arr/\YxY start hdr arr) /\w2n arr+16*n<=w2n hdr/\Yod h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc3 Yd7 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcTH input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Yco1 input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room& (hp&Hp&Floor&_) &Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
unfold Yn in H;rewrite H in Hp;injection Hp as<-.
destruct(YcoD st sys pl arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
exists h,hdr,si,pl,arr,n;split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]]]].
split;[apply(Yqe st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia].
- split;[lia|apply(Yco9 st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qip.
Module QaXE.
Import QaW Qai Qh4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcG Qec QgU QhG Qfh Qan QiB QiC.
Theorem YcoF input ctxt s0 k en fin hdr si pl arr n ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygh en ->Yn en hdr ->w2n hdr<=w2n Yy ->Ycz en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YxY start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yod en arr hdr n ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Ygh,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->exists u last,reached Ygh en YLi u/\evaluate(YLi,u)=(Some(panSem.Return ret),last) /\ YaK(w2n hdr)(globals u) /\Ycz u hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
destruct(YcgI input ctxt s0 k en fin hdr si pl arr n ret lower D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time)as(b&end_&wd&To&Phase&W&Low&Fit&Floor&Tab).
pose proof(YaP _ _ _ _ To)as Cut;rewrite Run,Phase in Cut;cbn[snd]in Cut.
destruct(YcgL input ctxt s0 k b end_ hdr wd ret lower D(reached_trans _ _ _ _ _ _ Site To)Floor W Low ltac:(pose proof(w2n_lt Yy);lia)Tab Prior Saved Phase ltac:(lia))as(u&last&Next&End&Credit&Final).
exists u,last;split;[exact(reached_trans _ _ _ _ _ _ To Next)|auto].
Qed.
End QaXE.
Module QaXF.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo QlJ Qlq QG Qke.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import QtB QlJ QaSl QCm QCa.
Definition YcoG(p:prog 64):=match p with|Seq(panLang.Call(Some(None,None))f _)_=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Example early_hash_suffix_exclusion:forallb(YaG YcoG YKB)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcoH {F} a b(s u:state 64 F):code s=Yi ->YcoG(Seq a b)=false ->excludes_site YcoG YKB a=true ->reached(Seq a b)s after_request_encoding u ->exists t,evaluate(a,s)=(None,t) /\reached b t after_request_encoding u.
Proof.
intros C NotHere Clean Path;destruct(Ya4 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)].
{ rewrite Eq in NotHere;discriminate NotHere. }
inversion Edge;subst;[pose proof(YaS _ _ early_hash_suffix_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem YcoI {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s after_request_encoding u ->YK5 u YQQ YTf.
Proof.
intros M Base Path;destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x after_request_encoding u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
destruct(YcoH Ygu _ entry u(proj1 M)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;change(code a=code entry)in Ca.
destruct(YcoH Yne _ a u(eq_trans Ca(proj1 M))eq_refl eq_refl T1)as(b&Sha&T2).
exact(YcdN entry a b M Base Mem Sha _ u T2).
Qed.
End QaXF.
Module QaXG.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qbo Qan QlJ Qcm Qlq QG Qke.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import alignment.
Import QlJ QaSl QaXF Qcm Qan.
Theorem YcoJ {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s after_request_encoding u ->Yb5 u Yc2 Yc1 YG.
Proof.
intros M Base Path;destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x after_request_encoding u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
destruct(YcoH Ygu _ entry u(proj1 M)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;change(code a=code entry)in Ca.
destruct(YcoH Yne _ a u(eq_trans Ca(proj1 M))eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YcoH YnI _ b u(eq_trans Cb(proj1 M))eq_refl eq_refl T2)as(c&Sponge&T3).
exact(Y9K entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End QaXG.
Module QaXH.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo QUL QaST QaSl Qh1 QhY Qec QaN QgU Qav QJ.
Definition YcoK(p:prog 64):=match p with|Seq(Call(Some(None,None))f(RField 0 _::_))_=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Definition YcoL:=map strlit["rh";"bh";"h"].
Example header_hash_spine:forallb(YaG YcoK YccK)(functions guestAst)=true/\ checked_spine YcoK YccK Ygh=true/\ checked_spine YcoK YccK indexed_transactions=true/\ forallb(fun key=>spine_slot YcoK key indexed_transactions)YcoL=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcoM {F}(pre u:state 64 F):mapped pre ->reached indexed_transactions pre after_request_encoding u ->YB0 YcoL pre u.
Proof.
intros M P;destruct header_hash_spine as(Closed&_&Spine&Keys).
pose proof(YV2 YcoK YccK Closed indexed_transactions Spine pre u after_request_encoding(proj1 M)P eq_refl)as Path.
intros key In;apply(Yym _ _ _ _ _ _ Path);rewrite forallb_forall in Keys;exact(Keys key In).
Qed.
End QaXH.
Module QaXI.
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
Import QN QT QU QaD QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qc8 QaY QaIo.
Import QcG Qcm QYn QaN ProtectedGlobal Qa2 QUo Qaz.
Definition header_keccak_args:list(exp 64):=[Ykf(strlit "pl")64;Ykf(strlit "pl")72;loc "bh"].
Definition header_final_keccak:prog 64:=Seq(discard "keccak256" header_keccak_args)(panLang.Return(loc "h")).
Theorem YcoN {F}(s t:state 64 F)hdr dst ret:mapped s ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->FLOOKUP(locals s)(strlit "h")=Some ret/\Ycz t hdr.
Proof.
intros M(St&Pad&As&Ap&Rs&Rp)Dst Low Fit Table E.
destruct(YaE(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u&Hash&End).
pose proof(Yh8 _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(Ykf(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbM _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&rv&z&Args&_).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(Ykf(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(Ykf(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(Yhi s _ _ V)as(w&Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n&Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[exact H|change(Ycz u hdr);apply(Yqe s u hdr hdr Table(N.le_refl _))].
- exact(YbP(strlit "bs")_(@YbL F _ 6) (discard "keccak256" header_keccak_args)eq_refl s u None(proj1 M)Hash).
- exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a Above Before;eapply(Ybmq s u(Ykf(strlit "pl")64)(Ykf(strlit "pl")72)(loc "bh")_ _ dst n a(proj1 M)St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
End QaXI.
Module QaXJ.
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
Import QN QT QU QaD QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSG QCa QCm Qan QaY Qad QaIo QaST QaXI QaSl Qcm QcG Qae.
Theorem YcoO {F}(s t:state 64 F)base hp n rh bh hdr ret:mapped s ->YK5 s YQQ YTf ->Yb5 s Yc2 Yc1 YG ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->Yccm s base n(w2n hp) ->Ycz s hdr ->evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->FLOOKUP(locals s)(strlit "h")=Some ret/\Ycz t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Table E.
destruct(YaE(discard "compute_requests_hash" header_request_args)header_final_keccak _ _ _ eq_refl E)as(u&Hash&End).
destruct(Ycds s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Table Hash)as(G&Tu).
pose proof(Yh8 _ _ _ _ Hash)as L.
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite L;exact B).
assert(LayoutU:Yb5 u Yc2 Yc1 YG)by(unfold Yb5;rewrite G;exact Layout).
destruct(YcoN u t hdr bh ret(YI _ _ _ _ Hash M)LayoutU Bu Blow Bfit Tu End)as(K&T);rewrite L in K;auto.
Qed.
End QaXJ.
Module QaXK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qke Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qae Qad.
Import alignment.
Import QaS QoF Qfm.
Import QhY QaNv QaN Qhp Qec Qac QgU Qis Qh1.
Definition YcoP(which:bool):=if which then strlit "rh" else strlit "bh".
Definition YcoQ which(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=YcoP which/\ f=strlit "alloc")|_=>false end.
Definition YcoR which:=match prefix_target(YcoQ which) []byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition YcoS which:=DecCall(YcoP which)One(strlit "alloc")[panLang.Const(n2w 32)](YcoR which).
Example digest_steps which:prefix_target(YcoQ which) []byte_tail=Some(YcoS which) /\ prefix_target YccH[YcoP which] (YcoR which)=Some indexed_transactions/\ forallb(YaG(YcoQ which)writer_family)(functions guestAst)=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Theorem YcoT {F} which(s t:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(Ygh,s)=(Some(panSem.Return ret),t) ->exists pre last dst,reached Ygh s indexed_transactions pre/\ evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(YcoP which)dst/\ w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run;destruct(digest_steps which)as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb8x _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Ygh s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaK(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(YnV Ygh s(w2n hdr) (proj1 M)_(YcoQ which)Closed Marks Pure _ _ entry At ltac:(destruct which;reflexivity)).
- intros q y args Visit Here;pose proof(YaS _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcU0 s entry z Ygh(YcoP which) (YcoR which)32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&_&Room&Limit&Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre&last&Next&Slots&End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity.
Qed.
Theorem YcoU {F} which(s t pre:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(Ygh,s)=(Some(panSem.Return ret),t) ->reached Ygh s indexed_transactions pre ->exists dst,Ya pre(YcoP which)dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M Hp Cap E Site.
destruct(YcoT which s t hdr ret M Hp Cap E)as(p&last&dst&At&Tail&Facts).
assert(U:p=pre)by(eapply(YccJ YccH YccK(proj1 header_trie_single_site)Ygh s p pre indexed_transactions(proj2 header_trie_single_site)(proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End QaXK.
Module QaXL.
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
Import Qaj QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU QcG Qec Qac Qaj Qij Qhp Qic QhY Qit Qh1 QhB Qai QUo Qig QaSi QaSe QaSl QaXF QaXG QaXH QaXJ QaXK QgU Qfv QaW QaN.
Theorem YcoV input ctxt s0 k en fin hdr ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygh en ->Yn en hdr ->w2n hdr<=w2n Yy ->Ycz en hdr ->evaluate(Ygh,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->exists pre post,reached Ygh en indexed_transactions pre/\reached indexed_transactions pre Yxx post/\ ((exists u,reached Ygh en after_request_encoding u/\Ycz u hdr) \/ ((eval pre(Ykf(strlit "pl")40)=Some(ValWord(n2w 0)) /\eval post(Ykf(strlit "pl")56)=Some(ValWord(n2w 0))) \/ (YC QG.entry_call start lower/\YB QG.entry_call start lower/\ (forall h,w2n hdr<=w2n h ->YceA start h hdr lower))) ->Ycz fin hdr).
Proof.
intros D start Site Ptr Upper Table Run Clock;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YcUE start en M(Yab _ _ _ D)Site)as Layout.
destruct(YcU9 en fin ret hdr _ _ Me Ptr Upper Table Layout Run)as(p&z&At&Tail&Key&Row).
pose proof(YcUB en p(w2n hdr) (proj1 Me)ltac:(exists hdr;split;[exact Ptr|lia])At)as Floor.
destruct(YcUg p z hdr ret(path_mapped _ _ _ _ Me At)Key Upper Row Floor Tail)as(pre&last&size&Next&End&Actual&Small&Credit&T).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To.
destruct(YccL en fin pre hdr ret Me Ptr Upper Run To)as(dst&Dest&Low&End32).
destruct(Ycda en fin pre hdr ret Me Ptr Upper Run To)as(wd&W&WL&WF).
pose proof(reached_trans _ _ _ _ _ _ Site To)as Pre.
pose proof(YaP _ _ _ _ To)as Ct;rewrite Run,End in Ct;cbn[snd]in Ct.
destruct(YcdW input ctxt s0 k pre last hdr dst wd ret lower D Pre End Credit T Dest Low End32 W ltac:(lia))as(post&A&B&Wpost&Fpost&Empty&Filled).
pose proof(reached_trans _ _ _ _ _ _ Pre A)as Post.
destruct(YceG input ctxt s0 k post last hdr wd ret D Post Fpost Wpost WL ltac:(pose proof(w2n_lt Yy);lia)B)as(b&lastb&Hit&Phase&Fb&Transfer).
pose proof(reached_trans _ _ _ _ _ _ Post Hit)as Bs.
destruct(YceJ b lastb hdr ret(path_mapped _ _ _ _ M Bs)Fb Phase)as(base&hp&n&u&lastu&HitU&U&SmallN&Reqs&Hp&LowBase&Space&Prefix&_&Keep).
pose proof(reached_trans _ _ _ _ _ _ Bs HitU)as Us.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ A Hit)HitU)as PU.
pose proof(YcoM pre u(path_mapped _ _ _ _ M Pre)PU)as Slots.
destruct(YcoU true en fin pre hdr ret Me Ptr Upper Run To)as(rh&R&RL&RF).
destruct(YcoU false en fin pre hdr ret Me Ptr Upper Run To)as(bh&BH&BL&BF).
assert(Ru:Ya u(strlit "rh")rh)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact R).
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact BH).
exists pre,post;split;[exact To|split;[exact A|]];intro Cases.
assert(Tu:Ycz u hdr).
{ destruct Cases as[(v&AtV&Tv)|Cases].
- destruct header_hash_spine as(Closed&Spine&_).
assert(Eq:v=u)by(eapply(YccJ YcoK YccK Closed Ygh en v u after_request_encoding Spine(proj1 Me)eq_refl);[exact AtV|exact(reached_trans _ _ _ _ _ _ To PU)]).
subst v;exact Tv.
- apply Keep;destruct Cases as[(X&Y)|(Prior&Saved&Inputs)].
+exact(proj1(Transfer(Empty X))Y).
+pose proof(Filled Prior Saved(fun h L=>YceB start h hdr lower M(Yab _ _ _ D)L Prior Saved(Inputs h L)))as Tp.
exact(proj2(Transfer Tp)lower ltac:(lia)Prior Saved Inputs). }
destruct(YcoO u lastu base hp n rh bh hdr ret(path_mapped _ _ _ _ M Us) (YcoI start u M(Yab _ _ _ D)Us)(YcoJ start u M(Yab _ _ _ D)Us)Hp(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)RL ltac:(pose proof(w2n_lt Yy);lia)BL ltac:(pose proof(w2n_lt Yy);lia)Prefix Tu U)as(_&Out).
destruct header_hash_spine as(Closed&Spine&_).
pose proof(YV2 YcoK YccK Closed Ygh Spine en u after_request_encoding(proj1 Me) (reached_trans _ _ _ _ _ _ To PU)eq_refl)as Path.
destruct(Ysm _ _ _ _ _ Path _ _ U)as(zf&Same&Data);rewrite Run in Same;injection Same as<-.
unfold Yx in Data;injection Data as Mem G.
apply(Yqe lastu fin hdr hdr Out(N.le_refl _));[rewrite G;reflexivity|rewrite(proj2(YI _ _ _ _ Run Me)),(proj2(YI _ _ _ _ U(path_mapped _ _ _ _ M Us)));reflexivity|intros;rewrite Mem;reflexivity].
Qed.
End QaXL.
Module Qix.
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
Import QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcG Qec Qac QgU QhG Qfh Qan QaXE QaXL QaSl.
Theorem YcoW input ctxt s0 k en fin hdr si pl arr n ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygh en ->Yn en hdr ->w2n hdr<=w2n Yy ->Ycz en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YxY start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yod en arr hdr n ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Ygh,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->Ycz fin hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
destruct(YcoF input ctxt s0 k en fin hdr si pl arr n ret lower D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time)as(b&last&To&Phase&Floor&Tb).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site To)as Bs.
destruct(YceJ b last hdr ret(path_mapped _ _ _ _ M Bs)Floor Phase)as(base&hp&count&u&lastu&Hit&U&Small&Requests&H&Low&Space&Prefix&_&Keep).
destruct(YcoV input ctxt s0 k en fin hdr ret lower D Site Hp Cap Table Run Time)as(pre&post&_&_&Out).
apply Out;left;exists u;split;[exact(reached_trans _ _ _ _ _ _ To Hit)|exact(Keep Tb)].
Qed.
End Qix.
Module Qcr.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav QbH Qke Qaq Qcg.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qcg Qaq QbH Qav Qfa.
Import alignment.
Import QaS QoF Qdn Qfm.
Import Qec Qc4 Qke Qhp.
Theorem YhV {F} p(s t:state 64 F)low ret:code s=Yi ->check_marks[]p=true ->Yg2 p=true ->excludes_site YmN YmT p=true ->YaK low(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaK low(globals t).
Proof.
intros C Marks Pure No Init E.
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaS _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbdQ p s low 0).
{ apply(YbdT p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbdM p s lower(Ylb low)C(Y10 p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YbdJ p s 0(Ylb low)C(Y10 p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Logic.I(N.le_0_l _)Init).
Qed.
Corollary YcoX {F}(s t:state 64 F)low ret:code s=Yi ->YaK low(globals s) ->evaluate(Ygh,s)=(Some(panSem.Return ret),t) ->YaK low(globals t).
Proof. intros C Floor Run;destruct payload_floor_checks as(_&Marks&Pure&No);exact(YhV _ _ _ _ _ C Marks Pure No Floor Run). Qed.
End Qcr.
Module QiI.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QQ Qgj QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcG Qgo QgL Qec Qbo Qac Qak QeS QgU QaJ Qip Qix Qcr.
Theorem YcoY input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->exists h hdr ret fin,reached QG.entry_call start Yyb h/\ let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)in reached QG.entry_call start constructor_tail out/\reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\YaK(w2n hdr)(globals out) /\ (forall lower,lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ycz out hdr).
Proof.
intros D start Root;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcoE input ctxt s0 k sys D Root)as(h&hp&si&pl&arr&n&Site&Path&H&Hi&Table&Si&Obj&PlLo&PlHi&Arr&Count&Bound&Ord&Room&V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygh,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaS _ _(proj1 header_excludes_system)Ygh(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(Ygh,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;exists h,hp,rv,last;assert(At:reached QG.entry_call start Ygh entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]);assert(S:Ya entry(strlit "si")si)by reflexivity;split;[exact Site|];split;[eapply reached_child;[exact Site|exact Edge]|];split;[exact Tail|split;[exact(YcoX entry last(w2n hp)rv(proj1 Mh)ltac:(exists hp;split;[exact H|lia])E)|]];intros lower Cut Prior Saved;pose proof(Yay _ _ _ _ Tail)as Cl;change(clock sys<=clock last)in Cl;exact(YcoW input ctxt s0 k entry last hp si pl arr n rv lower D At H Hi Table S Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved E ltac:(lia))end.
Qed.
End QiI.
Module QVQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX QcB QaV Qc7 QbN QaJ Qa5 QfC QaR.
Definition YcoZ(p:prog 64):=match p with DecCall k _ f _(Seq panLang.Skip(Seq(panLang.Call _ g _)_))=>bool_decide(k=strlit "tx")&&bool_decide(f=strlit "decode_transaction")&&bool_decide(g=strlit "process_transaction")|_=>false end.
Definition Y9Z(p:prog 64):=match p with While _ b=>YcoZ b|_=>false end.
Example transaction_loop_origins:YqB YcoZ Yen/\ YAK Y9Z(Yjr Y9Z)Ymm/\ YeI(Yjr Y9Z)QG.entry_call=[Seq Yen YfA;Yen].
Proof. vm_compute;repeat split;reflexivity. Qed.
Inductive earlier_transactions {F}:state 64 F ->state 64 F ->nat ->Prop:= |Ycoa s:earlier_transactions s s O|next_transaction initial prior s j:earlier_transactions initial prior j ->Yan tx_guard prior=true ->evaluate(YdM,dec_clock prior)=(None,s) ->earlier_transactions initial s(S j).
Theorem Ycob {F}(start s:state 64 F):mapped start ->reached QG.entry_call start Yen s ->exists initial j,reached QG.entry_call start(Seq Yen YfA)initial/\earlier_transactions initial s j.
Proof.
intros M Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct transaction_loop_origins as(_& (Decl&Parents) &Listed).
destruct(Ygd Y9Z(Yjr Y9Z)Ymm Decl Parents QG.entry_call start s Yen(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Listed in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity).
subst s;exists before,O;split;[exact At|constructor].
- inversion Edge;subst.
assert(Eval:evaluate(YdM,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(Yahj _ _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Eval)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(Yay _ _ _ _ At)as Cap.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as(initial&j&First&Prior).
exists initial,(S j);split;[exact First|eapply next_transaction;[exact Prior| |exact Eval]].
unfold Yan;match goal with G:eval before tx_guard=Some _|- _=>rewrite G end.
apply Bool.andb_true_iff;split;apply Bool.negb_true_iff;[unfold bool_decide;destruct(decide _);congruence|apply N.eqb_neq;assumption].
Qed.
End QVQ.
Module QIZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QQ Qac QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX Qmr QaX QbE.
Definition Ycoc(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "process_transaction")|_=>false end.
Example iteration_dispatch_route:unique_route[binding_tail;seq_second;seq_first]Ycoc YdM YLa.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycod {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLa u ->exists iter ls rv last,reached QG.entry_call start YdM iter/\reached YdM iter YLa u/\ QJ.entry_call iter(strlit "decode_transaction")decode_args Ym3 ls One/\ evaluate(Ym3,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\ globals u=globals last/\memory u=memory last/\memaddrs u=memaddrs last/\ FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(YeO _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)as(iter&At&p&cont& [= <-] &Bind&q&mid& [= <-] &Sk&q2&z& [= <-] &Left&_& <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as<-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(YlU[seq_second;seq_first]Ycoc _ _ _ _ _ YLa iter cont iteration_dispatch_route(proj1 Mi)Bind)as(pc&ls&rt&rv&last&Enter&Eval& ->).
destruct Enter as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ym3,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QIZ.
Module QaXM.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaN Qas Qva Qav QG Qke QiY QBE Qsu Qy8 QfT.
Import FrameIterationWork Qa5.
Import QBf Qcj QcH Qb6 Qak.
Definition Ycoe(p:prog 64):=match p with Seq(panLang.Call _ f[])_=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example tx_init_external:forallb(YaG Ycoe YmP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example tx_init_after_entry:forallb(YaG Ycoe YjP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycof {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg3 start ->reached QG.entry_call start Yag u ->Y7 u.
Proof.
intros M B Saved Site;destruct(Ygb _ M B(Ygc _(proj1 M)Saved))as(Standalone&Pairs).
refine(Yld Ycoe start u Yag 0 tx_init_external tx_init_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QaXM.
Module QVe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qaq QcB Qav QbX Qc7 Qdc.
Definition Yv4(p:prog 64):=match p with Seq(panLang.Call _ f[])(Seq(Assign Global k _)_)=>bool_decide(f=strlit "state_fresh_tx") &&bool_decide(k=strlit "bal_index")|_=>false end.
Definition Ycog(f:mlstring):=bool_decide(f=strlit "process_transaction").
Definition Ycoh(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>Ycog f&&negb(bool_decide(p=YLa))|_=>false end.
Example process_entry_origins:forallb(Yrh Yv4 Ycog)(functions guestAst)=true/\ forallb(YaG(Yij Yv4 Ymm)(fun _=>true))(functions guestAst)=true/\ forallb(YaG Ycoh(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;try reflexivity;match goal with|-context[?d(?left= ?right)] =>let P:=constr:(left=right)in destruct(d P);[reflexivity|congruence]end. Qed.
Lemma Ycoi p args:YN p(strlit "process_transaction")args ->Ycoh p=false ->p=YLa/\args=[loc "tx";loc "i"].
Proof.
destruct p;cbn[YN];try contradiction;intros[-> <-]Check;unfold Ycoh,Ycog in Check;change(bool_decide(strlit "process_transaction"=strlit "process_transaction"))with true in Check;rewrite Bool.andb_true_l in Check;apply Bool.negb_false_iff in Check;apply bool_decide_spec in Check;first[discriminate Check|split;[exact Check|injection Check;auto]].
Qed.
Theorem Ycoj {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yag en ->exists u,reached QG.entry_call start YLa u/\child_run YLa u Yag en/\ globals en=globals u/\memory en=memory u/\memaddrs en=memaddrs u/\ FLOOKUP(locals en)(strlit "index")=FLOOKUP(locals u)(strlit "i").
Proof.
intros M Site;destruct process_entry_origins as(Decl&Parents&Calls).
destruct(Ygd Yv4 Ymm Ycog Decl Parents QG.entry_call start en Yag(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaS Ycoh(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(Ycoi p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[exact Edge|repeat split;try reflexivity]].
cbn[extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals u)(strlit "tx"))as[tx|]in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "i"))as[idx|]eqn:Ix in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yag,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
cbn[set_locals locals];rewrite Ix;reflexivity.
Qed.
End QVe.
Module QFW.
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
Import QbX QdB QcZ QU QaR QT Qdc.
Open Scope N_scope.
Lemma Ycok {F} (s:state 64 F)i n:Ya s(strlit "i")i ->Ya s(strlit "ntx")n ->eval s tx_guard=Some(ValWord(if Z.ltb(Zs i) (Zs n)then n2w 1 else n2w 0)).
Proof.
intros I Ntx;unfold tx_guard,loc;cbn[eval];rewrite I,Ntx;cbn[word_cmp ValWord];rewrite word_lt_Zs;destruct(Z.ltb _ _);reflexivity.
Qed.
Theorem Ycol {F} (s t:state 64 F)ds js i n:block_transactions s t ds js ->Ya s(strlit "i")i ->Ya s(strlit "ntx")n ->N.of_nat(List.length ds)=Ye6 n-Ye6 i.
Proof.
intro Trace;revert i;induction Trace;intros i I Ntx;pose proof(Ycok _ _ _ I Ntx)as G;pose proof(signed_index_Z i);pose proof(signed_index_Z n).
- rewrite G in H;destruct(Z.ltb_spec(Zs i) (Zs n));[discriminate H|cbn;lia].
- unfold Yan in H;rewrite G in H;destruct(Z.ltb_spec(Zs i) (Zs n));[|discriminate H].
pose proof(YhZ(strlit "i")YdM 1 eq_refl(dec_clock s)i I)as A.
pose proof(YhZ(strlit "ntx")YdM 0 eq_refl(dec_clock s)n Ntx)as B.
rewrite H0 in A,B;rewrite(proj1 WORD_ADD_0)in B.
specialize(IHTrace _ A B).
assert(Cap:Ye6 n<dimword 64)by(apply N.mod_lt;discriminate).
rewrite(YQT i 1(Ye6 n))in IHTrace by lia.
cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition YHE(n:word 64) := (n*n2w 16+n2w 16)%w.
  End QFW.
Module Qnv.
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
Import QFW QbX Qdb QaN QJ QhS QT QU QN Qdc.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Definition Ycom:exp 64:=Op Add[Panop Mul[loc "ntx";Const(n2w 16)];Const(n2w 16)].
Definition YjE:=match find_binding(strlit "rcs")Yi5 with|Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition Yub:=DecCall(strlit "rcs")One(strlit "alloc") [Ycom]YjE.
Definition Ycon:=Store(Op Add[Var Global(strlit "bo");Const(n2w 24)]) (loc "txs").
Definition Yvo key(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=key)|_=>false end.
Definition index_site:=Dec(strlit "i")One(Const(n2w 0)) (Seq Yen YfA).
Lemma Ycoo {F} (s:state 64 F)vs:extra.OPT_MMAP(eval s) [Ycom]=Some vs ->exists n,Ya s(strlit "ntx")n/\ vs=[ValWord(YHE n)].
Proof.
cbn[extra.OPT_MMAP Ycom eval loc];destruct(FLOOKUP(locals s) (strlit "ntx"))as[[[w]|fs|nm fs]|]eqn:L;try discriminate.
intros[= <-];exists w;split;[exact L|].
change([ValWord((w*n2w 16)+(n2w 16+n2w 0))%w]=[ValWord(YHE w)]).
unfold YHE;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
End Qnv.
Module QoC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QIZ QVe QbX Qba Qnv QaX QbN QdB QaR Qmr QY.
Open Scope N_scope.
Definition Ylu(p:prog 64):=match p with Seq loop _=>Y9Z loop|_=>false end.
Example txn_zero_origin:YqB Ylu index_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ycop {F}(start s:state 64 F):mapped start ->reached QG.entry_call start(Seq Yen YfA)s ->Ya s(strlit "i")(n2w 0).
Proof.
intros M At;destruct(YkQ _ _ _ _ _ txn_zero_origin(proj1 M)At eq_refl)as(x&_&Edge).
unfold index_site in Edge;inversion Edge;subst.
match goal with C:eval _(Const _) =Some _|- _=>injection C as<- end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ycoq {F}(s t:state 64 F)j:earlier_transactions s t j ->Ya s(strlit "i")(n2w 0) ->Ya t(strlit "i")(n2w(N.of_nat j)).
Proof.
intro P;induction P;intro I;[exact I|].
pose proof(YhZ(strlit "i")YdM 1 eq_refl(dec_clock prior)(n2w(N.of_nat j)) (IHP I))as A.
rewrite H0,word_add_n2w in A;rewrite Nat2N.inj_succ;replace(N.succ(N.of_nat j))with(N.of_nat j+1)by lia;exact A.
Qed.
Lemma Ycor {F}(s t:state 64 F)j:earlier_transactions s t j ->memaddrs s=ordinaryDomain ->memaddrs t=ordinaryDomain/\N.of_nat j+Yahl t<=Yahl s.
Proof.
intro P;induction P;intro D;[split;[exact D|lia]|].
destruct(IHP D)as(Dp&Bound);pose proof(Yahm prior s Dp H0)as Step.
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ H0))Dp)|rewrite Nat2N.inj_succ;lia].
Qed.
Lemma Ycos {F}(s t:state 64 F)j:earlier_transactions s t j ->reached Yen s Yen t.
Proof.
intro P;induction P as[st|initial prior finish j Past IH H H0];[apply reached_root|].
unfold Yan in H;destruct(eval prior tx_guard)as[[[w]| | ]|]eqn:E;try discriminate H.
apply andb_true_iff in H as(Nz&Tick);apply negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(W:w<>n2w 0)by(intro Eq;subst;discriminate Nz).
eapply reached_child;[exact IH|eapply while_next_run;[exact E|exact W|exact Tick|exact H0|now left]].
Qed.
Theorem YIB {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yag en ->exists initial head j ls rv last,reached QG.entry_call start(Seq Yen YfA)initial/\reached(Seq Yen YfA)initial Yag en/\earlier_transactions initial head j/\ Yan tx_guard head=true/\ Ya en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=Yahn/\ QJ.entry_call(dec_clock head)(strlit "decode_transaction")decode_args Ym3 ls One/\ evaluate(Ym3,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\ globals en=globals last/\memory en=memory last/\memaddrs en=memaddrs last.
Proof.
intros M Site;destruct(Ycoj start en M Site)as(u&Dispatch&CallEdge&G&Mem&Dom&Index).
destruct(Ycod start u M Dispatch)as(iter&ls&rv&last&At&DispatchPath&Call&Run&G2&Mem2&Dom2&I).
destruct(YkQ _ _ _ _ _(proj1 transaction_loop_origins) (proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycob start head M Loop)as(initial&j&Init&Earlier).
pose proof(Ycoq _ _ _ Earlier(Ycop _ _ M Init))as Ordinal.
destruct(Ycor _ _ _ Earlier(proj2(path_mapped _ _ _ _ M Init)))as(_&Rank).
exists initial,head,j,ls,rv,last;split;[exact Init|split;[|split;[exact Earlier|]]].
{ eapply reached_child;[|exact CallEdge]. eapply reached_trans;[|exact DispatchPath].
eapply reached_child;[|exact Edge]. eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(Ycos _ _ _ Earlier)]. }
assert(Guard:Yan tx_guard head=true).
{ unfold Yan;match goal with E:eval head tx_guard=Some _|- _=>rewrite E end.
apply Bool.andb_true_iff;split;apply Bool.negb_true_iff;[unfold bool_decide;destruct(decide _);congruence|apply N.eqb_neq;assumption]. }
split;[exact Guard|split;[unfold Ya;rewrite Index,I;exact Ordinal|split;[pose proof(Yaho initial);lia|]]].
repeat split;try assumption;congruence.
Qed.
Theorem Ycot {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yag en ->exists initial head j ls rv last,reached QG.entry_call start(Seq Yen YfA)initial/\earlier_transactions initial head j/\ Yan tx_guard head=true/\ Ya en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=Yahn/\ QJ.entry_call(dec_clock head)(strlit "decode_transaction")decode_args Ym3 ls One/\ evaluate(Ym3,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\ globals en=globals last/\memory en=memory last/\memaddrs en=memaddrs last.
Proof.
intros M R;destruct(YIB start en M R)as(initial&head&j&ls&rv&last&At&_&Fields).
exists initial,head,j,ls,rv,last;exact(conj At Fields).
Qed.
End QoC.
Module QaXN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ Qac QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX Qba Qnv QaX QdB QaR QFW.
Open Scope N_scope.
Import QoC Qdt QbE.
Definition Ycou:=spine_route Ylu Yub.
Example array_loop_path:unique_route Ycou Ylu Yub(Seq Yen YfA) /\slot_route(strlit "ntx")Ycou Yub=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ycov {F}(s t:state 64 F)j n:earlier_transactions s t j ->Ya s(strlit "ntx")n ->Ya t(strlit "ntx")n.
Proof.
intro P;induction P;intro Ntx;[exact Ntx|].
pose proof(YhZ(strlit "ntx")YdM 0 eq_refl(dec_clock prior)n(IHP Ntx))as Next.
rewrite H0,(proj1 WORD_ADD_0)in Next;exact Next.
Qed.
Lemma Ycow {F}(start init head:state 64 F)j n:mapped start ->reached QG.entry_call start(Seq Yen YfA)init ->earlier_transactions init head j ->Ya init(strlit "ntx")n ->Yan tx_guard head=true ->N.of_nat j<w2n n.
Proof.
intros M At Prefix Ntx Guard.
destruct(Ycor _ _ _ Prefix(proj2(path_mapped _ _ _ _ M At)))as(_&Rank);pose proof(Yaho init)as Cap;rewrite transaction_capacity_value in Cap.
pose proof(Ycok head _ _(Ycoq _ _ _ Prefix(Ycop _ _ M At)) (Ycov _ _ _ _ Prefix Ntx))as G.
unfold Yan in Guard;rewrite G in Guard;destruct(Z.ltb_spec(Zs(n2w(N.of_nat j):word 64))(Zs n))as[L|L];[|discriminate Guard].
unfold Zs in L;rewrite w2n_n2w,N.mod_small in L by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808 in L;change(dimword 64)with 18446744073709551616 in L.
assert(Small:(9223372036854775808<=?N.of_nat j)=false)by(apply N.leb_gt;lia).
rewrite Small in L;destruct(9223372036854775808<=?w2n n)in L;lia.
Qed.
Theorem Ycox {F}(start init:state 64 F):mapped start ->reached QG.entry_call start(Seq Yen YfA)init ->exists pub,reached QG.entry_call start Yub pub/\ follows_route Ycou Yub pub(Seq Yen YfA)init/\ FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals pub)(strlit "ntx").
Proof.
intros M At;destruct array_loop_path as(Route&Slot).
destruct(YeO _ _ _ _ start init Route(proj1 M)At)as(pub&Site&Steps).
exists pub;split;[exact Site|split;[exact Steps|exact(YmY _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Site))Steps)]].
Qed.
End QaXN.
Module QaXO.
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
Import QhP Qas QT QN QQ Qaz QTx QJ QaN QbX.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qb7 Qad QlM.
Import lemmas.
Lemma allocated_block_frontier {F} (s t:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(YtA,s)=(None,t) ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\ YaH t(Yac hp(n2w 88))fp sp/\YbA(Yac hp(n2w 88))fp sp/\ w2n hp+88<=w2n(Yac hp(n2w 88)).
Proof.
intros M P O E;unfold YtA in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
rewrite(proj1 M)in E;cbn[option.OPTION_BIND]in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
destruct(YAp _ _ _ _(dec_clock s)z hp fp sp _(proj1 M)P O L B)as(-> &Room&Ptr&Ok&_).
split;[cbn[set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exact(YbDH(set_locals(locals s)z) (strlit "bo") (ValWord hp)_ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ptr).
- split;[exact Ok|exact Room].
Qed.
Lemma Ycoy {F} (s t:state 64 F)bo:code s=Yi ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->aligned 3 bo ->w2n bo+88<=dimword 64 ->evaluate(Yqt,s)=(None,t) ->globals t=globals s.
Proof.
intros C Ptr A Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
exact(proj1(Y65 s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity)eq_refl C Look A Room Body)).
Qed.
Import QaR QfC.
Import Parameters SourceSemantics.
End QaXO.
Module QPj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QaM.
Import asm.
Import Qam QaH Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaN Qas Qva Qav QG Qke QiY QBE Qsu Qy8 QfT.
Import FrameIterationWork Qa5.
Import QBf Qcj QcH Qb6 Qae Qb7 Qnv QbX QaXO Qac QaX QbE QFW QaH QaM QU Qam Qa2 QZ Qdc QhP.
Definition Ycoz(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "rcs")&&bool_decide(f=strlit "alloc")|_=>false end.
Definition allocation_route:=[seq_second;seq_second;binding_tail;seq_second].
Example block_array_path:unique_route allocation_route Ycoz Yas Yub.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example output_observer_external:forallb(YaG Yig YmP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_observer_init:forallb(YaG Yig YjP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycp0 {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg3 start ->reached QG.entry_call start Yub u ->exists bo array n top,(exists init,reached QG.entry_call start Yas init/\Yn init bo) /\Ya u(strlit "txs")array/\Ya u(strlit "ntx")n/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ memaddrs u(bo+n2w 24)%w/\Yj u bo 24=panSem.Word array/\ w2n bo+88<=w2n array/\w2n array+w2n(YHE n)<=w2n top/\Yn u top/\w2n top<=w2n Yy.
Proof.
intros M B Saved Site.
destruct(YeO _ _ _ _ start u block_array_path(proj1 M)Site)as(s&Begin&q&a& [= <-] &Ea&q2&b& [= <-] &Eb&q3&c& [= <-] &Ec&q4&d& [= <-] &Ed&_& <-).
destruct(Ygb _ M B(Ygc _(proj1 M)Saved))as(Stand&Pair).
assert(Arenas:Y7 s).
{ refine(Yld Yig start s Yas 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B Stand Pair eq_refl Begin(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo&fp&sp&P&O);pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(YtA,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(Yqt,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo&Pa&Oa&Gap).
assert(G:globals b=globals a)by(apply(Ycoy a b bo(proj1(YI _ _ _ _ Alloc Ms))Bo);[exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))|pose proof(w2n_lt(Yac bo(n2w 88)));lia|exact Clear]).
set(array:=Yac bo(n2w 88))in*.
assert(Pb:YaH b array fp sp)by(unfold YaH;rewrite G;exact Pa).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Clear(YI _ _ _ _ Alloc Ms))).
destruct(YlU[seq_second]Ycoz _ _ _ _ _ Yub b c(proj2(proj2 block_array_path)) (proj1 Mb)Ec)as(pc&ls&rt&val&mid& (vs&Args&L&_) &Run& ->).
destruct(Ycoo b vs Args)as(n&Ntx& ->);set(top:=Yac array(YHE n)).
rewrite(proj1 Mb)in L;destruct(YAp _ _ _ _(dec_clock b)mid array fp sp val(proj1 Mb)Pb Oa L Run)as(-> &Space&Pm&Om&Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Qa2.YbL(strlit "bo")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);change(globals(set_locals ls(dec_clock b)))with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid))in*.
assert(Wrote:evaluate(Ycon,bound)=(None,d))by(inversion Ed;subst;assumption).
assert(V:Ya bound(strlit "txs")array)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbS bound d _(loc "txs")_ array(YdJ bound _ _ 24 Gb)V Wrote)as(D&Value&_).
destruct(Ybl _ _ _ _ Wrote)as(Ld&Gd).
exists bo,array,n,top;split;[exists s;exact(conj Begin(proj1 P))|];split;[unfold Ya;rewrite Ld;exact V|];split;[unfold Ya;rewrite Ld;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ntx|].
split;[rewrite Gd;exact Gb|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Wrote));exact D|split;[exact Value|split;[exact Gap|split;[exact Space|split;[unfold Yn;rewrite Gd;exact(proj1 Pm)|exact(proj1(proj2 Om))]]]]]].
Qed.
End QPj.
Module QhW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad QN QT QQ QJ Qaz Qas QlM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP Qaa Qad QaX.
Import extra.
Import option.
Import asm.
Import QaD QhP QTx Qdx QaGL Qbp QaM QaZ.
Lemma Ycp1 {F} (s t:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(Yaum,s)=(None,t) ->FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\ YaH t(Yac hp(n2w 120))fp sp/\YbA(Yac hp(n2w 120))fp sp/\ w2n hp+120<=w2n(Yac hp(n2w 120)) /\memory t=memory s.
Proof.
intros M P O E;unfold Yaum in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
rewrite(proj1 M)in E;cbn[option.OPTION_BIND]in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
destruct(YAp _ _ _ _(dec_clock s)z hp fp sp _(proj1 M)P O L B)as(-> &Room&Ptr&Ok&Mem).
split;[cbn[set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exact(YbDH(set_locals(locals s)z) (strlit "be") (ValWord hp)_ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ptr).
- split;[exact Ok|split;[exact Room|exact Mem]].
Qed.
Definition environment_stores:=match Yaul with Seq _ q=>q|_=>panLang.Skip end.
Definition Ycp2:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[Var Global(strlit "be");panLang.Const(n2w 120)].
Definition Ycp3(p:prog 64):=forall F(s t:state 64 F)be,mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->evaluate(p,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n be ->memory t a=memory s a.
Lemma Ycp4 off e:off<120 ->Ycp3(panLang.Store(be_address off)e).
Proof. intros K F s t be M B Fit Run;split;[exact(proj2(Ybl _ _ _ _ Run))|].
intros a Low;apply(YsW s t(be_address off)e(be+n2w off)%w(w2n be)M(YbxJ s be off B));[rewrite Yo by lia;lia|exact Run|lia]. Qed.
Lemma Ycp5 p q:Ycp3 p ->Ycp3 q ->Ycp3(Seq p q).
Proof. intros P Q F s t be M B Fit Run;destruct(Ya1 _ _ _ _ Run)as(u&X&Y).
destruct(P F s u be M B Fit X)as(G&W);destruct(Q F u t be(YI _ _ _ _ X M)ltac:(rewrite G;exact B)Fit Y)as(G' &W').
split;[congruence|intros a Low;rewrite W',W by exact Low;reflexivity]. Qed.
Definition Ycp6:=before_mark(YkW "execute_block")environment_stores.
Lemma Ycp7:Ycp3 Ycp6.
Proof. repeat first[apply Ycp5|apply Ycp4;lia|solve[intros F s t be M B Fit E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;auto]]. Qed.
Theorem Ycp8 {F}(s t:state 64 F)be fp sp:mapped s ->YaH s be fp sp ->YbA be fp sp ->evaluate(before_mark(YkW "execute_block")Yox,s)=(None,t) ->forall a,w2n a+8<=w2n be ->memory t a=memory s a.
Proof.
intros M P O Run a Low.
change(evaluate(Seq panLang.Skip(Seq Yaum(Seq Ycp2 Ycp6)),s)=(None,t))in Run.
destruct(Ya1 _ _ _ _ Run)as(i&S&R);rewrite evaluate_eqn in S;injection S as<-.
destruct(Ya1 _ _ _ _ R)as(b&Alloc&Rest).
destruct(Ya1 _ _ _ _ Rest)as(c&Clear&Writes).
destruct(Ycp1 s b be fp sp M P O Alloc)as(B&_&_&Fit&Mem).
assert(Mb:=YI _ _ _ _ Alloc M).
destruct(YbM _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&sh&val&mid&Args&Look&Body&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y65 b mid 120 be pc ls sh val ltac:(vm_compute;reflexivity)eq_refl(proj1 Mb)Look(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yac be(n2w 120)));lia)Body)as(G&W).
destruct(Ycp7 F(set_locals(locals b)mid)t be(YI _ _ _ _ Clear Mb)ltac:(change(FLOOKUP(globals mid)(strlit "be")=Some(ValWord be));rewrite G;exact B)ltac:(pose proof(w2n_lt(Yac be(n2w 120)));lia)Writes)as(_&Win).
rewrite Win by exact Low;change(memory mid a=memory s a);rewrite W,Mem;[reflexivity|left;lia].
Qed.
End QhW.
Module QaXP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import Qaq QcB Qav QbX Qc7 Qdc QaD QPj QaX.
Definition Ycp9:=YLK[declaration_tail;declaration_tail](YLK allocation_route Ycoz).
Definition YcpA(f:mlstring):=bool_decide(f=strlit "execute_block").
Definition YcpB(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>YcpA f&&negb(bool_decide(p=YoY))|_=>false end.
Example execute_entry_origins:forallb(Yrh Ycp9 YcpA)(functions guestAst)=true/\ forallb(YaG(Yij Ycp9 Ymm)(fun _=>true))(functions guestAst)=true/\ forallb(YaG YcpB(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;try reflexivity;match goal with|-context[?d(?left= ?right)] =>let P:=constr:(left=right)in destruct(d P);[reflexivity|congruence]end. Qed.
Lemma YcpC p args:YN p(strlit "execute_block")args ->YcpB p=false ->p=YoY/\args=[loc "si";loc "hdr"].
Proof.
destruct p;cbn[YN];try contradiction;intros[-> <-]Check;unfold YcpB,YcpA in Check;change(bool_decide(strlit "execute_block"=strlit "execute_block"))with true in Check;rewrite Bool.andb_true_l in Check;apply Bool.negb_false_iff in Check;apply bool_decide_spec in Check;first[discriminate Check|split;[exact Check|injection Check;auto]].
Qed.
End QaXP.
Module QaXQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QbE QPj QaP QaX Qb7.
Example count_read_path:unique_route[declaration_tail;declaration_tail] (YLK allocation_route Ycoz)Yi5 Yas/\ slot_route(strlit "ntx")[seq_second;binding_tail;seq_second](Seq Yqt YsF)=true.
Proof. split.
- vm_compute;repeat split;reflexivity.
- reflexivity.
Qed.
End QaXQ.
Module QhV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import Qdt QbE QaP QaX QaD QeA.
Definition YcpD(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Definition Yzg:=Seq YoY Yauo.
Definition YcpE:=spine_route(YkW "execute_block")Yox.
Definition Y4N:=spine_route(YkW "execute_block")Yaul.
Example execute_from_setup:unique_route[seq_first]YcpD Yzg YoY/\ unique_route YcpE(YkW "execute_block")Yox Yzg/\ spine_check YcpE(YkW "execute_block")(YkW "execute_block")Yox=true/\ slot_route(strlit "si")Y4N Yaul=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QhV.
Module QaXR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP QaX.
Lemma YcpF {F}(start head:state 64 F):reached QG.entry_call start Yen head ->Yan tx_guard head=true ->reached QG.entry_call start YdM(dec_clock head) /\ forall u,evaluate(YdM,dec_clock head)=(None,u) ->reached QG.entry_call start Yen u.
Proof.
intros Site G;unfold Yan in G;destruct(eval head tx_guard)as[[[w]| | ]|]eqn:E;try discriminate G.
apply Bool.andb_true_iff in G as(Nz&Tick);apply Bool.negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(W:w<>n2w 0)by(intro Eq;subst;discriminate Nz).
split;[eapply reached_child;[exact Site|eapply while_body_run;eassumption]|intros u Run;eapply reached_child;[exact Site|eapply while_next_run;[exact E|exact W|exact Tick|exact Run|now left]]].
Qed.
End QaXR.
Module QOw.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaN Qas Qva Qav QG Qke QiY QBE Qsu Qy8 QfT.
Import FrameIterationWork Qa5.
Import QBf Qcj QcH Qb6 Qmr.
Definition YcpG(p:prog 64):=match p with Dec k _ _(Dec r _ _ _) =>bool_decide(k=strlit "tx") &&bool_decide(r=strlit "rc")|_=>false end.
Example decoder_entry_external:forallb(YaG YcpG YmP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_entry_after_entry:forallb(YaG YcpG YjP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decoder_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg3 start ->reached QG.entry_call start Ym3 u ->Y7 u.
Proof.
intros M B Saved Site;destruct(Ygb _ M B(Ygc _(proj1 M)Saved))as(Standalone&Pairs).
refine(Yld YcpG start u Ym3 0 decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QOw.
Module QaXS.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QaB Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ Q7E Q1s QaP.
Lemma YcpH(tx a:word 64)d:w2n tx+400<=dimword 64 ->w2n a+8<=w2n tx ->d<400 ->a<>(tx+n2w d)%w.
Proof. intros Fit Low Small Eq;subst a;rewrite Yo in Low by lia;lia. Qed.
Lemma YcpI {F} (s t:state 64 F)tx hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->evaluate(YbC7,s)=(None,t) ->forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Low.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbB1,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YbBp(set_locals ls(dec_clock s))mid _ hp fp sp M P O Call)as(Frame&p&n&ws& -> &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCB _ _ _ _ _ Tb Pair Body)as(_&_&_&Clean).
change(memory last a=memory s a);rewrite(Clean a);try(apply YcpH;[pose proof(w2n_lt hp);lia|exact Low|lia]).
apply(Frame(Yi6 a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
End QaXS.
Module QaXT.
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
Import QN QT.
Open Scope N_scope.
Import Qep QhO Qa1 QU QaN Qak Qdc QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ QQ Qaj QhI.
Import Parameters SourceSemantics.
Import Qi2 QYB Qad Qax Q7U QWH Qa6 Qgv QhP QfC Qas Qaz Q52 Q1g QtE QbJ.
Import Qa3B Qd8 QhT QqB Qbb QhI ProtectedGlobal QaO QU QdB.
Definition blob_row:=Yad4 guestFn_decode_blob_hashes.
Definition YcpJ:exp 64:=RField 1(loc "lst").
Definition YcpK:=While(Cmp asm.Lower(loc "i")YcpJ)blob_row.
Lemma YcpL {F} (s t:state 64 F)buf i a:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "i")i ->w2n buf+32*w2n i+32<=dimword 64 ->w2n a+8<=w2n buf ->evaluate(blob_row,s)=(None,t) ->globals t=globals s/\memory t a=memory s a.
Proof.
intros C Buf Idx Room Below E;destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Body& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yad0 L)as ->.
pose proof(YbBG(set_locals ls(dec_clock s))_ _ C Call)as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya1 _ _ _ _ Body)as(u&Copy&Advance);destruct(YcZ _ _ _ _ Advance)as(x&_& ->).
assert(B:Ya start(strlit "buf")buf)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(I:Ya start(strlit "i")i)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Idx).
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
assert(Addr:w2n(YgW buf i 32)=w2n buf+32*w2n i).
{ unfold YgW,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32;rewrite(N.mod_small(w2n i*32))by lia;rewrite N.mod_small by lia;lia. }
pose proof(QhT.copy_call_range start u(indexed_address(strlit "buf")(strlit "i")32) (loc "h") (Const(n2w 32)) (YgW buf i 32)32 Cs(Yvc _ _ _ _ _ _ B I)eq_refl ltac:(vm_compute;reflexivity)ltac:(rewrite Addr;lia)Copy)as[_ Clean].
lazymatch type of Copy with evaluate(?pr,_)=_=>pose proof(Qk1.globals_check_sound _ YBQ pr eq_refl start u _ Cs Copy)as G end.
split;[exact(eq_trans G(f_equal snd Data))|exact(eq_trans(Clean a ltac:(left;rewrite Addr;lia)) (f_equal(fun mg=>fst mg a)Data))].
Qed.
Lemma YcpM {F} (s t:state 64 F)buf i count a:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "i")i ->eval s YcpJ=Some(ValWord count) ->w2n buf+32*w2n count<=dimword 64 ->w2n a+8<=w2n buf ->evaluate(YcpK,s)=(None,t) ->globals t=globals s/\ memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->C Buf I Count Room Below E;unfold YcpK in E;rewrite evaluate_eqn in E;cbn[evaluate_body loc eval]in E;rewrite I in E;fold(eval s YcpJ)in E;rewrite Count in E.
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n count))as[Lt|Ge];[|injection E as<-;auto].
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(blob_row,dec_clock s))as[[res|]u]eqn:Step.
{ pose proof(YuF blob_row eq_refl _ _ _ Step)as Flow;destruct res;contradiction||discriminate E. }
destruct(YcpL(dec_clock s)u buf i a C Buf I ltac:(lia)Below Step)as[G Mem].
pose proof(YhZ(strlit "i")blob_row 1 eq_refl(dec_clock s)i I)as Next;rewrite Step in Next.
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite(QaO.Ybf(strlit "buf")blob_row eq_refl _ _ _ Step Logic.I);exact Buf).
assert(Cu:eval u YcpJ=Some(ValWord count)).
{ change(eval(dec_clock s)YcpJ=Some(ValWord count))in Count;cbn[YcpJ loc eval]in Count|-*.
rewrite(QaO.Ybf(strlit "lst")blob_row eq_refl _ _ _ Step Logic.I);exact Count. }
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock set_clock dec_clock]in Used.
destruct(IH(clock u)ltac:(lia)u t _ eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Bu Next Cu Room Below E)as[G' Mem'].
exact(conj(eq_trans G' G)(eq_trans Mem' Mem)).
Qed.
Definition YcpN:prog 64:=panLang.Return(panLang.RStruct[loc "buf";YcpJ]).
Theorem YcpO {F} (s t:state 64 F)ret hp fp sp a:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->w2n a+8<=w2n hp ->evaluate(Yh guestFn_decode_blob_hashes,s)=(Some(panSem.Return ret),t) ->exists p count next,ret=panSem.RStruct[ValWord p;ValWord count] /\w2n hp<=w2n p/\ w2n p+32*w2n count<=w2n next/\YaH t next fp sp/\YbA next fp sp/\memory t a=memory s a.
Proof.
intros M P0 O0 Low E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&slices&mid&last&A&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi YbAx=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YbBD(set_locals ls(dec_clock s))mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord& (_&_&SlicesLow) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc' &ls' &sh&array&allocated&last' &Args&Look&Alloc&Tail& ->).
change(OPT_MMAP(eval bound)[Panop Mul[YcpJ;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;destruct(eval bound YcpJ)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as<-.
assert(Eq:eval bound YcpJ=Some(ValWord n))by(unfold bound,YcpJ,loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as<-.
rewrite C in Look;set(p:=Yac hp(n2w(w2n count*16)))in*.
destruct(YAp _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> &Room&Ptr&Ok&AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_& [= <-] &B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq YcpK YcpN,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@YaMh F(fun _=>False)YcpK)by(intros st fin val Q;exact(YuF YcpK eq_refl _ _ _ Q)).
destruct(YdE YcpK YcpN entry end_ ret No B)as(finish&Loop&Done).
assert(P:Ya entry(strlit "buf")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MapB:mapped bound)by exact(YI _(set_locals ls(dec_clock s))_ _ Call M).
assert(Map:mapped entry)by exact(YI _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry YcpJ=Some(ValWord count))by(unfold YcpJ,loc in*;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
assert(Pf:Ya finish(strlit "buf")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "buf")YcpK eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish YcpJ=Some(ValWord count)).
{ unfold YcpJ,loc in*;cbn[eval]in Cnt|- *;rewrite(QaO.Ybf(strlit "lst")YcpK eq_refl _ _ _ Loop Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
pose proof(Yuw _ _ _ _ Done)as V;cbn[YcpN eval OPT_MMAP loc]in V;fold(eval finish YcpJ)in V;rewrite Pf,Nf in V;injection V as<-.
assert(Size:w2n(count*n2w 32)%w=w2n count*32).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*32<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room.
pose proof(w2n_lt(Yac p(count*n2w 32)%w))as Max.
destruct(YcpM entry finish p(n2w 0)count a(proj1 Map)P I Ne ltac:(lia)ltac:(lia)Loop)as(G&Stable).
assert(Mem:Yx end_=Yx finish).
{ rewrite evaluate_eqn in Done;cbn[YcpN evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_<=? _)in Done;[injection Done as _<-;reflexivity|discriminate Done]. }
exists p,count,(Yac p(count*n2w 32)%w);split;[reflexivity|split;[lia|split;[lia|split;[|split;[exact Ok|]]]]].
- change(YaH end_(Yac p(count*n2w 32)%w)fp sp);unfold YaH;rewrite(f_equal snd Mem:globals end_=globals finish),G;exact Ptr.
- change(memory end_ a=memory s a);rewrite(f_equal fst Mem:memory end_=memory finish),Stable.
change(memory allocated a=memory s a);rewrite AllocMem;apply SlicesLow;lia.
Qed.
End QaXT.
Module QaXU.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QnP Q1s.
Theorem YcpP {F} (s t:state 64 F)hp fp sp tx tag:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->Ya s(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(YEo,s)=(None,t) ->YbCD t tx hp fp sp.
Proof.
intros M P O Tx Tag Nonzero Before E;unfold YEo in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Tag in E.
cbn[ValWord asm.word_cmp]in E;rewrite(bool_decide_eq_false_2 _ Nonzero)in E.
change(evaluate(YbC8,s)=(None,t))in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L.
assert(Pre:QtE.framed(set_locals ls(dec_clock s)) (set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBN _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_&_&Pm&_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
exact(YbCC bound last _ _ _ _(YI _(set_locals ls(dec_clock s))_ _ Call M)Pm O Tb Before Body).
Qed.
Import QaO.
Lemma YcpQ {F} (s:state 64 F)tag value arm:Ya s(strlit "t")tag ->tag<>value ->evaluate(If(Cmp asm.Equal(Var Local(strlit "t"))(Const value))arm Skip,s)=(None,s).
Proof.
intros T Other;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite T;cbn[ValWord asm.word_cmp].
rewrite(bool_decide_eq_false_2 _ Other);change(evaluate(Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity.
Qed.
End QaXU.
Module QaXV.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN Qak Qdc QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qaa QQ QZ.
Import Parameters SourceSemantics.
Import Q7U QWH Qa6 QaM QaH Qgv QfC Qas QtE QbJ QnP Q9j Q1s.
Import QqB Qbb ProtectedGlobal QU.
Import QaXT QZ9 Q9z Qco.
Definition YcpR:prog 64:=Seq(Store(YbBc 256)(RField 0(loc "bh"))) (Seq(Store(YbBc 264)(RField 1(loc "bh")))(Assign Local(strlit "k")(increment(strlit "k")(n2w 2)))).
Lemma YcpS {F} (s t:state 64 F)tx p n a:Ya s(strlit "tx")tx ->FLOOKUP(locals s)(strlit "bh")=Some(panSem.RStruct[ValWord p;ValWord n]) ->a<>(tx+n2w 256)%w ->a<>(tx+n2w 264)%w ->evaluate(YcpR,s)=(None,t) ->globals t=globals s/\memory t a=memory s a.
Proof.
intros Tx Pair N1 N2 E;destruct(Ya1 _ _ _ _ E)as(u&A&Tail);destruct(Ya1 _ _ _ _ Tail)as(v&B&End).
destruct(YcZ _ _ _ _ End)as(x&_& ->).
destruct(Ybl _ _ _ _ A)as(Lu&Gu);destruct(Ybl _ _ _ _ B)as(_&Gv).
assert(V:eval s(RField 0(loc "bh"))=Some(ValWord p))by(cbn[eval loc];rewrite Pair;reflexivity).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Lu;exact Tx).
assert(W:eval u(RField 1(loc "bh"))=Some(ValWord n))by(cbn[eval loc];rewrite Lu,Pair;reflexivity).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _ _ Tx)V A)as(_&_&Af).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _ _ Tu)W B)as(_&_&Bf).
exact(conj(eq_trans Gv Gu)(eq_trans(Bf a N2)(Af a N1))).
Qed.
Theorem YcpT {F} (s t:state 64 F)cell tx:mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "t")(n2w 3) -> (forall d,224<=d<=264 ->cell<>(tx+n2w d)%w) ->evaluate(YP1,s)=(None,t) ->YbBK s t cell.
Proof.
intros M Tx Tag Outside E hp fp sp Ptr O Low.
change(evaluate(If(Cmp asm.Equal(loc "t")(Const(n2w 3)))(match YP1 with If _ a _=>a|_=>Skip end)Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval loc]in E;rewrite Tag in E.
change(evaluate(match YP1 with If _ a _=>a|_=>Skip end,s)=(None,t))in E.
destruct(Ya1 _ _ _ _ E)as(a&Scalar&Tail).
destruct(Ya1 _ _ _ _ Tail)as(b&Put&Rest).
destruct(YbBy _ _ _ _(proj1 M)Tx Scalar)as(Ta&MG&val&V&Len).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact Ta).
assert(Gb:globals b=globals s)by exact(eq_trans(proj2(Ybl _ _ _ _ Put))(f_equal snd MG)).
assert(Mb:mapped b)by exact(YI _ _ _ _ Put(YI _ _ _ _ Scalar M)).
assert(CleanB:memory b cell=memory s cell).
{ change(evaluate(YbBx 224,a)=(None,b))in Put;unfold YbBx,YbBc in Put;rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put;rewrite(Ybh _ _ _ _ Ta),V in Put.
cbn[ValWord]in Put;destruct(mem_stores(tx+n2w 224)%w(flatten val) (memaddrs a) (memory a))as[m|]eqn:Write;[injection Put as<-|discriminate Put].
cbn[set_memory memory];rewrite(YDs _ _ _ _ _ _(YbBz tx 224(flatten val)cell ltac:(rewrite Len;intros;apply Outside;lia))Write);exact(f_equal(fun mg=>fst mg cell)MG). }
destruct(Yhl _ _ _ _ _ _ _ Rest)as(vs&pc&ls&rt&val' &mid&last&_&L&Call&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(bl:=st)in*end.
assert(Mbl:mapped bl)by exact(YI _(set_locals ls(dec_clock b))_ _ Call Mb).
assert(Pb:YaH b hp fp sp)by(unfold YaH;rewrite Gb;exact Ptr).
rewrite(proj1 Mb)in L;destruct(YbBP(strlit "tx_list_item")_ _ _ _(set_locals ls(dec_clock b))mid _ cell ltac:(unfold prefix_callee;apply bool_decide_spec;auto)L Mb Call hp fp sp Pb O Low)as(q&Pq&Oq&Grow&CleanL).
destruct(Yhl _ _ _ _ _ _ _ Body)as(args&fn&ls' &sh&pair&z&u&_&Look&Decode&Writes& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_blob_hashes")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_blob_hashes,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mbl)Fn Look)as ->.
destruct(YcpO(set_locals ls'(dec_clock bl))z pair q fp sp cell Mbl Pq Oq ltac:(lia)Decode)as(p&n&next& -> &Mid&End&Pz&Oz&CleanD).
lazymatch type of Writes with evaluate(_,?st)=_=>set(bh:=st)in*end.
assert(TxH:Ya bh(strlit "tx")tx)by(unfold bh,bl,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Pair:FLOOKUP(locals bh)(strlit "bh")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bh;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcpS bh u tx p n cell TxH Pair(Outside 256 ltac:(lia))(Outside 264 ltac:(lia))Writes)as[Gu Cu].
exists next;split;[change(YaH u next fp sp);unfold YaH;rewrite Gu;exact Pz|split;[exact Oz|split;[lia|]]].
exact(eq_trans Cu(eq_trans CleanD(eq_trans CleanL CleanB))).
Qed.
Lemma YcpU {F} (s t:state 64 F)tx hp fp sp:mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "t")(n2w 3) ->w2n tx+400<=w2n hp ->YbCD s tx hp fp sp ->evaluate(YP1,s)=(None,t) ->YbCD t tx hp fp sp.
Proof.
intros M Tx Tag Before(p&n&ws&B&Nn&Len&Size&Stored&next&Ptr&Ord&Start&Region)E.
assert(Preserve:forall cell,w2n cell+8<=w2n next ->(forall d,224<=d<=264 ->cell<>(tx+n2w d)%w) ->exists q,YaH t q fp sp/\YbA q fp sp/\w2n next<=w2n q/\memory t cell=memory s cell).
{ intros cell Low Outside;exact(YcpT s t cell tx M Tx Tag Outside E next fp sp Ptr Ord Low). }
assert(Field:forall k,k<224 ->exists q,YaH t q fp sp/\YbA q fp sp/\w2n next<=w2n q/\Yj t tx k=Yj s tx k).
{ intros k K;apply Preserve.
- rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros d Hd Eq;apply(proj1(Ydy tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in Eq;lia. }
destruct(Field 208 ltac:(lia))as(q&Q&Ok&Grow&F1);destruct(Field 216 ltac:(lia))as(_&_&_&_&F2).
exists p,n,ws;split;[congruence|split;[congruence|split;[exact Len|split;[exact Size|split]]]].
- apply(YbCA(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j)ltac:(rewrite Id;lia))as(Lo&Hi).
assert(Ne:forall d,224<=d<=264 ->YlR p(n2w j)<>(tx+n2w d)%w)by(intros d D Eq;rewrite Eq in Lo;rewrite Yo in Lo by(pose proof(w2n_lt hp);lia);lia).
destruct(Preserve _ Hi Ne)as(_&_&_&_&Clean);exact Clean.
- exists q;split;[exact Q|split;[exact Ok|split;[lia|intros j J;specialize(Region j J);lia]]].
Qed.
End QaXV.
Module QaXW.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaD QQ Qaj QZ.
Import Parameters SourceSemantics.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QnP Q9j Q1s.
Import QqB Qbb ProtectedGlobal QaO QU.
Import QZ9 Q9z QaXV QaXU.
Definition YcpV {F} (s:state 64 F)tx:=exists p n ws,Yj s tx 208=panSem.Word p/\Yj s tx 216=panSem.Word n/\ list.LENGTH ws=w2n n/\slots ws<=92274688/\stored_widths(memory s)p 0 ws/\YbCY s tx p n/\ (forall j,w2n j<w2n n ->w2n tx+400<=w2n(YlR p j)).
Lemma YcpW {F} (s t:state 64 F)tx:Yx t=Yx s ->YcpV s tx ->YcpV t tx.
Proof. intro MG;unfold YcpV,YbCY,YaH,Yj;rewrite(f_equal fst MG:memory t=memory s),(f_equal snd MG:globals t=globals s);auto. Qed.
Lemma YcpX {F} (pre post last:state 64 F)ret hp fp sp tx tag:mapped pre ->YaH pre hp fp sp ->YbA hp fp sp ->Ya pre(strlit "tx")tx ->Ya pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(YEo,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->ret=ValWord tx/\YcpV last tx.
Proof.
intros M P O Tx Tag Typed Size Arm Run.
pose proof(YcpP _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm)as Table.
pose proof(YI _ _ _ _ Arm M)as Mp.
assert(Tp:Ya post(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YEo eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:Ya post(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybf(strlit "t")YEo eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in Run;destruct(YaE YP1 _ _ _ _ eq_refl Run)as(b&Blob&Tail).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YP1 eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:Ya b(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybf(strlit "t")YP1 eq_refl _ _ _ Blob Logic.I);exact Tagp).
assert(B:YbCD b tx hp fp sp).
{ destruct(classical_dec(tag=n2w 3))as[->|Other];[exact(YcpU _ _ _ _ _ _ Mp Tp Tagp Size Table Blob)|].
assert(SkipB:evaluate(YP1,post)=(None,post))by(apply(YcpQ post tag(n2w 3));assumption);rewrite SkipB in Blob;injection Blob as<-;exact Table. }
destruct(YaE YXp _ _ _ _ eq_refl Tail)as(z&Auth&Done).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YXp eq_refl _ _ _ Auth Logic.I);exact Tb).
pose proof(YI _ _ _ _ Blob Mp)as Mb.
assert(Z:YbCD z tx hp fp sp).
{ destruct(classical_dec(tag=n2w 4))as[->|Other];[exact(YbCV _ _ _ _ _ _ Mb Tb Tagb Size B Auth)|].
assert(SkipA:evaluate(YXp,b)=(None,b))by(apply(YcpQ b tag(n2w 4));assumption);rewrite SkipA in Auth;injection Auth as<-;exact B. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb))as Cz.
destruct(YbCE z last tx hp fp sp ret Cz Tz Size Z Done)as(Val&_&p&n&ws&Base&Count&Len&Bound&Stored).
destruct Z as(p0&n0&ws0&P0&N0&_&_&_&next&Ptr&Ord&Start&Region).
assert(Field:forall k,k<288 ->Yj last tx k=Yj z tx k).
{ intros k K;eapply(proj2(YbC3 z last tx ret(tx+n2w k)%w _ Cz Tz Done)).
Unshelve. intros d D Eq;apply(proj1(Ydy tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in Eq;lia. }
rewrite(Field 208 ltac:(lia)),P0 in Base;injection Base as<-.
rewrite(Field 216 ltac:(lia)),N0 in Count;injection Count as<-.
split;[exact Val|exists p0,n0,ws;split;[rewrite Field by lia;exact P0|split;[rewrite Field by lia;exact N0|split;[exact Len|split;[exact Bound|split;[exact Stored|]]]]]].
split;[|intros j J;specialize(Region j J);lia].
exists next,fp,sp;split;[unfold YaH;rewrite(YbCX _ _ _ _ Cz Tz Done);exact Ptr|split;[exact Ord|split;[lia|intros;apply Region;assumption]]].
Qed.
End QaXW.
Module QaXX.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ Q1s.
Import QqB Qbb ProtectedGlobal QU.
Lemma YcpY {F} (s t:state 64 F):evaluate(YEo,s)=(None,t) ->exists tag,Ya s(strlit "t")tag.
Proof.
unfold YEo;rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(locals s)(strlit "t"))as[[[w]| |]|]eqn:T;try discriminate.
intros _;exists w;exact T.
Qed.
End QaXX.
Module QaXY.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QaB QaZ Q4B Qaa QQ Qaj QcY.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 QaM Q6Q Qgv QfC Qas Qaz QtE QbJ QnP Q9j Q1s Qbp Qmr Qa1C QhC QTx Qdx Qf1 QaO.
Import alignment.
Definition YcpZ {F} (pr:prog 64):=forall(s t:state 64 F)tx hp fp sp,mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->evaluate(pr,s)=(None,t) ->YaH t hp fp sp/\ forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Lemma region_read {F} p:Ymo no_reads p=true ->@YcpZ F p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(Ygj _(@YhD F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaH;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Lemma region_store {F} off e:off<400 -> @YcpZ F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Off s t tx hp fp sp M P O T A Room E;split;[unfold YaH;rewrite(proj2(Ybl _ _ _ _ E));exact P|].
intros a Low;eapply(YsW s t _ _(tx+n2w off)%w(w2n tx)M(Ybh _ _ _ _ T));[rewrite Yo by(pose proof(w2n_lt hp);lia);lia|exact E|lia].
Qed.
Lemma region_clear {F}:@YcpZ F(Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]).
Proof.
intros s t tx hp fp sp M P O T A Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&mid&Args&L&Run&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
destruct(Y65 s mid 400 tx pc ls sh val ltac:(vm_compute;reflexivity)eq_refl(proj1 M)L A ltac:(pose proof(w2n_lt hp);lia)Run)as(G&Cells).
split;[change(YaH mid hp fp sp);unfold YaH;rewrite G;exact P|].
intros a Low;apply Cells;left;lia.
Qed.
Lemma region_seq {F} p q:QaO.framed tx_key p=true -> @YcpZ F p ->@YcpZ F q ->@YcpZ F(Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(Ya1 _ _ _ _ E)as(u&Part&End).
destruct(L _ _ _ _ _ _ M P O T A Room Part)as(Pu&Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(Ybf _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _(YI _ _ _ _ Part M)Pu O Tu A Room End)as(Pt&Ct).
split;[exact Pt|intros a Low;rewrite(Ct a Low);apply Cu;exact Low].
Qed.
Lemma Ycpa {F} key sh e p:key<>tx_key ->@YcpZ F p ->@YcpZ F(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;destruct(YdV _ _ _ _ _ _ E)as(v&u&_&Run& ->).
apply(IH(set_var key v s)u tx hp fp sp M P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact A|exact Room|exact Run].
Qed.
Lemma region_if {F} e p q:@YcpZ F p ->@YcpZ F q ->@YcpZ F(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Lemma Ycpb {F} key f args:@frame_call F f -> @YcpZ F(Call(Some(Some(Local,key),None))f args).
Proof.
intros Pure s t tx hp fp sp M P O T A Room E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&_&L&Run& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtE.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_&_&Q& (_&_&Below) &_).
split;[exact Q|intros a Low;apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Theorem Ycpc {F}:@YcpZ F(before_mark(Yfu "lst")YQ3).
Proof.
cbv[YQ3 YbCy YbCz prefix_target Yfu YzL Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply region_read;reflexivity|apply region_store;vm_compute;reflexivity|apply region_clear|apply region_seq;[reflexivity| |]|apply region_if|apply Ycpa;[discriminate|]|apply Ycpb;exact(@YaHW F)].
Qed.
Lemma Ycpd {F} f args body rt:FLOOKUP Yi f=Some(args,(body,rt)) -> (forall(s t:state 64 F)v,code s=Yi ->evaluate(body,s)=(Some(panSem.Return v),t) ->Yx t=Yx s) -> @frame_call F f.
Proof.
intros Fn Pure vs pc ls sh L orig s t hp fp sp v(M&O&P&Low&High)E.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Be&_).
pose proof(Pure _ _ _(proj1 M)E)as Same;unfold Yx in Same;injection Same as Mem G.
split;[exact(YI _ _ _ _ E M)|split;[exact O|split;[unfold YaH;rewrite G;exact P|split]]].
- apply(YaCW _ s _ _ Low);repeat split;try assumption;intros;rewrite Mem;reflexivity.
- intros a H;rewrite Mem;exact(High a H).
Qed.
Import Qa7Y.
Lemma Ycpe {F}:@frame_call F(strlit "tx_scalar_u256").
Proof. eapply(Ycpd _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_u256)(Comb[One;One;One;One]));[vm_compute;reflexivity|exact YbBv]. Qed.
Lemma Ycpf {F}:@frame_call F(strlit "tx_scalar_word").
Proof.
assert(S:@frame_call F(strlit "tx_scalar_item")).
{ eapply(Ycpd _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_item)(Comb[One;One]));[vm_compute;reflexivity|exact YbB7]. }
apply(YaFC _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)] (Yh guestFn_tx_scalar_word)One);[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_tx_scalar_word body];rlp_frame_effect S.
Qed.
Lemma Ycpg {F}:@frame_call F(strlit "tx_to_item").
Proof.
apply(YaFC _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_to_item)One);[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_tx_to_item body];rlp_frame_effect(@YYk F).
Qed.
Lemma Ycph {F}:@frame_call F(strlit "tx_bytes_item").
Proof.
apply(YaFC _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_bytes_item) (Comb[One;One]));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_tx_bytes_item body];rlp_frame_effect(@YYk F).
Qed.
Lemma Ycpi {F} key shape f args q:key<>tx_key ->@frame_call F f ->@YcpZ F q -> @YcpZ F(DecCall key shape f args q).
Proof.
intros Ne Callee IH s t tx hp fp sp M P O T A Room E.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Body& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtE.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm&_&Q& (_&_&Below) &_).
set(bound:=set_var key val(set_locals(locals s)mid))in*.
assert(Tb:Ya bound tx_key tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
destruct(IH bound last tx hp fp sp Mm Q O Tb A Room Body)as(Pt&Clean).
split;[exact Pt|intros a Low;change(memory last a=memory s a);rewrite(Clean a Low);apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Theorem Ycpj {F}:@YcpZ F(before_mark YbC9 YKq).
Proof.
cbv[YKq YbD0 YQ3 YbCy YbCz prefix_target Yfu YbC9 YzL Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply region_read;reflexivity|apply region_store;vm_compute;reflexivity|apply region_seq;[reflexivity| |]|apply region_if|apply Ycpa;[discriminate|]|apply Ycpb;first[exact(@Ycpf F)|exact(@Ycpe F)|exact(@YbBO F)|exact(@Ycpg F)]|apply Ycpi;[discriminate|exact(@Ycph F)|]].
Qed.
End QaXY.
Module QaXZ.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN Qak Qa4 QJ.
Local Opaque evaluate Yi.
Import Q4B QQ Qfv Qaj QcY Qba.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QhP QfC Qas Q52 QtE QbJ Q9j Q1s Qbp Qmr QhC Qcz Qf1.
Import alignment.
Import QaXY QaP.
Lemma Ycpk {F} mark q(u:state 64 F)p s tx hp fp sp:caller_path mark q u p s ->@YcpZ F(before_mark mark p) ->mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->YaH u hp fp sp/\forall a,w2n a+8<=w2n tx ->memory u a=memory s a.
Proof.
intros Path Check M P O Tx A Room;destruct(YfM _ _ _ _ _ Path)as(t&E&Mg).
destruct(Check _ _ _ _ _ _ M P O Tx A Room E)as(Pt&Cells).
unfold YaH in*;rewrite<-(f_equal snd Mg:globals t=globals u),<-(f_equal fst Mg:memory t=memory u);auto.
Qed.
Theorem Ycpl {F} (s t:state 64 F)tx fp sp ret:mapped s ->YaH s tx fp sp ->YbA tx fp sp ->evaluate(YzL,s)=(Some(panSem.Return ret),t) ->exists pre last hp,reached YzL s(Seq YEo after_access)pre/\ evaluate(Seq YEo after_access,pre)=(Some(panSem.Return ret),last) /\ Yx t=Yx last/\Ya pre tx_key tx/\YaH pre hp fp sp/\ YbA hp fp sp/\w2n tx+400<=w2n hp/\ forall frame,owned_below frame tx ->holds frame(memory s) ->holds frame(memory pre).
Proof.
intros M P O E.
destruct(Yg9 _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&_&Bind1).
destruct(YfM _ _ _ _ _ Path1)as(at_alloc&Cut&MG).
assert(Pure:Ymo no_reads(before_mark(Yfu "tx")YzL)=true)by reflexivity.
pose proof(eq_trans(eq_sym MG)(Ygj _(@YhD F)_ Pure _ _ _(proj1 M)Cut))as Ma0.
assert(Ma:mapped a)by(split;[rewrite(Ymf _ _ _ _ R1);apply M|rewrite(YbJ _ _ _ _ R1);apply M]).
assert(Pa:YaH a tx fp sp)by(unfold YaH;rewrite(f_equal snd Ma0:globals a=globals s);exact P).
destruct(Yzo _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAp _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)Pa O L Alloc)as(-> &Room&P1&O1&AllocMem).
change(w2n tx+400<=w2n(Yac tx(n2w 400)))in Room.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 O))))))as Align.
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YI _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first tx_key tx)by(unfold first,Ya,tx_key;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yg9 _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
destruct(Ycpk _ _ _ _ _ _ _ _ _ Path2 Ycpc M1 P1 O1 T1 Align Room)as(Pb&Low1).
assert(Tb:Ya b tx_key tx)by(unfold Ya,tx_key;rewrite(Slots _(or_introl eq_refl));exact T1).
assert(Mb:mapped b)by(split;[rewrite(Ymf _ _ _ _ Rb);apply M|rewrite(YbJ _ _ _ _ Rb);apply M]).
destruct(Yzo _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
assert(Fn:FLOOKUP Yi YbAx=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbBD(set_locals params(dec_clock b))mid _ _ _ out Mb Pb O1 Slices)as(n& -> &_&SliceRoom&P2&O2& (_&_&Low2) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YI _(set_locals params(dec_clock b))_ _ Slices Mb).
assert(T2:Ya second tx_key tx)by(unfold second,Ya,tx_key;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(Yg9 _ _ _ _ after_slices_path _ _ _ _ _ R3 Body)as(pre&last&Path3&R&Slots3&End).
destruct(Ycpk _ _ _ _ _ _ _ _ _ Path3 Ycpj M2 P2 O2 T2 Align ltac:(lia))as(P3&Low3).
assert(Tp:Ya pre tx_key tx)by(unfold Ya,tx_key;rewrite(Slots3 _(or_introl eq_refl));exact T2).
exists pre,last,(Yac(Yac tx(n2w 400))(n2w(w2n n*16)));split;[exact R|split;[exact End|split]].
- destruct(Ysm _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(Ysm _ _ _ _ _ Path2 _ _ Bind2)as(end2&End2&Mem2);rewrite Tail in End2;injection End2 as<-.
destruct(Ysm _ _ _ _ _ Path3 _ _ End)as(end3&End3&Mem3);rewrite Body in End3;injection End3 as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
rewrite SliceArgs in A';injection A' as<-.
assert(fn'=Yh guestFn_rlp_list_to_slices)by congruence;assert(params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as<- <-;fold second in Tail';rewrite Body in Tail';injection Tail' as<-.
exact(eq_trans Mem1(eq_trans Mem2 Mem3)).
- split;[exact Tp|split;[exact P3|split;[exact O2|split;[lia|]]]].
intros frame Fitted;apply(YbBn frame tx);[|exact Fitted];intros addr Low.
rewrite(Low3 addr Low);change(memory mid addr=memory s addr);rewrite(Low2 addr ltac:(lia)).
change(memory b addr=memory s addr);rewrite(Low1 addr Low);change(memory allocated addr=memory s addr).
rewrite AllocMem;exact(f_equal(fun mg=>fst mg addr)Ma0).
Qed.
End QaXZ.
Module QaXa.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QaB QaD QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QnP Q9j Q9z Q1s QaP QZ9 QaXS QaXV QaXU QaXX.
Lemma Ycpm {F} (s t:state 64 F)hp fp sp tx tag:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->Ya s(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(YEo,s)=(None,t) ->forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros M P O Tx Tag Nz Fit E a Low;unfold YEo in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Tag in E.
cbn[ValWord asm.word_cmp]in E;rewrite(bool_decide_eq_false_2 _ Nz)in E.
change(evaluate(YbC8,s)=(None,t))in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L.
assert(Pre:QtE.framed(set_locals ls(dec_clock s)) (set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBN _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_&_&Pm& (_&_&Below) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
change(memory last a=memory s a);rewrite(YcpI bound last _ _ _ _(YI _(set_locals ls(dec_clock s))_ _ Call M)Pm O Tb Fit Body a Low).
apply Below;destruct O as(_&H&H' &_);lia.
Qed.
Theorem Ycpn {F} (s t:state 64 F)tx hp fp sp ret a:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate(Seq YEo after_access,s)=(Some(panSem.Return ret),t) ->exists final,YaH t final fp sp/\YbA final fp sp/\w2n hp<=w2n final/\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;destruct(YaE YEo after_access s t ret eq_refl E)as(post&Arm&End).
destruct(YcpY _ _ Arm)as(tag&Tag).
assert(Pass:exists next,YaH post next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\memory post a=memory s a).
{ destruct(classical_dec(tag=n2w 0))as[->|Nz].
- unfold YEo in Arm;rewrite evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite Tag in Arm.
change(evaluate(Skip,s)=(None,post))in Arm;rewrite evaluate_eqn in Arm;injection Arm as<-;exists hp;split;[assumption|split;[assumption|split;reflexivity]].
- destruct(YcpP _ _ _ _ _ _ _ M P O Tx Tag Nz Fit Arm)as(p&n&ws&_&_&_&_&_&next&Ptr&Ord&Start&_).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|exact(Ycpm _ _ _ _ _ _ _ M P O Tx Tag Nz Fit Arm a Low)]]]. }
destruct Pass as(next&Ptr&Ord&Grow&A).
assert(Away:forall d,d<400 ->a<>(tx+n2w d)%w)by(intros;apply YcpH;[pose proof(w2n_lt hp);lia|exact Low|assumption]).
assert(Mp:=YI _ _ _ _ Arm M).
assert(Tp:Ya post(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YEo eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:Ya post(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybf(strlit "t")YEo eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in End;destruct(YaE YP1 _ post t ret eq_refl End)as(b&Blob&Tail).
assert(B:exists q,YaH b q fp sp/\YbA q fp sp/\w2n next<=w2n q/\memory b a=memory post a).
{ destruct(classical_dec(tag=n2w 3))as[->|Other].
- exact(YcpT _ _ _ _ Mp Tp Tagp ltac:(intros;apply Away;lia)Blob next fp sp Ptr Ord ltac:(lia)).
- change(evaluate(If(Cmp asm.Equal(loc "t")(Const(n2w 3)))(match YP1 with If _ arm _=>arm|_=>Skip end)Skip,post)=(None,b))in Blob;rewrite(YcpQ post tag(n2w 3)_ Tagp Other)in Blob;injection Blob as<-;exists next;split;[assumption|split;[assumption|split;reflexivity]]. }
destruct B as(q&Q&Ok&Gq&MemB).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YP1 eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:Ya b(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybf(strlit "t")YP1 eq_refl _ _ _ Blob Logic.I);exact Tagp).
destruct(YaE YXp YbBj b t ret eq_refl Tail)as(u&Auth&Sig).
assert(U:exists final,YaH u final fp sp/\YbA final fp sp/\w2n q<=w2n final/\memory u a=memory b a).
{ destruct(classical_dec(tag=n2w 4))as[->|Other].
- exact(YbCU _ _ _ _(YI _ _ _ _ Blob Mp)Tb Tagb(Away 272 ltac:(lia)) (Away 280 ltac:(lia))Auth q fp sp Q Ok ltac:(lia)).
- unfold YXp,YbBh in Auth;rewrite(YcpQ b tag(n2w 4)_ Tagb Other)in Auth;injection Auth as<-;exists q;split;[assumption|split;[assumption|split;reflexivity]]. }
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YXp eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mu:=YI _ _ _ _ Auth(YI _ _ _ _ Blob Mp)).
destruct U as(final&Pf&Ofn&Growth&U);exists final;split;[unfold YaH;rewrite(YbCX _ _ _ _(proj1 Mu)Tu Sig);exact Pf|split;[exact Ofn|split;[lia|]]].
rewrite(proj2(YbC3 _ _ _ _ a ltac:(intros;apply Away;lia) (proj1 Mu)Tu Sig)),U,MemB,A;reflexivity.
Qed.
End QaXa.
Module QaXb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP QaX.
Import QtE ProtectedGlobal.
Import QbX.
Local Lemma normal_entry_checks {F} key sh f args tail(s t:state 64 F)vs body ls rt val z:evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->QJ.entry_call s f args body ls rt/\shape_of val=sh/\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,L in E.
destruct(clock s=?0)eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_&&_)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X&Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
End QaXb.
Module QDM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QQ Qac QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR Qmr.
Open Scope N_scope.
Import QaP QaX.
Import QaXa QaXZ QtE ProtectedGlobal QQ.
Theorem Ycpo {F}(s t:state 64 F)tx fp sp ret a:mapped s ->YaH s tx fp sp ->YbA tx fp sp ->w2n a+8<=w2n tx ->evaluate(Ym3,s)=(Some(panSem.Return ret),t) ->exists final,YaH t final fp sp/\YbA final fp sp/\w2n tx+400<=w2n final/\memory t a=memory s a.
Proof.
intros Ms P O Low Run.
destruct(YbD2 _ _ _ Ms Run)as(entry&finish&Call&Me&Mi&Mo).
assert(Pe:YaH entry tx fp sp)by(unfold YaH;rewrite(f_equal snd Mi:globals entry=globals s);exact P).
destruct(Ycpl _ _ _ _ _ _ Me Pe O Call)as(pre&last&hp&At&Tail&Mg&Tx&Pp&Op&Fit&Frame).
pose proof(path_mapped _ _ _ _ Me At)as Mp.
destruct(Ycpn _ _ _ _ _ _ _ a Mp Pp Op Tx Fit Low Tail)as(final&Pf&Ofn&Grow&Clean).
assert(Head:holds(Yi6 a(memory s a))(memory pre)).
{ apply Frame;[intros addr ->;exact Low|exact(f_equal(fun x=>fst x a)Mi)]. }
exists final;split;[unfold YaH;rewrite(f_equal snd Mo:globals t=globals finish),(f_equal snd Mg:globals finish=globals last);exact Pf|].
split;[exact Ofn|split;[lia|rewrite(f_equal fst Mo:memory t=memory finish),(f_equal fst Mg:memory finish=memory last),Clean;exact Head]].
Qed.
End QDM.
Module QaXc.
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
Import QN QT.
Open Scope N_scope.
Import QaN Qak QJ.
Local Opaque evaluate Yi.
Import QQ Qaj QcY.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QaP QDM Qmr QhC QcY.
Definition Ycpp {F}(orig s:state 64 F)(floor fp sp:word 64):=mapped s/\ exists hp,YaH s hp fp sp/\YbA hp fp sp/\w2n floor<=w2n hp/\ forall a,w2n a+8<=w2n floor ->memory s a=memory orig a.
Definition Ycpq {F}(p:prog 64):=forall(orig s t:state 64 F)floor fp sp r,Ycpp orig s floor fp sp ->evaluate(p,s)=(r,t) ->successful r ->Ycpp orig t floor fp sp.
Definition prefix_call {F} f:=forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi f vs=Some(p,(ls,rt)) ->forall(orig s t:state 64 F)floor fp sp ret,Ycpp orig s floor fp sp ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Ycpp orig t floor fp sp.
Lemma prefix_read {F} p:@Y3Z F p ->@Ycpq F p.
Proof.
intros Read orig s t floor fp sp r(M&hp&P&O&G&Cells)E _.
pose proof(Read _ _ _(proj1 M)E)as Mg;split;[exact(YI _ _ _ _ E M)|exists hp].
split;[unfold YaH;rewrite(f_equal snd Mg:globals t=globals s);exact P|].
split;[exact O|split;[exact G|intros a Low;rewrite(f_equal fst Mg:memory t=memory s);apply Cells,Low]].
Qed.
Lemma prefix_seq {F} p q: @Ycpq F p -> @Ycpq F q -> @Ycpq F(Seq p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:A;destruct o;[injection E as<- <-;exact(P _ _ _ _ _ _ _ Pre A ok)|exact(Q _ _ _ _ _ _ _(P _ _ _ _ _ _ _ Pre A Logic.I)E ok)].
Qed.
Lemma Ycpr {F} key shape e p: @Ycpq F p -> @Ycpq F(Dec key shape e p).
Proof.
intros P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[o u]eqn:A;injection E as<- <-.
match type of A with evaluate(_,?st)=_=>exact(P orig st u hp fp cap o Pre A ok)end.
Qed.
Lemma Ycps {F} key shape fn args p: @prefix_call F fn -> @Ycpq F p -> @Ycpq F(DecCall key shape fn args p).
Proof.
intros Read P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction].
rewrite(proj1(proj1 Pre))in E;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:B;[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:A;injection E as<- <-.
pose proof(Read _ _ _ _ L orig(set_locals ls(dec_clock s))z hp fp cap _ Pre B)as Post.
match type of A with evaluate(_,?st)=_=>exact(P orig st u hp fp cap o Post A ok)end.
Qed.
Lemma Ycpt {F} g p: @Ycpq F p -> @Ycpq F(While g p).
Proof.
intros P orig s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[|injection E as<- <-;exact Pre].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[o u]eqn:A;pose proof(evaluate_clock _ _ _ _ A)as spent;cbn[clock dec_clock set_clock]in spent.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
all:first[injection E as<- <-;exact(P orig(dec_clock s)u hp fp cap _ Pre A Logic.I)|apply(IH(clock u)ltac:(lia)u eq_refl t hp fp cap r(P orig(dec_clock s)u hp fp cap _ Pre A Logic.I)E ok)].
Qed.
Lemma Ycpu {F}:@prefix_call F(strlit "decode_transaction").
Proof.
intros vs p ls rt L orig s t floor fp sp ret(M&hp&P&O&G&Cells)D.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ym3,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 M)Fn ltac:(rewrite(proj1 M);exact L))as ->.
assert(Z:w2n(n2w 0:word 64)+8<=w2n hp)by(destruct O as(Low&_);change sourceBase with 2701131776 in Low;change(8<=w2n hp);lia).
destruct(Ycpo s t hp fp sp ret(n2w 0)M P O Z D)as(final&Pf&Ofn&Grow&_).
split;[exact(YI _ _ _ _ D M)|exists final;split;[exact Pf|split;[exact Ofn|split;[lia|]]]].
intros a Low;destruct(Ycpo s t hp fp sp ret a M P O ltac:(lia)D)as(_&_&_&_&W);rewrite W;apply Cells,Low.
Qed.
Definition Ycpv:=grant(strlit "tx_is_blob")(grant(strlit "memeq")no_reads).
Lemma Ycpw {F}:@read_env F Ycpv.
Proof.
assert(M:@Y3Y F(strlit "memeq"))by(eapply(Ya8k no_reads(strlit "memeq") [(strlit "a",One);(strlit "b",One);(strlit "n",One)] (Yh guestFn_memeq)One);[vm_compute;reflexivity|apply YhD|reflexivity]).
assert(B:@Y3Y F(strlit "tx_is_blob"))by(eapply(Ya8k no_reads(strlit "tx_is_blob") [(strlit "tx",One)] (Yh guestFn_tx_is_blob)One);[vm_compute;reflexivity|apply YhD|reflexivity]).
exact(Ya8l _ _(Ya8l _ _ YhD M)B).
Qed.
Theorem Ycpx {F}:@Ycpq F(Yh guestFn_is_valid_versioned_hashes).
Proof.
do 7 apply Ycpr;apply prefix_seq.
- apply Ycpt,Ycps;[apply Ycpu|apply prefix_read,(Ygj Ycpv Ycpw);vm_compute;reflexivity].
- apply prefix_read,(Ygj no_reads YhD);reflexivity.
Qed.
End QaXc.
Module Q8I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QbE QaP QaD QeA Qbp QaIz Qdb QaN Qaj QcY QaX.
Definition Ycpy {F}(s:state 64 F)(si:word 64):=exists hp fp sp pl,YaH s hp fp sp/\YbA hp fp sp/\w2n si+8<=w2n hp/\memory s si=panSem.Word pl/\ w2n(pl+n2w 40)%w+8<=w2n hp/\Yc8e(memory s)pl 40.
Definition Yr3:=match find_binding(strlit "vvh")attempt_body with Some b=>b|_=>panLang.Skip end.
Definition Ycpz(p:prog 64):=match p with Seq panLang.Skip(Seq(panLang.Call(Some(Some(Global,k),None))f _)_)=>bool_decide(k=strlit "be") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition Ycq0:=[binding_tail;seq_second;seq_second;seq_second].
Definition Ycq1:=match Yr3 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example count_validation_path:unique_route[seq_second]Ycpz Yno Yox/\ unique_route Ycq0(YkW "validate_header")Yr3 Yno/\ slot_route(strlit "si")Ycq0 Yr3=true/\ spine_check[seq_second;seq_second;seq_second](YkW "validate_header")(YkW "validate_header")Ycq1=true/\ Ymo no_reads(before_mark(YkW "validate_header")Ycq1)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Q8I.
Module QaXd.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ QdP Qa2l Qgv Qaz QqB QbX QaO2.
Import alignment.
Import QeT Qcm Qf7 QaP QaY.
Import QaO5 ProtectedGlobal Qa2 Qas QT Qaz.
Example header_frame_keys key:List.In key[strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->call_global_check key(preserves_key key 12)(Yh guestFn_header_hash)=true.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.
Theorem Ycq2 {F}(s t:state 64 F)hdr dst hp fp sp st pad frontier out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yb5 s st pad frontier ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->evaluate(discard "header_hash"[hdr;dst],s)=(None,t) ->YaH t hp fp sp/\Yb5 t st pad frontier/\ forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n out ->memory t a=memory s a.
Proof.
intros M Ptr O Scratch Dest Ro Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Call&_& ->).
cbn[OPT_MMAP]in Args;destruct(eval s hdr)as[v|]in Args;[|discriminate Args];rewrite Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "header_hash")=Some([(strlit "h",One);(strlit "out",One)],(Yh guestFn_header_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Out:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcUf entry mid hp st pad frontier out ret M(proj1 Ptr) (proj1(proj2 O))Scratch Out Ro Call)as(Hp&Frame).
assert(Keys:forall key,List.In key[strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key)by(intros key K;exact(YbP key _(@YbL F key 12)_(header_frame_keys key K)entry mid _(proj1 M)Call)).
destruct Ptr as(_&Fp&Sp);destruct Scratch as(St&Pad&As&Ap&Gap&Room).
split;[split;[exact Hp|change(globals(set_locals(locals s)mid))with(globals mid);rewrite !Keys by(simpl;auto);auto]|split].
- unfold Yb5;change(globals(set_locals(locals s)mid))with(globals mid);rewrite !Keys by(simpl;auto);auto 8.
- intros a Above Low OutLow;apply(Frame(Yi6 a(memory s a)));[intros b ->;exact Low| |reflexivity].
unfold YyR,Yiy,Yn5;cbn[cells Yi6];repeat split;intros b ->;lia.
Qed.
End QaXd.
Module QnJ.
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
Import Qa8 QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Example block_pointer_after_init:forallb(Qag.entry_ok(strlit "bs")Ydu)(functions guestAst)=true/\keeps_key(strlit "bs")Ydu YeB=true.
Proof. vm_compute;split;reflexivity. Qed.
End QnJ.
Module Qg7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QbE QaP QaD QeA Qbp QaIz Qdb QaN Qaj QaX Q8I Qcm QaXc.
Import extra.
Definition YpZ:=match find_binding(strlit "bh")attempt_body with Some p=>p|_=>panLang.Skip end.
Definition Ycq3:=[binding_tail;seq_second;binding_tail;seq_second;seq_second].
Definition Ycq4:=match YpZ with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition Ycq5(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "vvh")&&bool_decide(f=strlit "is_valid_versioned_hashes")|_=>false end.
Example allocated_hash_route:unique_route Ycq3 Ycq5 YpZ Yr3/\ slot_route(strlit "si")Ycq3 YpZ=true/\ spine_check[binding_tail;seq_second;seq_second]Ycq5 Ycq5 Ycq4=true/\ Ymo Ycpv(before_mark Ycq5 Ycq4)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ycq6 {F}(s:state 64 F)si:=exists hp fp sp pl st pad frontier,YaH s hp fp sp/\YbA hp fp sp/\Yb5 s st pad frontier/\ w2n frontier<=w2n si/\w2n si+8<=w2n hp/\memory s si=panSem.Word pl/\ w2n frontier<=w2n(pl+n2w 40)%w/\w2n(pl+n2w 40)%w+8<=w2n hp/\Yc8e(memory s)pl 40.
Lemma Ycq7 {F}(s:state 64 F)si:Ycq6 s si ->Ycpy s si.
Proof. intros(hp&fp&sp&pl&st&pad&fr&P&O&_&_&Hi&Obj&_&Pi&Cell).
exists hp,fp,sp,pl;auto 7. Qed.
End Qg7.
Module QaXe.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qas Qva Qav Qbo Qan QlJ Qcm Qlq QG Qke.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import QtB Qan QlJ Qcm Qg7 Qcj Qai QBf Qsu.
Definition Ycq8(p:prog 64):=match p with|DecCall k One f _(Seq(panLang.Call _ h _)_) =>bool_decide(k=strlit "bh" /\f=strlit "alloc" /\h=strlit "header_hash")|_=>false end.
Example early_buffer_exclusion:forallb(YaG Ycq8 YKB)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycq9 {F} a b(s u:state 64 F):code s=Yi ->excludes_site Ycq8 YKB a=true ->reached(Seq a b)s YpZ u ->exists t,evaluate(a,s)=(None,t) /\reached b t YpZ u.
Proof.
intros C Clean Path;destruct(Ya4 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[discriminate Eq|].
inversion Edge;subst;[pose proof(YaS _ _ early_buffer_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem YcqA {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s YpZ u ->Yb5 u Yc2 Yc1 YG.
Proof.
intros M Base Path;destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x YpZ u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ycq9 Ygu _ entry u C eq_refl Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ycq9 Yne _ a u Ca eq_refl T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ycq9 YnI _ b u Cb eq_refl T2)as(c&Sponge&T3).
exact(Y9K entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
Theorem YcqB {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YpZ s ->lower<=clock s ->Y7 s.
Proof.
intros M B Prior Saved At Cut.
eapply(Yld Ycq8 start s YpZ lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity].
Qed.
End QaXe.
Module Qid.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qgj QgK QbE QaX QG.
Import SourceSemantics.
Import QaT Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbo.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaD QeS Qg7 QaX Q8I.
Definition YcqC(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),code s=Yi ->reached from s sysbody sys ->exists t,follows_route ds from s target t/\reached target t sysbody sys.
Lemma YcqD ds a b target:YII(Seq a b)=false ->excludes_site YII YWV a=true ->YcqC ds b target ->YcqC(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(Ya4 _ _ _ _ R)as[(Eq&_)|(q&t&Edge&Tail)].
{ assert(M:YII sysbody=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(YaS _ _(proj1 header_excludes_system)_ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys(YfB _ _ _ _ C Edge)Tail)as(last&Path&Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma YcqE ds key sh f args q target:YWV f=true ->YcqC ds q target ->YcqC(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(Ya4 _ _ _ _ R)as[(Eq&_)|(cmd&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _(proj1 header_excludes_system)_ _ _ _ _ _ C E Allowed)as No end.
pose proof(YaS _ _(proj1 header_excludes_system)_ _ _ _(YfB _ _ _ _ C Edge)No Tail);discriminate.
- destruct(Next F _ sys(YfB _ _ _ _ C Edge)Tail)as(last&Path&Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma YcqF p:YcqC[]p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem YcqG:YcqC Ycq3 YpZ Yr3.
Proof. unfold Ycq3;repeat first[apply YcqF|apply YcqD;[reflexivity|vm_compute;reflexivity|]|apply YcqE;[reflexivity|]]. Qed.
Theorem YcqH:YcqC Ycq0 Yr3 Yno.
Proof. unfold Ycq0;repeat first[apply YcqF|apply YcqD;[reflexivity|vm_compute;reflexivity|]|apply YcqE;[reflexivity|]]. Qed.
End Qid.
Module QaXf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qam QN QT QU QQ QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP QaD QaZ Qdb QaN Qaj QaX QU Qdc QaY QaXd Qcm QaXc.
Import extra.
Import QGj Qbl Qn3 QaO Qam.
Definition YcqI:=match find_binding(strlit "tmp")YxF with Some p=>p|_=>panLang.Skip end.
Definition YcqJ:=match YcqI with|DecCall _ _ _ _(Seq _(Seq _(Seq _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition YcqK:=match YcqJ with Seq _(Seq q _)=>q|_=>panLang.Skip end.
Example validation_digest_checks:framed(strlit "mark")YcqK=true.
Proof. vm_compute;auto. Qed.
Theorem YcqL {F}(s t:state 64 F)hp fp sp st pad frontier tmp mark ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yb5 s st pad frontier ->Ya s(strlit "tmp")tmp ->Ya s(strlit "mark")mark ->w2n tmp+32<=dimword 64 ->evaluate(YcqJ,s)=(Some(panSem.Return ret),t) ->YaH t mark fp sp/\Yb5 t st pad frontier/\ forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(YaE(discard "header_hash"[loc "parent";loc "tmp"])_ s t ret eq_refl Run)as(u&Hash&Rest).
destruct(Ycq2 s u(loc "parent")(loc "tmp")hp fp sp st pad frontier tmp M P O Sc Tmp Fit Hash)as(Pu&Su&Words).
destruct(YaE YcqK _ u t ret eq_refl Rest)as(v&Cmp&After).
destruct(YaE(discard "heap_release"[loc "mark"])_ v t ret eq_refl After)as(r&Release&Exit).
destruct(YNV _ _ _ _ _ _ _ Exit)as(_&End).
apply YbVU in End;subst t.
assert(C:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(proj1 M))).
destruct(Ydi u v(Some(strlit "eq")) (strlit "memeq")_ Cmp)as(pc&ls&sh&val&mid& (vs&_&L&_) &Eval&Frame&_).
rewrite C in L.
pose proof(Ycpw(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ C Eval)as Data.
assert(Same:Yx v=Yx u)by(exact(eq_trans(f_equal(@Yx F)Frame)Data)).
assert(Mv:Ya v(strlit "mark")mark)by(unfold Ya;rewrite(Ybf _ _ validation_digest_checks _ _ _ Cmp Logic.I),(proj1(YyN _ _ _ _ Hash));exact Mark).
destruct(YbVM _ _ mark(eq_trans(evaluate_code_invariant _ _ _ _ Cmp)C)Mv Release)as(_&Mem&Gr).
pose proof(f_equal fst Same)as Vm;pose proof(f_equal snd Same)as Vg;change(memory v=memory u)in Vm;change(globals v=globals u)in Vg.
destruct Pu as(_&Fp&Sp);destruct Su as(St&Pad&Geom).
split;[unfold YaH;change(globals(empty_locals r))with(globals r);rewrite Gr,Vg,!FLOOKUP_UPDATE;auto|split].
- unfold Yb5;change(globals(empty_locals r))with(globals r);rewrite Gr,Vg,!FLOOKUP_UPDATE;auto.
- intros a A B D;change(memory r a=memory s a);rewrite Mem,Vm;auto.
Qed.
End QaXf.
Module QaXg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP QaD QaZ QaN Qaj QaX QU Qdc QaY Qcm QaXc.
Import extra.
Import Qbl QaXf.
Definition YcqM:=match YcqI with DecCall _ _ _ _(Seq _(Seq _ p))=>p|_=>panLang.Skip end.
Definition YcqN:=match YcqM with Seq c _=>c|_=>panLang.Skip end.
Lemma YcqO {F} g p eid arg(s t:state 64 F):evaluate(If g(Seq p(Raise eid arg))panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|];try discriminate.
destruct(negb _);[intro Run;destruct(Ya1 _ _ _ _ Run)as(u&_&Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(FLOOKUP _ _),(eval u arg);try discriminate Bad;destruct(_&&_)%bool;discriminate Bad|rewrite(evaluate_eqn panLang.Skip);intro E;injection E as<-;reflexivity].
Qed.
Lemma YcqP {F} g eid arg tail(s t:state 64 F)ret:evaluate(Seq(If g(Seq(discard "heap_release"[loc "mark"])(Raise eid arg))panLang.Skip)tail,s)=(Some(panSem.Return ret),t) ->evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intro E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If _ _ _,s))as[[res|]u]eqn:B.
- injection E as -> ->;rewrite(evaluate_eqn(If _ _ _))in B;cbn[evaluate_body]in B.
destruct(eval s g)as[[[w]| |]|];try discriminate B.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip)in B;discriminate B].
destruct(YaE(discard "heap_release"[loc "mark"])_ _ _ _ eq_refl B)as(z&_&Bad).
rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(FLOOKUP _ _),(eval z arg);try discriminate Bad;destruct(_&&_)%bool;discriminate Bad.
- apply YcqO in B;subst;exact E.
Qed.
Theorem YcqQ {F}(s t:state 64 F)hp fp sp st pad frontier tmp mark ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yb5 s st pad frontier ->Ya s(strlit "tmp")tmp ->Ya s(strlit "mark")mark ->w2n tmp+32<=dimword 64 ->evaluate(YcqM,s)=(Some(panSem.Return ret),t) ->YaH t mark fp sp/\Yb5 t st pad frontier/\ forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(YaE YcqN _ s t ret eq_refl Run)as(u&Cmp&Rest).
pose proof(YcqP _ _ _ YcqJ u t ret Rest)as Tail.
destruct(Ydi s u(Some(strlit "eq")) (strlit "memeq")_ Cmp)as(pc&ls&sh&val&mid& (vs&_&L&_) &Eval&Frame&Loc).
rewrite(proj1 M)in L.
pose proof(Ycpw(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock s))mid _(proj1 M)Eval)as Data.
assert(Same:Yx u=Yx s)by(exact(eq_trans(f_equal(@Yx F)Frame)Data)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gr;change(memory u=memory s)in Mem;change(globals u=globals s)in Gr.
destruct(YcqL u t hp fp sp st pad frontier tmp mark ret(YI _ _ _ _ Cmp M)ltac:(unfold YaH;rewrite Gr;exact P)O ltac:(unfold Yb5;rewrite Gr;exact Sc)ltac:(unfold Ya;rewrite Loc;cbn[YEY];rewrite FLOOKUP_UPDATE;exact Tmp)ltac:(unfold Ya;rewrite Loc;cbn[YEY];rewrite FLOOKUP_UPDATE;exact Mark)Fit Tail)as(A&B&W).
split;[exact A|split;[exact B|intros;rewrite W by assumption;rewrite Mem;reflexivity]].
Qed.
End QaXg.
Module QaXh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ QJ Qaz Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP Qaa QaD QaN QaX QU Qdc Qa2 QaY Qcm.
Import extra.
Import QaXf QaXg Qbb QwB QaG9 Qf7 QaP QeT.
Definition YcqR:=match YcqI with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YcqS:prog 64:=discard "keccak256"[loc "tmp";Const(n2w 1);Op asm.Add[loc "tmp";Const(n2w 32)]].
Definition YcqT:=List.map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"].
Example empty_hash_keys key:List.In key YcqT ->call_global_check key(preserves_key key 8)YcqS=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
Theorem YcqU {F}(s t:state 64 F)hp fp sp st pad frontier tmp mark ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yb5 s st pad frontier ->Ya s(strlit "tmp")tmp ->Ya s(strlit "mark")mark ->w2n tmp+64<=dimword 64 ->evaluate(YcqR,s)=(Some(panSem.Return ret),t) ->YaH t mark fp sp/\Yb5 t st pad frontier/\ forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(YdE _ _ s t ret(fun a b v R=>Y2U(StoreByte(loc "tmp")(Const(n2w 192)))eq_refl a b _ R)Run)as(u&Store&Rest).
destruct(YaE YcqS YcqM u t ret eq_refl Rest)as(v&Hash&Tail).
destruct(YFR(loc "tmp")_ s u tmp(w2n tmp)1 Tmp ltac:(lia)Store)as(Lu&Gu&Byte).
assert(Mu:mapped u)by exact(YI _ _ _ _ Store M).
assert(Mv:mapped v)by exact(YI _ _ _ _ Hash Mu).
assert(Keys:forall key,List.In key YcqT ->FLOOKUP(globals v)key=FLOOKUP(globals s)key)by(intros key K;rewrite(YbP key _(@Qa2.YbL F key 8)YcqS(empty_hash_keys key K)u v _(proj1 Mu)Hash),Gu;reflexivity).
assert(Pv:YaH v hp fp sp)by(unfold YaH;rewrite !Keys by(simpl;auto);exact P).
assert(Sv:Yb5 v st pad frontier)by(unfold Yb5;rewrite !Keys by(simpl;auto 6);exact Sc).
assert(Lv:locals v=locals s)by(exact(eq_trans(Yh8 _ _ _ _ Hash)Lu)).
destruct(YcqQ v t hp fp sp st pad frontier tmp mark ret Mv Pv O Sv ltac:(unfold Ya;rewrite Lv;exact Tmp)ltac:(unfold Ya;rewrite Lv;exact Mark)ltac:(lia)Tail)as(A&B&W).
split;[exact A|split;[exact B|]];intros a High Low Old;rewrite W by assumption.
transitivity(memory u a);[|apply Byte;left;exact Old].
destruct Sc as(St&Pad&As&Ap&Gap&Room).
set(out:=(tmp+n2w 32)%w).
assert(Pos:w2n out=w2n tmp+32)by(unfold out;apply Yo;lia).
assert(Tu:Ya u(strlit "tmp")tmp)by(unfold Ya;rewrite Lu;exact Tmp).
apply(Ybw6 u v(loc "tmp")(Const(n2w 1))(Op asm.Add[loc "tmp";Const(n2w 32)])st pad out 1(proj1 Mu)ltac:(rewrite Gu;exact St)ltac:(rewrite Gu;exact Pad) (Ybh _ _ _ _ Tu)eq_refl ltac:(vm_compute;reflexivity)As Ap ltac:(pose proof(w2n_lt pad);lia)ltac:(pose proof(w2n_lt frontier);lia)ltac:(lia)Hash(Yi6 a(memory u a))).
- unfold YyR,Yiy,Yn5;cbn[cells Yi6];repeat split;intros b ->;lia.
- reflexivity.
Qed.
End QaXh.
Module QaXi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad QN QT QU QQ QJ Qak Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP Qad QaD Qdb QaN QaX QU Qa2 Qcm QhP.
Import extra.
Import Qd6 QaXh QfB Qak Qax.
Definition YcqV:=match find_binding(strlit "mark")YxF with Some p=>p|_=>panLang.Skip end.
Theorem YcqW {F}(s t:state 64 F)hp fp sp st pad frontier ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yb5 s st pad frontier ->evaluate(YcqV,s)=(Some(panSem.Return ret),t) ->YaH t hp fp sp/\Yb5 t st pad frontier/\ forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M P O Sc Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&mark&z&last&_&L&Read&Body& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)YOe L)as ->.
destruct(Ymd(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark(proj1 P)Read)as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&alloc&ps&sh&val&mid&end_&Args&Find&Allocate&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;change(code marked)with(code s)in Find;rewrite(proj1 M)in Find.
destruct(YAp _ _ _ _(dec_clock marked)mid hp fp sp val(proj1 M)P O Find Allocate)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YI _(set_locals ps(dec_clock marked))_ _ Allocate M).
assert(Tmp:Ya b(strlit "tmp")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mark:Ya b(strlit "mark")hp)by(unfold b,marked,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Sb:Yb5 b st pad frontier).
{ destruct Sc as(St&Pad&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid); [rewrite(Qa2.YbL(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ Find(set_locals ps(dec_clock marked))mid _(proj1 M)Allocate);exact St|rewrite(Qa2.YbL(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ Find(set_locals ps(dec_clock marked))mid _(proj1 M)Allocate);exact Pad]. }
set(next:=Yac hp(n2w 64))in*;change(w2n hp+64<=w2n next)in Fit.
destruct(YcqU b end_ next fp sp st pad frontier hp hp ret Mb Pm Om Sb Tmp Mark ltac:(pose proof(w2n_lt next);lia)Tail)as(A&B&W).
split;[exact A|split;[exact B|]];intros a High Low;change(memory end_ a=memory s a);rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaXi.
Module QaXj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP QaN QaX.
Import extra.
Import QeP Qab Qom.
Definition YcqX f:=bool_decide(f=strlit "u256_to_digits") ||bool_decide(f=strlit "digits_divmod").
Definition YQf(p:prog 64):=match p with panLang.Primitive _ _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Lemma YcqY {F} root(start:state 64 F)P p:YQf p=true ->YGB root start P p.
Proof. destruct p;try discriminate;intros _ s t r R E Good Init;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;try solve[injection E as<- <-;exact Init];destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as<- <-;exact Init. Qed.
Fixpoint fees_checked(depth:nat)(f:mlstring):bool:=if YcqX f||bool_decide(f=strlit "trap_with")then true else match depth with O=>false|S d=>match FLOOKUP Yi f with Some(_,(p,_))=>checked_frame_control YQf(fees_checked d)p|None=>false end end.
Definition digest_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "mark") &&bool_decide(f=strlit "heap_mark")|_=>false end.
Lemma YcqZ {F} root(start:state 64 F)P d:code start=Yi ->Yx5 root start P YcqX ->Yx5 root start P(fees_checked d).
Proof.
intros C Writes;induction d as[|d IH];intros f vs p ls rt Safe L;cbn[fees_checked]in Safe;destruct(YcqX f||bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply Bool.orb_true_iff in Leaf as[W|T];[exact(Writes _ _ _ _ _ W L)|apply bool_decide_spec in T;subst f;unfold lookup_code in L;rewrite YOK in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t ret R Run;exact(False_rect _(YQX _ _ _ Run))].
- discriminate Safe.
- destruct(FLOOKUP Yi f)as[[args[b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
intros s t ret R Run;exact(YNe root start P C YQf(fees_checked d)IH(YcqY root start P)b Safe s t _ R Run Logic.I).
Qed.
End QaXj.
Module QaXk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP QaD Qbp QaN QaX.
Import extra.
Import QeP Qaf Qab Qom QaXi QaXj.
Lemma Ycqa {F} (root:prog 64)(start:state 64 F)P:code start=Yi ->Yx5 root start P YcqX ->forall target u p s,caller_path digest_mark target u p s ->reached root start p s ->checked_frame_control YQf(fees_checked 9)(before_mark digest_mark p)=true ->P(Yl s) ->P(Yl u).
Proof.
intros C Writers target u p s Path;induction Path;intros Reach Safe Initial;[exact Initial| | |].
- apply IHPath;[eapply reached_child;[exact Reach|eapply dec_run;eassumption]| |exact Initial].
cbn[before_mark]in Safe;rewrite H in Safe;exact Safe.
- cbn[before_mark]in Safe;rewrite H in Safe;cbn[checked_frame_control YQf]in Safe;apply andb_true_iff in Safe as(A&B).
apply IHPath;[eapply reached_child;[exact Reach|eapply seq_right_run;eassumption]|exact B|].
eapply(YNe root start P C YQf(fees_checked 9) (YcqZ root start P 9 C Writers)(YcqY root start P)a A s mid None);[eapply reached_child;[exact Reach|apply seq_left_run]|exact H0|exact Logic.I|exact Initial].
- cbn[before_mark]in Safe;rewrite H in Safe;cbn[checked_frame_control YQf]in Safe;apply andb_true_iff in Safe as(A&B).
apply IHPath;[eapply reached_child;[exact Reach|eapply continuation_run;eassumption]|exact B|].
destruct H0 as(vs&Args&L&Cl);pose proof(YJ _ _ C _ _ Reach)as Code;rewrite Code in L.
eapply(YcqZ root start P 9 C Writers f vs pc ls rt A L(set_locals ls(dec_clock s))mid v);[eapply reached_child;[exact Reach|eapply bound_run with(rt:=rt);exists vs;rewrite Code;repeat split;assumption]|exact H1|exact Initial].
Qed.
Example installed_header_fee_prefix:prefix_target digest_mark[]YxF=Some YcqV/\ checked_frame_control YQf(fees_checked 9)(before_mark digest_mark YxF)=true.
Proof. vm_compute;auto. Qed.
End QaXk.
Module QaXl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP QaN QaX Qa2.
Import extra.
Import Qab Qom.
Import ProtectedGlobal Qa2.
Lemma Ycqb key:List.In key[strlit "keccak_st";strlit "keccak_pad"] ->call_global_check key(preserves_key key 14)(Yh guestFn_is_valid_versioned_hashes)=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
End QaXl.
Module QiE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad QN QT QU QQ Qac QG QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaJ QaR.
Open Scope N_scope.
Import QbE QaP QaS Qad Qcz QeA QaN Qaj QaX QU Qdc Qa2 QaY Q8I QaXd Qcm QaXc QhP Qac.
Import extra.
Import Qag QnJ QY ProtectedGlobal Qan Qg7 QaXe Qid QcG Qai QBf QaJ.
Theorem Ycqc {F}(start s sys:state 64 F)hdr lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YpZ s ->reached YpZ s(Yh guestFn_process_unchecked_system_transaction)sys ->YaK(w2n hdr)(globals s) ->Ycz s hdr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->exists t,reached QG.entry_call start Yr3 t/\reached YpZ s Yr3 t/\reached Yr3 t(Yh guestFn_process_unchecked_system_transaction)sys/\ Y7 t/\YaK(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) /\Ycz t hdr.
Proof.
intros M Base At Sys(floor&Ptr&Low&Cap)Tab Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YcqG F s sys(proj1 Ms)Sys)as(t&Path&End).
assert(To:reached YpZ s Yr3 t).
{ destruct Path as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&q5&t5&_&E5&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(YcqB start s lower M Base Prior Saved At ltac:(pose proof(Yay _ _ _ _ Sys);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(YcqA start s M Base At)as Scratch.
destruct allocated_hash_route as(U&Slot&Check&Pure).
pose proof(YmY _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(YlU[seq_second;binding_tail;seq_second;seq_second]Ycq5 _ _ _ _ _ Yr3 s b U(proj1 Ms)Al)as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YAp _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YI _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb5 b Yc2 Yc1 YG).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid); [rewrite(Qa2.YbL(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa2.YbL(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yac hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(Ycq2 b u(loc "hdr")(loc "bh")next fp sp Yc2 Yc1 YG hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]Ycq5 Ycq4 Yr3)by(exact(proj2(proj2 U))).
pose proof(YI _ _ _ _ Hash Mb)as Mu.
destruct(YfM _ _ _ _ _(Yts _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yx t=Yx u)by(rewrite<-Mg;exact(Ygj _ Ycpw _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
exists t;split;[exact(reached_trans _ _ _ _ _ _ At To)|split;[exact To|split;[exact End|split]]].
- exists next,fp,sp;split;[unfold YaH;rewrite Gt;exact Pu|exact Om].
- split.
+exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]].
+split;[exact Si|split;[exact Keep|]].
apply(Yqe s t hdr hdr Tab(N.le_refl _));[|rewrite(proj2(path_mapped _ _ _ _ Ms To));exact(eq_sym(proj2 Ms))|exact Keep].
rewrite Gt;transitivity(FLOOKUP(globals b)(strlit "bs")).
*exact(Yap _ _(proj1 block_pointer_after_init)(discard "header_hash"[loc "hdr";loc "bh"],b)(proj1 Mb)eq_refl _ _ Hash).
*change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
exact(Qa2.YbL(strlit "bs")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run).
Qed.
Theorem Ycqd {F}(start s sys:state 64 F)hdr lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YpZ s ->reached YpZ s(Yh guestFn_process_unchecked_system_transaction)sys ->YaK(w2n hdr)(globals s) ->Ycz s hdr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->exists t,reached QG.entry_call start Yr3 t/\reached Yr3 t(Yh guestFn_process_unchecked_system_transaction)sys/\ Y7 t/\YaK(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) /\Ycz t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(Ycqc start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)as(t&Reach&_&Path&Arenas&Credit&Si&Keep&Table).
exists t;exact(conj Reach(conj Path(conj Arenas(conj Credit(conj Si(conj Keep Table)))))).
Qed.
Theorem Ycqe {F}(start s sys:state 64 F)hdr lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YpZ s ->reached YpZ s(Yh guestFn_process_unchecked_system_transaction)sys ->YaK(w2n hdr)(globals s) ->Ycz s hdr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->exists t,reached QG.entry_call start Yr3 t/\reached Yr3 t(Yh guestFn_process_unchecked_system_transaction)sys/\ Y7 t/\YaK(w2n hdr)(globals t) /\Ycz t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(Ycqd start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)as(t&Reach&Path&Arenas&Fw&_&_&Result);exists t;auto 8.
Qed.
End QiE.
Module QiF.
Import Qan QbE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QQ Qac QG QJ Qak Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QbE QaP QaS QaD Qcz QeA QaN Qaj QcY QaX Q8I QaXc Qac.
Import extra.
Import Qag QnJ QY ProtectedGlobal Qid QcG.
Theorem Ycqf {F}(start b sys:state 64 F)hdr:mapped start ->reached QG.entry_call start Yr3 b ->reached Yr3 b(Yh guestFn_process_unchecked_system_transaction)sys ->Y7 b ->YaK(w2n hdr)(globals b) ->Ycz b hdr ->exists s,reached QG.entry_call start Yno s/\reached Yr3 b Yno s/\reached Yno s(Yh guestFn_process_unchecked_system_transaction)sys/\ Y7 s/\YaK(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\Ycz s hdr.
Proof.
intros M V Sys(hp&fp&sp&Ptr&Order) (floor&Hp&Low&High)Table;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(YcqH F b sys(proj1 Mb)Sys)as(s&Steps&End).
assert(To:reached Yr3 b Yno s).
{ destruct Steps as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct count_validation_path as(_&U&Slot&Spine&Pure).
pose proof(YmY _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(YlU[seq_second;seq_second;seq_second] (YkW "validate_header")_ _ _ _ _ Yno b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yak b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Init:Ycpp entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(Ycpx entry entry mid hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&Gr&Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YI _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (YkW "validate_header")Ycq1 Yno)by(exact(proj2 U)).
destruct(YfM _ _ _ _ _(Yts _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yx s=Yx mid)by(rewrite<-Mg;exact(Ygj no_reads YhD _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists s;split;[exact(reached_trans _ _ _ _ _ _ V To)|split;[exact To|split;[exact End|split]]].
- exists fin,fp,sp;split;[unfold YaH;rewrite Gl;exact Pf|exact Ofn].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[exact Si|split;[intros;rewrite Mem;apply Cells;lia|]].
apply(Yqe b s hdr hdr Table(N.le_refl _));[|rewrite(proj2(path_mapped _ _ _ _ Mb To));exact(eq_sym(proj2 Mb))|intros;rewrite Mem;apply Cells;lia].
rewrite Gl;exact(Yap _ _(proj1 block_pointer_after_init)(Yh guestFn_is_valid_versioned_hashes,entry)(proj1 Mb)eq_refl _ _ Run).
Qed.
Theorem Ycqg {F}(start b sys:state 64 F)hdr:mapped start ->reached QG.entry_call start Yr3 b ->reached Yr3 b(Yh guestFn_process_unchecked_system_transaction)sys ->Y7 b ->YaK(w2n hdr)(globals b) ->Ycz b hdr ->exists s,reached QG.entry_call start Yno s/\reached Yno s(Yh guestFn_process_unchecked_system_transaction)sys/\ Y7 s/\YaK(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\Ycz s hdr.
Proof.
intros M V Sys Arenas Floor Tab.
destruct(Ycqf start b sys hdr M V Sys Arenas Floor Tab)as(s&Reach&_&Path&A&Credit&Si&Keep&Table).
exists s;exact(conj Reach(conj Path(conj A(conj Credit(conj Si(conj Keep Table)))))).
Qed.
Theorem Ycqh {F}(start b sys:state 64 F)hdr:mapped start ->reached QG.entry_call start Yr3 b ->reached Yr3 b(Yh guestFn_process_unchecked_system_transaction)sys ->Y7 b ->YaK(w2n hdr)(globals b) ->Ycz b hdr ->exists s,reached QG.entry_call start Yno s/\reached Yno s(Yh guestFn_process_unchecked_system_transaction)sys/\ Y7 s/\YaK(w2n hdr)(globals s) /\Ycz s hdr.
Proof.
intros M V Sys A Floor Tab.
destruct(Ycqg start b sys hdr M V Sys A Floor Tab)as(t&Reach&Path&Arenas&Fw&_&_&Result);exists t;auto 8.
Qed.
End QiF.
Module QiJ.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QcG Qac QgU Qas QiI QiE QiF Qg7 QaD Qgb.
Theorem Ycqi input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists s hdr,reached QG.entry_call start Yno s/\reached Yno s(Yh guestFn_process_unchecked_system_transaction)sys/\ Y7 s/\YaK(w2n hdr)(globals s) /\Ycz s hdr.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcoY input ctxt s0 k sys D Sys)as(h&hdr&ret&fin&Bind&At&End&Floor&Produce).
specialize(Produce lower Cut Prior Saved).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
change(reached(Seq panLang.Skip YpZ)out(Yh guestFn_process_unchecked_system_transaction)sys)in End.
destruct(YcoB panLang.Skip YpZ out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s&Skip&Hit&Next).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ycqe start out sys hdr lower M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit)Next Floor Produce Prior Saved Cut)as(v&Visit&Rest&Av&Fv&Tv).
destruct(Ycqh start v sys hdr M Visit Rest Av Fv Tv)as(last&Reach&Tail&A&F&T).
exists last,hdr;auto 8.
Qed.
End QiJ.
Module QMz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ Qom.
Open Scope N_scope.
Import lemmas.
Import extra.
Import Qw4.
Section Workspace.
Context {F:Type} (root:prog 64) (start:state 64 F) (ws:N).
End Workspace.
End QMz.
Module QaXm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP QaN QaX Qa2.
Import extra.
Import Qab Qom QaXj QaXh.
Example digit_writer_keys f key:YcqX f=true ->List.In key YcqT ->preserves_key key 9 f=true.
Proof. unfold YcqX;intros A K;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst;destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
End QaXm.
Module QAV.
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
Import QN QT QQ QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms QG.
Import Qhi Qgq QY Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Qc5 Qp2 Qr1 QyK Qyw Qmp Qca QaT QaD QeE Qag Qfw QxC Qde QGe Qbk QGq QGr QGx Qfv QaN Qcm.
Import Qdh Qe2 Qac Qdp QaVn Qel.
Theorem Ycqj {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yh2=Some(ValWord(n2w 0)) ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists bs ws,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals t)Yh2=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Proof.
intros M Base Zero Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yg9 _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(YckL start u YP2 M Base Zero eq_refl Visit)as(ws&W&bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaE(Yl8(strlit "bs")80)YCc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytl u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Ysm _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YCc,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(Yap _ _ workspace_table_checked(YCc,mid)(proj1(YI _ _ _ _ Alloc Mu))eq_refl _ _ Init);cbn[snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.
End QAV.
Module QcV.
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
Import Qa8 Qbg QbN QbG Qgu Qaz Qak QQ QaV Qdk QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdh QAV Qlh Qel Qbg QaV QbN QaD.
Definition Ycqk {F}(s:state 64 F):=exists bs ws,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)Yh2=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Theorem Ycql input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->Ycqk st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkQ _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeB<>Call(Some(None,None))(strlit "state_init")YFD)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykw _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Ycqj start _ _ _ M(Yab _ _ _ D) (YG6 _ _ D)E Run).
Qed.
Example validation_after_init_checked:forallb(cut_entry Yd7(YkW "validate_header")YOC)(functions guestAst)=true/\ Yft Yd7(YkW "validate_header")YOC QG.entry_call=true/\ Yft Yd7(YkW "validate_header")YOC Yno=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycqm input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yno s ->Ycqk s.
Proof.
intros D start Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct validation_after_init_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc3 Yd7 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycql input ctxt s0 k st D Reach)as(bs&ws&B&W&Room).
pose proof(YJ _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B|].
split;[rewrite(proj2(Yaj _ _ workspace_table_checked YeB st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End QcV.
Module QaXn.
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
Import QZ Qaa QcG.
Lemma Ycqn {F}(s t:state 64 F)(bs hp next:word 64):Ycz s hp ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ycz t next.
Proof.
intros(owner&tab&B& (D&Slot) &Low&Gap&Fit&Empty)Ptr Grow G Dom Mem;rewrite Ptr in B;injection B as<-.
exists bs,tab;split;[rewrite G;exact Ptr|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Mem;[exact Slot|rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yj;rewrite Mem;[reflexivity|rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QaXn.
Module QiD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QQ Qac QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP QaS QaD QaN Qfv QaX Qa2 Qcm Qac.
Import extra.
Import QeP Qab Qom QaXi QaXj Qaf QaXh QaXm QaXn QcG Qan QnJ Qag QaXk.
Definition Ycqo {F}(s:state 64 F)(ws:word 64):=forall f(vs:list(panSem.v 64))pc ls sh,YcqX f=true ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->forall u v rv,reached YxF s pc u ->evaluate(pc,u)=(Some(panSem.Return rv),v) ->forall a,w2n ws+640<=w2n a ->memory v a=memory u a.
Theorem Ycqp {F}(s t:state 64 F)(hdr:word 64)ws hp fp sp ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->w2n hdr<=w2n hp ->Yb5 s Yc2 Yc1 YG ->Ycqo s ws ->evaluate(YxF,s)=(Some(panSem.Return ret),t) ->YaK(w2n hdr)(globals t) /\forall a,w2n ws+640<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Proof.
intros M Ptr Order Floor S Writes Run.
set(I:=fun u:state 64 F=>YaH u hp fp sp/\Yb5 u Yc2 Yc1 YG/\ forall a,w2n ws+640<=w2n a ->w2n a+8<=w2n hdr ->memory u a=memory s a).
assert(Writers:Yx5 YxF s I YcqX).
{ intros f vs pc ls sh H L u v val R E(P&Sc&Old).
assert(Keys:forall key,List.In key YcqT ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)by(intros key K;exact(Qa2.YbL key 9 f(digit_writer_keys f key H K)vs pc ls sh L u v _(YJ _ _(proj1 M)_ _ R)E)).
unfold I,YaH,Yb5 in*;change(globals(Yl v))with(globals v).
rewrite !Keys by(simpl;auto 6);split;[exact P|split;[exact Sc|]].
intros a Low High;change(memory v a=memory s a);rewrite(Writes _ _ _ _ _ H L _ _ _ R E a ltac:(lia));exact(Old _ Low High). }
destruct installed_header_fee_prefix as(Route&Check).
destruct(Yg9 _ _ _ _ Route _ _ _ _ _(reached_root YxF s)Run)as(u&last&Path&Reach&_&End).
destruct(Ycqa YxF s I(proj1 M)Writers _ _ _ _ Path(reached_root _ _)Check ltac:(unfold I;auto 6))as(Pu&Su&Old).
destruct(YcqW u last hp fp sp _ _ _ ret(path_mapped _ _ _ _ M Reach)Pu Order Su End)as(Pl&Sc&Keep).
destruct(Ysm _ _ _ _ _ Path _ _ End)as(z&Body&Data);rewrite Run in Body;injection Body as<-.
pose proof(f_equal snd Data)as G;change(globals t=globals last)in G.
pose proof(f_equal fst Data)as Mem;change(memory t=memory last)in Mem.
split;[exists hp;rewrite G;split;[exact(proj1 Pl)|split;[exact Floor|exact(proj1(proj2 Order))]]|].
intros a A Above U;rewrite Mem,Keep by lia;exact(Old a A U).
Qed.
Theorem Ycqq {F}(s t:state 64 F)hdr bs ws hp fp sp ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->w2n hdr<=w2n hp ->Yb5 s Yc2 Yc1 YG ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n ws+640<=w2n bs ->Ycz s hdr ->Ycqo s ws ->evaluate(YxF,s)=(Some(panSem.Return ret),t) ->YaK(w2n hdr)(globals t) /\Ycz t hdr.
Proof.
intros M Ptr Order Floor S B Room Tab Writes Run.
destruct(Ycqp s t hdr ws hp fp sp ret M Ptr Order Floor S Writes Run)as(H&Keep).
split;[exact H|apply(Ycqn s t bs hdr hdr Tab B(N.le_refl _))].
- exact(Yap _ _(proj1 block_pointer_after_init)(YxF,s)(proj1 M)eq_refl _ _ Run).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- destruct Tab as(bs' &tab&B' &Slot&Base&_);rewrite B in B';injection B' as<-.
intros a A U;apply Keep;lia.
Qed.
End QiD.
Module Qia.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo Qan QlJ Qcm Qlq QG Qke.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import QtB Qan QlJ Qcm QaD QBf Qsu.
Definition Ycqr:=YkW "validate_header".
Example early_validation_exclusion:forallb(YaG Ycqr YKB)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycqs {F} a b(s u:state 64 F):code s=Yi ->Ycqr(Seq a b)=false ->excludes_site Ycqr YKB a=true ->reached(Seq a b)s Yno u ->exists t,evaluate(a,s)=(None,t) /\reached b t Yno u.
Proof.
intros C Off Clean Path;destruct(Ya4 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[rewrite Eq in Off;discriminate Off|].
inversion Edge;subst;[pose proof(YaS _ _ early_validation_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem Ycqt {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Yno u ->Yb5 u Yc2 Yc1 YG.
Proof.
intros M Base Path;destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x Yno u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ycqs Ygu _ entry u C eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ycqs Yne _ a u Ca eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ycqs YnI _ b u Cb eq_refl eq_refl T2)as(c&Sponge&T3).
exact(Y9K entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End Qia.
Module QaXo.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qaz Qak QQ Qdk Qgj QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbo QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QcG Qbo Qac Qak QeS QgU QaD QiJ QiD QcV Qia Qel Qaz.
Theorem Ycqu input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists en out hdr ws,reached QG.entry_call start YxF en/\FLOOKUP(globals en)Yh2=Some(ValWord ws) /\ reached QG.entry_call start Yox out/\reached Yox out(Yh guestFn_process_unchecked_system_transaction)sys/\ (Ycqo en ws ->YaK(w2n hdr)(globals out) /\Ycz out hdr).
Proof.
intros D start Sys Cut Prior Saved.
destruct(Ycqi input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&Visit&Next& (hp&fp&sp&P&O) & (floor&Ptr&Low&High) &T).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(Ycqm input ctxt s0 k s D Visit)as(bs&ws&B&W&Room).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycqt start s M(Yab _ _ _ D)Visit)as Sc.
change(reached(Seq YIN Yox)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaS _ _(proj1 header_excludes_system)YIN _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YIN,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YxF,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YxF en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(Ykw _ _ _ _ Normal)]]. }
eexists en,_,hdr,ws;split;[exact At|split;[exact W|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
intro Words;exact(Ycqq en mid hdr bs ws hp fp sp rv Ms P O Low Sc B Room T Words Body).
Qed.
End QaXo.
Module QK8.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QEh QbJ.
Definition Ycqv:=match Ya7a with Seq(If(Cmp _(panLang.Load _ a)_)_ _)_=>a|_=>Const(n2w 0)end.
End QK8.
Module QMt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QN QU QaO Qaj QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycqw {F} key limit p:=forall(s t:state 64 F)base r,mapped s ->Ya s key base ->w2n base+limit<dimword 64 ->evaluate(p,s)=(r,t) ->forall a,w2n a<w2n base ->memory t a=memory s a.
Fixpoint lower_check key(leaf:prog 64->bool) (pure:mlstring->bool) (p:prog 64) :=if leaf p then true else match p with|Seq h t=>framed key h&&lower_check key leaf pure h&&lower_check key leaf pure t|If _ a b=>lower_check key leaf pure a&&lower_check key leaf pure b|Dec k _ _ t=>negb(bool_decide(key=k)) &&lower_check key leaf pure t|DecCall k _ f _ t=>negb(bool_decide(key=k)) &&pure f&&lower_check key leaf pure t|_=>false end.
Lemma Ycqx {F} key limit leaf pure: (forall p,leaf p=true ->@Ycqw F key limit p) -> @read_env F pure ->forall p,lower_check key leaf pure p=true ->@Ycqw F key limit p.
Proof.
intros Leaf Pure p;induction p;intro Q;cbn[lower_check]in Q;match type of Q with context[if leaf ?x then _ else _] =>destruct(leaf x)eqn:B;[exact(Leaf _ B)|]end;try discriminate Q.
all:intros st t base r M K Room E a Low;apply andb_true_iff in Q as(First&Last);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as<- <-;reflexivity];match type of E with context[if ?b then _ else _]=>destruct b end;[|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:Sub;injection E as<- <-.
apply Bool.negb_true_iff in First;assert(Ne:key<>m)by(intro Eq;assert(Bb:bool_decide(key=m)=true)by(apply bool_decide_spec;exact Eq);congruence).
match type of Sub with evaluate(_,?entry)=_=>eapply(IHp Last entry _ base _ M ltac:(unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact K)Room Sub _ Low)end.
- apply andb_true_iff in First as(Slot&Head).
destruct(evaluate(p1,st))as[o u]eqn:H.
pose proof(IHp1 Head _ _ _ _ M K Room H a Low)as Mem.
destruct o;[injection E as<- <-;exact Mem|].
rewrite(IHp2 Last u t base _(YI _ _ _ _ H M)ltac:(unfold Ya;rewrite(Ybf _ _ Slot _ _ _ H Logic.I);exact K)Room E a Low);exact Mem.
- destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity].
destruct(negb _);[eapply IHp1|eapply IHp2];eassumption.
- apply andb_true_iff in First as(Diff&Ok).
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;reflexivity].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[o u]eqn:H.
pose proof(Pure _ Ok _ _ _ _ L(set_locals ls(dec_clock st))_ _(proj1 M)H)as Data.
assert(Mem:memory u=memory st)by exact(f_equal fst Data).
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;apply equal_f;exact Mem].
destruct(_&&_)%bool;[|injection E as<- <-;apply equal_f;exact Mem].
destruct(evaluate(p,_))as[o vstate]eqn:T;injection E as<- <-.
match type of T with evaluate(_,?entry)=_=>set(child:=entry)in*end.
apply Bool.negb_true_iff in Diff;assert(Ne:key<>m)by(intro Eq;assert(Bb:bool_decide(key=m)=true)by(apply bool_decide_spec;exact Eq);congruence).
change(memory vstate a=memory st a);rewrite(IHp Last child vstate base _(YI _ _ _ _ H M)ltac:(unfold child,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact K)Room T a Low);apply equal_f;exact Mem.
Qed.
End QMt.
Module QM1.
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
Import QT QN QU QfW QEk QMt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition pt:=strlit "pt".
Definition Ycqy:prog 64:=Call(Some(None,None)) (strlit "ec_set_infinity") [Var Local pt].
Lemma Ycqz {F}:@Ycqw F pt 95 Ycqy.
Proof.
intros s t base r M K Room E a Low.
unfold Ycqy in E;rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval]in E.
unfold Ya in K;rewrite K in E;cbn[option.OPTION_BIND]in E.
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
assert(D:FLOOKUP Yi(strlit "ec_set_infinity")=Some([(pt,One)],(Yh guestFn_ec_set_infinity,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite D in L.
match type of L with(if ?test then _ else _)=_=>destruct test eqn:Shapes end.
2:discriminate L.
injection L as<- <- <-.
destruct(clock s=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(_,_))as[o u]eqn:H.
match type of H with evaluate(_,?entry)=_=>set(child:=entry)in*end.
assert(P:Ya child pt base)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Yc1F _ child u base o(or_introl eq_refl)M P ltac:(lia)H a Low)as Keep.
destruct o as[res|];[destruct res|];try destruct(negb _);injection E as<- <-;exact Keep.
Qed.
Definition Ycr0(p:prog 64):=match p with|Call(Some(None,None))f[Var Local k]=>bool_decide(f=strlit "ec_set_infinity") &&bool_decide(k=pt) |_=>false end.
Lemma Ycr1 p:Ycr0 p=true ->p=Ycqy.
Proof.
destruct p;cbn[Ycr0];try discriminate.
destruct o as[[[dest|][handler|]]|];try discriminate.
destruct l as[|x[|y ys]];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intro H;apply andb_true_iff in H as(A&B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Definition Ycr2(p:prog 64):bool:=stores_at_offsets pt 95 p|| (Ycr0 p||arithmetic_body(arithmetic_function 5)p).
Lemma Ycr3 {F} p:Ycr2 p=true ->@Ycqw F pt 95 p.
Proof.
unfold Ycr2;intros H;apply Bool.orb_true_iff in H as[Stores|Other].
- exact(Yc1D pt 95 p Stores).
- apply Bool.orb_true_iff in Other as[I|Pure].
+apply Ycr1 in I;subst p;apply Ycqz.
+intros s t base r M K Room E a Low.
exact(f_equal(fun x=>fst x a) (YTs _(@YtP F 5)_ Pure _ _ _(proj1 M)E)).
Qed.
Theorem Ycr4 {F}:@Ycqw F pt 95(Yh guestFn_ec_double).
Proof.
apply(Ycqx pt 95 Ycr2(arithmetic_function 5) (@Ycr3 F) (@YtP F 5)).
vm_compute;reflexivity.
Qed.
End QM1.
Module QDt.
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
Import QT QN QU QfW QEk QMt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QM1.
Definition Ycr5 {F} f:=forall(base:word 64)vs body ls sh,lookup_code Yi f(ValWord base::vs)=Some(body,(ls,sh)) ->FLOOKUP ls pt=Some(ValWord base) /\ @Ycqw F pt 95 body.
Lemma Ycr6 {F} key f es: @Ycr5 F f -> @Ycqw F key 95(Call(Some(None,None))f(Var Local key::es)).
Proof.
intros Fn s t base r M K Room E a Low.
rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval]in E;unfold Ya in K;rewrite K in E.
cbn[option.OPTION_BIND]in E;destruct(OPT_MMAP(eval s)es)as[vs|];[|injection E as<- <-;reflexivity].
cbn[option.OPTION_BIND]in E;rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock s=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:H;destruct(Fn _ _ _ _ _ L)as(Ptr&Frame).
pose proof(Frame(set_locals ls(dec_clock s))u base o M Ptr Room H a Low)as Keep.
destruct o as[res|];[destruct res|];try destruct(negb _);injection E as<- <-;exact Keep.
Qed.
Lemma Ycr7 f params(b:prog 64)rt:FLOOKUP Yi f=Some(params,(b,rt)) ->forall(vs:list(v 64))body ls sh,lookup_code Yi f vs=Some(body,(ls,sh)) ->body=b/\ ls=(FEMPTY|++list.ZIP(List.map fst params,vs)).
Proof.
intros D vs body ls sh L;unfold lookup_code in L;rewrite D in L.
match type of L with(if ?test then _ else _)=_=>destruct test end;[injection L as<- <- <-;auto|discriminate].
Qed.
Definition Ycr8 f:=bool_decide(f=strlit "ec_double") ||bool_decide(f=strlit "ec_set_affine").
Lemma Ycr9 {F} f:Ycr8 f=true ->@Ycr5 F f.
Proof.
intros Ok base vs body ls sh L;apply Bool.orb_true_iff in Ok as[Double|Affine].
- apply bool_decide_spec in Double;subst f.
assert(D:FLOOKUP Yi(strlit "ec_double")=Some([(pt,One)],(Yh guestFn_ec_double,One)))by(vm_compute;reflexivity).
destruct(Ycr7 _ _ _ _ D _ _ _ _ L)as(-> & ->).
split;[destruct vs;cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|apply Ycr4].
- apply bool_decide_spec in Affine;subst f.
set(wide:=Comb[One;One;One;One]).
assert(D:FLOOKUP Yi(strlit "ec_set_affine")=Some([(pt,One);(strlit "x",wide);(strlit "y",wide)],(Yh guestFn_ec_set_affine,One)))by(vm_compute;reflexivity).
destruct(Ycr7 _ _ _ _ D _ _ _ _ L)as(-> & ->).
split.
+destruct vs as[|v[|w rest]];cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
+intros s t ptr r M K Room E a Low;eapply(Yc1F _ _ _ _ _(or_intror eq_refl));eassumption||lia.
Qed.
Definition YcrA(p:prog 64):=match p with|Call(Some(None,None))f(Var Local k::es)=>bool_decide(k=pt) &&Ycr8 f|_=>false end.
Lemma YcrB {F} p:YcrA p=true ->@Ycqw F pt 95 p.
Proof.
destruct p;cbn[YcrA];try discriminate.
destruct o as[[[dest|][handler|]]|];try discriminate.
destruct l as[|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as(K&Ok);apply bool_decide_spec in K;subst;apply Ycr6,Ycr9,Ok.
Qed.
Definition YcrC p:=Ycr2 p||YcrA p.
Lemma YcrD {F} p:YcrC p=true ->@Ycqw F pt 95 p.
Proof. intro H;apply Bool.orb_true_iff in H as[A|B];[apply Ycr3,A|apply YcrB,B]. Qed.
Theorem YcrE {F}:@Ycqw F pt 95(Yh guestFn_ec_add_affine).
Proof.
apply(Ycqx pt 95 YcrC(arithmetic_function 5) (@YcrD F) (@YtP F 5)).
vm_compute;reflexivity.
Qed.
Theorem YcrF {F}:@Ycqw F pt 95(Yh guestFn_ec_to_affine).
Proof.
apply(Ycqx pt 95 YcrC(arithmetic_function 7) (@YcrD F) (@YtP F 7)).
vm_compute;reflexivity.
Qed.
End QDt.
Module QKV.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QbJ QE6 QJK.
Definition YcrG:=Seq YbTl Yaza.
Definition YcrH(off:N):exp 64:=Op asm.Add[Var Global(strlit "u256_ws");Const(n2w off)].
Lemma YcrI {F} (s:state 64 F)ws off:FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->eval s(YcrH off)=Some(ValWord(ws+n2w off)%w).
Proof.
intros W;cbn[YcrH eval OPT_MMAP];rewrite W.
change(Some(ValWord(ws+(n2w off+n2w 0))%w)=Some(ValWord(ws+n2w off)%w));rewrite(proj1 lemmas.WORD_ADD_0);reflexivity.
Qed.
End QKV.
Module QK9.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QU QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QKD QEh QbJ QK8 Qaj QcY QaO QBx.
Import lemmas.
Definition YcrJ(base:word 64)(i:N):=(base+n2w(8*i))%w.
Lemma YcrK {F}(s:state 64 F)base i:i<8 ->Ya s(strlit "p")base ->Ya s(strlit "n")(n2w(i+1)) ->eval s Ycqv=Some(ValWord(YcrJ base i)).
Proof.
intros B P Num;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7)by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];cbn[Ycqv Ya7a Yh guestFn_digits_len body eval OPT_MMAP];rewrite P,Num;reflexivity.
Qed.
Lemma YcrL {F}(s:state 64 F)base i w:i<8 ->Ya s(strlit "p")base ->Ya s(strlit "n")(n2w(i+1)) ->memaddrs s(YcrJ base i) ->memory s(YcrJ base i)=panSem.Word w ->w<>n2w 0 ->evaluate(Ya7a,s)=(Some(panSem.Return(ValWord(n2w(i+1)))),empty_locals s).
Proof.
intros B P Num Dom Cell Nz;pose proof(YcrK s base i B P Num)as A.
assert(Read:eval s(panLang.Load One Ycqv)=Some(ValWord w)).
{ cbn[eval];rewrite A;cbn[ValWord is_wf_shape];unfold mem_load;cbn[mem_load_f ValWord];destruct(classical_dec(pred_set.IN(YcrJ base i) (memaddrs s)))as[In|Out];[rewrite Cell;reflexivity|contradiction]. }
change Ya7a with(Seq(If(Cmp asm.NotEqual(panLang.Load One Ycqv)(Const(n2w 0)))(panLang.Return(Var Local(strlit "n")))Skip)(YxM(strlit "n"))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
assert(Test:eval s(Cmp asm.NotEqual(panLang.Load One Ycqv)(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ remember(panLang.Load One Ycqv)as expr in Read|- *;cbn[eval];rewrite Read;cbn[ValWord asm.word_cmp];rewrite bool_decide_eq_false_2 by exact Nz;reflexivity. }
rewrite Test,(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];rewrite Num;reflexivity.
Qed.
Definition YcrM:=While(positive_guard(strlit "n"))Ya7a.
Lemma YcrN {F}(s t:state 64 F)base i w n r:code s=Yi ->i<8 ->i<w2n n ->Ya s(strlit "p")base ->Ya s(strlit "n")n ->memaddrs s(YcrJ base i) ->memory s(YcrJ base i)=panSem.Word w ->w<>n2w 0 ->evaluate(YcrM,s)=(r,t) -> (r=None \/exists v,r=Some(panSem.Return v)) ->exists k,r=Some(panSem.Return(ValWord k)) /\i<w2n k.
Proof.
remember(clock s)as c;revert s n Heqc;induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s n ->C B Above P Num Dom Cell Nz E OK.
assert(G:eval s(positive_guard(strlit "n"))=Some(ValWord(n2w 1))).
{ cbn[positive_guard eval];rewrite Num;cbn[ValWord asm.word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64))with 0.
destruct(N.ltb_spec 0(w2n n));[reflexivity|lia]. }
unfold YcrM in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G,fix_clock_evaluate in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E.
destruct(clock s=?0)eqn:Cl;[injection E as<- <-;destruct OK as[Bad|[v Bad]];discriminate|apply N.eqb_neq in Cl].
destruct(evaluate(Ya7a,dec_clock s))as[[x|]u]eqn:Step.
- destruct(YazU(dec_clock s)u n x Num Step)as[->| ->];injection E as<- <-;[exists n;auto|destruct OK as[Bad|[v Bad]];discriminate].
- assert(Next:i+1<w2n n).
{ destruct(N.eq_dec(i+1)(w2n n))as[Eq|Diff];[|lia].
assert(Slot:Ya(dec_clock s)(strlit "n")(n2w(i+1)))by(rewrite Eq,n2w_w2n;exact Num).
rewrite(YcrL(dec_clock s)base i w B P Slot Dom Cell Nz)in Step;discriminate. }
pose proof(Ya7d(dec_clock s)n Num)as Delta;rewrite Step in Delta.
pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock u<=clock s-1)in Time.
apply(IH(clock u)ltac:(lia)u(n-n2w 1)%w eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)B).
+rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n n);lia].
+unfold Ya;rewrite(Ybf(strlit "p")Ya7a eq_refl _ _ _ Step Logic.I);exact P.
+exact Delta.
+rewrite(proj1(evaluate_invariants _ _ _ _ Step));exact Dom.
+pose proof(Ygj no_reads YhD Ya7a eq_refl(dec_clock s)u _ C Step)as Pure.
rewrite(f_equal fst Pure:memory u=memory(dec_clock s));exact Cell.
+exact Nz.
+exact E.
+exact OK.
Qed.
Theorem YcrO {F}(s t:state 64 F)base i w ret:code s=Yi ->i<8 ->Ya s(strlit "p")base ->Ya s(strlit "n")(n2w 8) ->memaddrs s(YcrJ base i) ->memory s(YcrJ base i)=panSem.Word w ->w<>n2w 0 ->evaluate(Yh guestFn_digits_len,s)=(Some(panSem.Return ret),t) ->exists k,ret=ValWord k/\ i<w2n k<=8.
Proof.
intros C B P Num Dom Cell Nz Run.
destruct(YazW s t(n2w 8)ret Num Run)as(k& -> &Hi).
exists k;split;[reflexivity|split;[|exact Hi]].
change(Yh guestFn_digits_len)with(Seq YcrM(panLang.Return(Const(n2w 0))))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YcrM,s))as[[r|]u]eqn:L.
- injection Run as -> ->.
destruct(YcrN s t base i w(n2w 8)_ C B B P Num Dom Cell Nz L(or_intror(ex_intro _ _ eq_refl)))as(v& [= ->] &V);exact V.
- destruct(YcrN s u base i w(n2w 8)_ C B B P Num Dom Cell Nz L(or_introl eq_refl))as(v&Bad&_);discriminate.
Qed.
End QK9.
Module QMQ.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QU QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 Qrd Qam QaH Qfv Qba QbJ QaO.
Import lemmas.
Import QK9 Qaa.
Definition YcrP i:exp 64:=let limb:=RField(i/2)(Var Local(strlit "a"))in if N.odd i then panLang.Shift ast.Lsr limb(Const(n2w 32))else Op asm.And[limb;Const(n2w 4294967295)].
Definition YcrQ i(p:prog 64):=match p with Seq(Store a _)_=>match Yzh(strlit "p")a with Some off=>off=?8*i|_=>false end|_=>false end.
Lemma YcrR i:i<8 ->exists a tail offsets,prefix_target(YcrQ i)[strlit "p";strlit "a"](Yh guestFn_u256_to_digits)=Some(Seq(Store a(YcrP i))tail) /\ Yzh(strlit "p")a=Some(8*i) /\fixed_stores(strlit "p")tail=Some offsets/\ forallb(fun j=> (8*i<?j) && (j<=?56))offsets=true.
Proof.
intro B;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7)by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];eexists;eexists;eexists;repeat split;reflexivity.
Qed.
Theorem YcrS {F}(s t:state 64 F)base i w ret:i<8 ->w2n base+64<=dimword 64 ->Ya s(strlit "p")base ->eval s(YcrP i)=Some(ValWord w) ->evaluate(Yh guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->memaddrs t(YcrJ base i) /\memory t(YcrJ base i)=panSem.Word w.
Proof.
intros B Room Base Value Run;destruct(YcrR i B)as(a&tail&offsets&Route&Addr&Stores&More).
destruct(Yg9 _ _ _ _ Route _ _ _ _ _(reached_root _ s)Run)as(u&last&Path&R&Slots&End).
destruct(Ysm _ _ _ _ _ Path _ _ End)as(orig&Total&Same);rewrite Run in Total;injection Total as<-.
destruct(YcY _ _ _ _ _ _ End)as(z&Write&Tail).
assert(P:Ya u(strlit "p")base)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Base).
assert(A:eval u(YcrP i)=Some(ValWord w)).
{ unfold YcrP in*;destruct(N.odd i);cbn[eval OPT_MMAP]in Value|- *;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Value. }
destruct(YbS _ _ _ _ _ _(YaeB _ _ _ _ _ Addr P)A Write)as(Dom&Written&_).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run)),<-(YbJ _ _ _ _ R);exact Dom|].
rewrite(f_equal fst Same:memory t=memory last).
assert(Pz:Ya z(strlit "p")base)by(unfold Ya;rewrite(Ybf(strlit "p")(Store a(YcrP i))eq_refl _ _ _ Write Logic.I);exact P).
rewrite(YaeE _ _ _ Stores z last base(YcrJ base i) (Some(panSem.Return ret))Pz);[exact Written| |exact Tail].
intros j In Eq;apply forallb_forall with(x:=j)in More;[|exact In];apply andb_true_iff in More as(Lt&Le);apply N.ltb_lt in Lt;apply N.leb_le in Le.
apply(f_equal w2n)in Eq;unfold YcrJ in Eq;rewrite !Yo in Eq by lia;lia.
Qed.
End QMQ.
Module QLj.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QU QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QbJ.
Import lemmas.
Import QK9 QMQ.
Definition YcrT j:=RField j(Var Local(strlit "a")):exp 64.
Lemma YcrU {F}(s:state 64 F)j x:j<4 ->eval s(YcrT j)=Some(ValWord x) ->eval s(YcrP(2*j))=Some(ValWord(n2w(w2n x mod 2^32))) /\ eval s(YcrP(2*j+1))=Some(ValWord(word_lsr x 32)).
Proof.
intros B V;assert(Shape:YcrP(2*j)=Op asm.And[YcrT j;Const(n2w 4294967295)] /\YcrP(2*j+1)=panLang.Shift ast.Lsr(YcrT j)(Const(n2w 32))).
{ assert(j=0 \/j=1 \/j=2 \/j=3)by lia;destruct H as[->|[->|[->| ->]]];split;reflexivity. }
destruct Shape as[-> ->];split;cbn[eval OPT_MMAP];rewrite V;[|reflexivity].
change(Some(ValWord(word_and x(n2w 4294967295)))=Some(ValWord(n2w(w2n x mod 2^32)))).
unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones;reflexivity.
Qed.
Lemma YcrV {F}(s:state 64 F)j x:j<4 ->eval s(YcrT j)=Some(ValWord x) ->x<>n2w 0 ->exists i w,i<8/\eval s(YcrP i)=Some(ValWord w) /\w<>n2w 0.
Proof.
intros J E Nz;destruct(YcrU s j x J E)as(Low&High).
destruct(decide(n2w(w2n x mod 2^32)=n2w 0:>word 64))as[Z|N].
- exists(2*j+1),(word_lsr x 32);split;[lia|split;[exact High|]];intro Hz.
apply(f_equal w2n)in Z,Hz;rewrite w2n_lsr in Hz;change(w2n(n2w 0:word 64))with 0 in Z,Hz.
rewrite w2n_n2w,N.mod_small in Z by(pose proof(N.mod_lt(w2n x)(2^32)ltac:(discriminate));change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in*;lia).
pose proof(N.div_mod(w2n x)(2^32)ltac:(discriminate))as Parts;apply Nz;rewrite<-(n2w_w2n x)at 1;f_equal;lia.
- exists(2*j),(n2w(w2n x mod 2^32));split;[lia|auto].
Qed.
Theorem YcrW {F}(s t:state 64 F)base j x ret:j<4 ->eval s(YcrT j)=Some(ValWord x) ->x<>n2w 0 ->w2n base+64<=dimword 64 ->Ya s(strlit "p")base ->evaluate(Yh guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->exists i w,i<8/\memaddrs t(YcrJ base i) /\memory t(YcrJ base i)=panSem.Word w/\w<>n2w 0.
Proof.
intros J E Nz Room P Run;destruct(YcrV s j x J E Nz)as(i&w&B&Value&Nonzero).
destruct(YcrS s t base i w ret B Room P Value Run);exists i,w;auto.
Qed.
End QLj.
Module QJT.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QbJ.
Definition YRj {F}(s:state 64 F)key:=exists j x,j<4/\eval s(RField j(Var Local key))=Some(ValWord x) /\x<>n2w 0.
End QJT.
Module QLT.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QbJ QJT QaX.
Definition YcrX:=Yh guestFn_u256_divmod.
Definition YcrY:=match YcrX with Seq g _=>g|_=>panLang.Skip end.
Definition YcrZ i:exp 64:=RField i(Var Local(strlit "b")).
Lemma Ycra {F}(s t:state 64 F):evaluate(YcrY,s)=(None,t) ->YRj s(strlit "b").
Proof.
change YcrY with(If(Cmp asm.Equal(Op asm.Or[YcrZ 0;YcrZ 1;YcrZ 2;YcrZ 3])(panLang.Const(n2w 0))) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip).
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
destruct(eval s(YcrZ 0))as[a|]eqn:A;[|discriminate E].
destruct(eval s(YcrZ 1))as[b|]eqn:B;[|discriminate E].
destruct(eval s(YcrZ 2))as[c|]eqn:C;[|discriminate E].
destruct(eval s(YcrZ 3))as[d|]eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0))as[->|X];[|exists 0,x;split;[lia|auto]].
destruct(decide(y=n2w 0))as[->|Y];[|exists 1,y;split;[lia|auto]].
destruct(decide(z=n2w 0))as[->|Z];[|exists 2,z;split;[lia|auto]].
destruct(decide(w=n2w 0))as[->|W];[|exists 3,w;split;[lia|auto]].
change(evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;lazymatch type of E with context[eval ?st ?ex]=>destruct(eval st ex)end;[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.
End QLT.
Module QLa.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QbJ QJT Qdb QaX QbE QLT QG QN.
Definition Ycrb:=match find_binding(strlit "r")YcrX with Some q=>q|_=>panLang.Skip end.
Definition Ycrc(p:prog 64):=match p with DecCall k _ f[_;Const w;Var Local b]_=>bool_decide(f=strlit "digits_divmod") &&bool_decide(k=strlit "r") &&bool_decide(b=strlit "b") &&bool_decide(w=n2w 8)|_=>false end.
Definition YrR:=[seq_second;binding_tail;seq_second;seq_second;declaration_tail;seq_second].
Example reached_pack_route:unique_route YrR Ycrc YcrX Ycrb/\ slot_route(strlit "b")YrR YcrX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycrd {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start Ycrb s ->YRj s(strlit "b").
Proof.
intros C At;destruct reached_pack_route as(U&Slot).
destruct(YeO _ _ _ _ _ _ U C At)as(v&V&Path).
pose proof(YmY _ _ _ _ _ _ _ U Slot(YJ _ _ C _ _ V)Path)as Same.
destruct Path as(q&u& [= <-] &Edge&_).
assert(Selected:evaluate(YcrY,v)=(None,u))by(inversion Edge;subst;assumption).
destruct(Ycra _ _ Selected)as(j&x&J&D&X).
exists j,x;split;[exact J|split;[cbn[eval]in D|- *;rewrite Same;exact D|exact X]].
Qed.
End QLa.
Module QaXp.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QaY QU QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QbJ QaB QE6 QbB QdP QfW Qaj QaO QhI QaH QaZ QED QBx QaP.
Local Lemma Ycre {F} key sh f es tail(s t:state 64 F)vs pc ls rt val mid:evaluate(DecCall key sh f es tail,s)=(None,t) ->OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->shape_of val=sh.
Proof.
intros R Args L D;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite Args,L in R;destruct(clock s=?0);[discriminate R|].
rewrite fix_clock_evaluate,D in R;destruct(_&&_)%bool eqn:Sh;[apply Bool.andb_true_iff in Sh as(X&_);apply bool_decide_spec in X;exact X|discriminate R].
Qed.
Definition Ycrf(q j:word 64):=YgW q j 8.
Theorem Ycrg {F}(s t:state 64 F)q j:code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "j")j ->0<w2n j ->evaluate(Seq(YxM(strlit "j"))Ya7l,s)=(None,t) ->Ya t(strlit "j")(j-n2w 1)%w/\Ya t(strlit "q")q/\ (exists k,Ya t(strlit "k")k) /\ forall addr,addr<>Ycrf q(j-n2w 1)%w ->memory t addr=memory s addr.
Proof.
intros C Q J Pos Run;destruct(Ya1 _ _ _ _ Run)as(u&Sub&Rest).
pose proof(Ya7h(strlit "j")Ya7l s t j None eq_refl J Run(or_introl eq_refl))as Jt.
destruct(YcZ _ _ _ _ Sub)as(value&Read& ->).
pose proof(Ya7g(strlit "j")s j J)as Ju;rewrite Sub in Ju.
set(u:=set_var(strlit "j")value s)in*.
assert(Qu:Ya u(strlit "q")q)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q).
destruct(Yhl _ _ _ _ _ _ _ Rest)as(vs&pc&ls&rt&val&z&end_&Args&L&D&Tail& ->).
assert(Shape:shape_of val=Comb[One;One])by(eapply Ycre;[exact Rest|exact Args|exact L|exact D]).
destruct(YIH val Shape)as[a[b ->]].
assert(Pure:Yx z=Yx u).
{ exact(YtP 5(strlit "div64by32")ltac:(vm_compute;reflexivity)vs pc ls rt ltac:(rewrite<-C;exact L) (set_locals ls(dec_clock u))z _ C D). }
lazymatch type of Tail with evaluate(_,?en)=_=>set(en_:=en)in*end.
destruct(Ya1 _ _ _ _ Tail)as(v&Store&Assign).
assert(Qe:Ya en_(strlit "q")q/\Ya en_(strlit "j")(j-n2w 1)%w)by(unfold en_,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Pair:FLOOKUP(locals en_)(strlit "qr")=Some(panSem.RStruct[ValWord a;ValWord b]))by(unfold en_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:eval en_(RField 0(local_arg "qr"))=Some(ValWord a))by(cbn[local_arg eval];rewrite Pair;reflexivity).
destruct(YbS _ _ _ _ _ _(Yvc en_(strlit "q")(strlit "j")q(j-n2w 1)%w 8(proj1 Qe)(proj2 Qe))A Store)as(_&_&Frame).
destruct(YcZ _ _ _ _ Assign)as(k&K& ->).
assert(Pv:FLOOKUP(locals v)(strlit "qr")=FLOOKUP(locals en_)(strlit "qr"))by(lazymatch type of Store with evaluate(?cmd,_)=_=>exact(Ybf(strlit "qr")cmd eq_refl _ _ _ Store Logic.I)end).
cbn[local_arg eval]in K;rewrite Pv,Pair in K;injection K as<-.
split;[exact Jt|split].
- unfold Ya;rewrite(Ybf(strlit "q") (Seq(YxM(strlit "j"))Ya7l)eq_refl _ _ _ Run Logic.I);exact Q.
- split;[exists b;unfold Ya,YcU;cbn[set_var set_locals locals];rewrite FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;reflexivity|].
intros addr Sep;change(memory v addr=memory s addr);rewrite Frame by exact Sep;change(memory z addr=memory s addr);rewrite(f_equal fst Pure:memory z=memory u);reflexivity.
Qed.
End QaXp.
Module QaXq.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QU QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QEh QbJ QED QBx QaP Q8V QaXp QdM QfC.
Import lemmas.
Lemma Ycrh q j addr:w2n q+8*w2n j+8<=w2n addr ->Ycrf q j<>addr.
Proof.
intros Hi Eq;pose proof(w2n_lt addr)as Fit;pose proof(Ybvg q(w2n j)ltac:(lia))as Pos.
rewrite n2w_w2n in Pos;unfold Ycrf in Eq;rewrite Eq in Pos;lia.
Qed.
Theorem Ycri {F}(s t:state 64 F)q j k addr:code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "j")j ->Ya s(strlit "k")k ->w2n q+8*w2n j<=w2n addr ->evaluate(Ya7k,s)=(None,t) -> (exists kw,Ya t(strlit "k")kw) /\memory t addr=memory s addr.
Proof.
remember(clock s)as fuel;revert s j k Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s j k ->C Q J K Room Run.
change Ya7k with(While(positive_guard(strlit "j"))(Seq(YxM(strlit "j"))Ya7l))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s _)as[[[v]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Active;[|injection Run as<-;split;[eauto|reflexivity]].
apply Bool.negb_true_iff in Active;destruct(Ya7c _ _ _ G ltac:(intro Eq;subst v;discriminate Active))as(w&Slot&Pos).
unfold Ya in Slot;rewrite J in Slot;injection Slot as<-.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
destruct(evaluate(Seq _ _,dec_clock s))as[[r|]u]eqn:Body.
- pose proof(YfQ(Seq(YxM(strlit "j"))Ya7l)eq_refl(dec_clock s)u _ Body)as Flow;destruct r;try contradiction;discriminate Run.
- destruct(Ycrg(dec_clock s)u q j C Q J Pos Body)as(Ju&Qu& (kw&Ku) &W).
assert(Decr:w2n(j-n2w 1)%w=w2n j-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n j);lia]).
pose proof(evaluate_clock _ _ _ _ Body)as Time;change(clock u<=clock s-1)in Time.
destruct(IH(clock u)ltac:(lia)u(j-n2w 1)%w kw eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)Qu Ju Ku ltac:(lia)Run)as(Out&Mem).
split;[exact Out|rewrite Mem;apply W;intro Eq;apply(Ycrh q(j-n2w 1)%w addr ltac:(lia));symmetry;exact Eq].
Qed.
End QaXq.
Module QaXr.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QaD QaY Qaz QU QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 Qam QbJ QE6 QbB QdP QaO QaH QED QaP Qac QaXq QdM Qa1 QGj.
Lemma Ycrj {F}(s t:state 64 F)q r m addr ret:code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "m")m ->w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(Yazo,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Above Sep E;destruct(returned_decl _ _ _ _ _ _ _ E)as(d&z&_&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(k&last& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st)in*end.
destruct(YaE Yazn _ h last ret eq_refl Body)as(b&Init&Tail).
destruct(YcZ _ _ _ _ Init)as(val&V& ->).
assert(val=ValWord m)by(unfold Yazn in*;cbn[eval local_arg]in V;unfold h in V;cbn[locals set_var set_locals]in V;rewrite !FLOOKUP_UPDATE,M in V;injection V as<-;reflexivity).
subst val;set(b:=set_var(strlit "j")(ValWord m)h)in*.
destruct(YdE Ya7k short_finish b last ret(fun a z v E=>YfQ Ya7k eq_refl a z _ E)Tail)as(u&Loop&End).
assert(Slots:Ya b(strlit "q")q/\Ya b(strlit "r")r/\Ya b(strlit "j")m/\Ya b(strlit "k")(n2w 0))by(unfold b,h,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Qb&Rb&Jb&Kb).
destruct(Ycri b u q m(n2w 0)addr C Qb Jb Kb Above Loop)as((kw&Ku) &Mem).
assert(Ru:Ya u(strlit "r")r)by(unfold Ya;rewrite(Ybf(strlit "r")Ya7k eq_refl _ _ _ Loop Logic.I);exact Rb).
destruct(YcY _ _ _ _ _ _ End)as(v&Write&Exit).
destruct(YbS u v(local_arg "r")(local_arg "k")r kw Ru Ku Write)as(_&_&Frame).
apply YbVU in Exit;subst last;change(memory v addr=memory s addr);rewrite Frame by congruence;exact Mem.
Qed.
Theorem Ycrk {F}(s t:state 64 F)q r m addr ret:code s=Yi ->Ya s(strlit "n")(n2w 1) ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "m")m ->w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(Yh guestFn_divmnu,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros C Nn Q R M Above Sep E;rewrite div_dispatch_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i&z& [= <-] &D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(j&last& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st)in*end.
assert(Slots:Ya h(strlit "n")(n2w 1) /\Ya h(strlit "q")q/\Ya h(strlit "r")r/\Ya h(strlit "m")m)by(unfold h,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Nh&Qh&Rh&Mh).
assert(G:eval h Yazm=Some(ValWord(n2w 1)))by(cbn[Yazm eval local_arg];rewrite Nh;reflexivity).
rewrite(evaluate_eqn Yazq)in Body;cbn[Yazq evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body.
destruct(evaluate(Yazo,h))as[[exit|]u]eqn:Branch.
- injection Body as -> ->;exact(Ycrj h last q r m addr ret C Qh Rh Mh Above Sep Branch).
- exfalso;exact(Yazr Yazo eq_refl h u Branch).
Qed.
End QaXr.
Module QaXs.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QaY Qaz QU QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QbJ QE6 QDt QaX QG QN QaXr.
Theorem Ycrl {F}(s t:state 64 F)q r m n addr:code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "mm")m ->Ya s(strlit "n")n ->0<w2n n<=w2n m ->w2n m<=8 ->w2n q+8*w2n m<=w2n addr ->r<>addr -> (forall en out ret,reached YZm s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->evaluate(YZm,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&mid&Args&L&Body&_& ->).
assert(Clock:clock s<>0)by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn YZm)in Bad;cbn[YZm evaluate_body]in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn[division_args List.map local_arg OPT_MMAP eval]in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u"))as[inp|]eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v"))as[den|]eqn:V;[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "divmnu")=Some(Yazg,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
assert(E:QJ.entry_call s(strlit "divmnu")division_args pc ls rt)by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn[division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(Ycr7 _ _ _ _ D _ _ _ _ L)as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:Ya en(strlit "q")q/\Ya en(strlit "r")r/\Ya en(strlit "m")m/\Ya en(strlit "n")n)by(unfold en,Ya;cbn[Yazg set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe&Re&Me&Ne).
destruct(N.eq_dec(w2n n)1)as[One|Many].
- assert(Eq:n=n2w 1)by(rewrite<-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(Ycrk en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.
End QaXs.
Module QaXt.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QQ QT QaN QaD Qaz QU QaP Qbb.
Local Opaque evaluate Yi.
Import QbJ QY QE6 QaX QN QaXq QfW QJK QaO QaXs Qw4 Qrd QdM.
Lemma Ycrm {F} key n tail(s t:state 64 F)base addr ret:key<>strlit "i" ->n<dimword 64 ->Ya s key base ->w2n base+8*n<=w2n addr ->evaluate(Seq(YaeF key n)tail,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(YaeF key n,s)=(None,u) /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\memory u addr=memory s addr.
Proof.
intros Diff Small P Above Run.
destruct(YdE _ _ _ _ _(fun a z v E=>YfQ(YaeF key n)eq_refl a z _ E)Run)as(u&Clear&Tail).
exists u;split;[exact Clear|split;[exact Tail|]];eapply(YaeG key n s u addr None Diff Small);[|exact Clear].
intros q i Q I;unfold Ya in Q;rewrite P in Q;injection Q as<-;intro Eq;apply(Ycrh base i addr ltac:(lia));symmetry;exact Eq.
Qed.
Definition YWI {F}(s:state 64 F)q r m n:=Ya s(strlit "q")q/\Ya s(strlit "r")r/\Ya s(strlit "mm")m/\Ya s(strlit "n")n.
Lemma Ycrn {F} p(s t:state 64 F)q r m n: (forall key,List.In key[strlit "q";strlit "r";strlit "mm";strlit "n"] ->framed key p=true) ->evaluate(p,s)=(None,t) ->YWI s q r m n ->YWI t q r m n.
Proof. intros Safe E(Q&R&M&Nn);unfold YWI,Ya;repeat split;lazymatch goal with|- FLOOKUP _ ?k=_=>rewrite(Ybf k p(Safe k ltac:(simpl;auto))s t None E Logic.I);assumption end. Qed.
Theorem Ycro {F}(s t:state 64 F)q r m n addr ret:mapped s ->YWI s q r m n ->0<w2n n<=w2n m ->w2n m<=8 ->w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr -> (forall en out rv,reached division_tail s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(YaE YbTb _ s t ret eq_refl Run)as(a&Reset&Rest).
assert(L1:YWI a q r m n)by(eapply(Ycrn YbTb s a q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(YTs _(YtP 4)YbTb eq_refl s a _(proj1 M)Reset)as Ga.
assert(Ma:mapped a)by exact(YI _ _ _ _ Reset M).
destruct(Ycrm(strlit "r")8 _ a t r addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1(proj2 L1))Rroom Rest)as(b&Clear&Body&W).
assert(L2:YWI b q r m n)by(eapply(Ycrn YbTc a b q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2)as(Qb&Rb&Mb&Nb);pose proof(YI _ _ _ _ Clear Ma)as MapB.
destruct(YaE YZm Yazf b t ret eq_refl Body)as(v&Divide&Finish).
assert(Reach:reached division_tail s YZm b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(Ycrl b v q r m n addr(proj1 MapB)Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia) (fun en out rv R=>Multi en out rv(reached_trans _ _ _ _ _ _ Reach R))Divide)as D.
pose proof(YTs _(YtP 4)Yazf ltac:(vm_compute;reflexivity)v t _(eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB))Finish)as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.
End QaXt.
Module QaXu.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QQ QT QaN QU QaP Qbb.
Local Opaque evaluate Yi.
Import QbJ QY QE6 QaX QN QfW QJK Qw4 QaXt Qa1.
Theorem Ycrp {F}(s t:state 64 F)q r m n addr ret:mapped s ->YWI s q r m n ->0<w2n n ->w2n m<=8 ->w2n q+128<=w2n addr ->w2n r+64<=w2n addr -> (forall en out rv,reached scan_suffix s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n<=w2n m ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite YaO0 in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i&last& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st)in*end.
assert(Lh:YWI h q r m n)by(unfold h,YWI,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(Ycrm(strlit "q")16 _ h last q addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1 Lh)Qroom Body)as(g&Clear&GE&ClearMem).
assert(Lg:YWI g q r m n)by(eapply(Ycrn YbTa h g q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(YI _ h g _ Clear M)as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last))in GE.
rewrite(evaluate_eqn(Seq _ _))in GE;cbn[evaluate_body]in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g))as[[exit|]u]eqn:Guard.
- injection GE as -> ->;pose proof(YTs _(YtP 4)shorter ltac:(vm_compute;reflexivity)g last _(proj1 Mg)Guard)as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(YbTf g u m n(conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg)))))Guard)as(-> &Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite YaO0;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(Ycro g last q r m n addr ret Mg Lg(conj Pos Le)Cap ltac:(lia)Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv(reached_trans _ _ _ _ _ _ Reach R)Q Rem Mm Nn);lia||assumption.
Qed.
End QaXu.
Module QNi.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QaY Qaz QU Qax QaP Qbb.
Local Opaque evaluate Yi.
Import QKD QbJ QE6 QDt QaX QG QN Qaa QJK Qw4 Qrd Qaj QcY Qax QJT QLj QK9.
Lemma Ycrq {F}(s t:state 64 F)ptr addr:code s=Yi ->Ya s(strlit "v")ptr ->YRj s(strlit "d") ->w2n ptr+64<=w2n addr ->evaluate(YbTl,s)=(None,t) ->memory t addr=memory s addr/\exists i w,i<8/\memaddrs t(YcrJ ptr i) /\memory t(YcrJ ptr i)=panSem.Word w/\w<>n2w 0.
Proof.
intros C V(j&limb&J&Read&Nz)Room Pack.
destruct(YbM _ _ _ _ _ Pack Logic.I)as(vs&pc&ls&sh&ret&z&Args&L&Run&_& ->).
cbn[OPT_MMAP eval local_arg]in Args;rewrite V in Args;destruct(FLOOKUP(locals s)(strlit "d"))as[den|]eqn:Ord;[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(Ycr7 _ _ _ _ D _ _ _ _ L)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(P:Ya child(strlit "p")ptr)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- apply(YaeE(strlit "p")_ _ digit_offsets child z ptr addr(Some(panSem.Return ret))P);[|exact Run].
intros off In Eq;assert(off<=56)by(cbn in In;intuition lia);pose proof(w2n_lt addr);apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia.
- apply(YcrW child z ptr j limb ret J);[|exact Nz|pose proof(w2n_lt addr);lia|exact P|exact Run].
cbn[eval]in Read;rewrite Ord in Read;unfold child,YcrT;cbn[eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read.
Qed.
Lemma Ycrr {F}(s t:state 64 F)key ptr len tail p n ret:code s=Yi ->Ya s(strlit ptr)p ->eval s len=Some(ValWord n) ->evaluate(YazZ key ptr len tail,s)=(Some(panSem.Return ret),t) ->exists w mid last,w2n w<=w2n n/\Yx mid=Yx s/\ (forall i digit,n=n2w 8 ->i<8 ->memaddrs s(YcrJ p i) ->memory s(YcrJ p i)=panSem.Word digit ->digit<>n2w 0 ->i<w2n w) /\ reached(YazZ key ptr len tail)s tail(set_var(strlit key)(ValWord w)(set_locals(locals s)mid)) /\ evaluate(tail,set_var(strlit key)(ValWord w)(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C P Nn Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&mid&last&Args&L&Scan&Next& ->).
assert(Entry:QJ.entry_call s(strlit "digits_len")[local_arg ptr;len]body ls rt).
{ exists vs;split;[exact Args|split;[exact L|]];intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn(YazZ key ptr len tail))in Bad;cbn[YazZ evaluate_body]in Bad;rewrite Args,L,Zero in Bad;discriminate Bad. }
cbn[OPT_MMAP]in Args;change(eval s(local_arg ptr)=Some(ValWord p))in P;rewrite P,Nn in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_digits_len,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(Ycr7 _ _ _ _ D _ _ _ _ L)as(-> & ->).
lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Slots:Ya en(strlit "p")p/\Ya en(strlit "n")n)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Slots as(Pe&Ne);destruct(YazW en mid n val Ne Scan)as(w& -> &Bound).
exists w,mid,last;split;[exact Bound|split;[exact(Ygj no_reads YhD(Yh guestFn_digits_len)eq_refl en mid _ C Scan)|split]].
- intros i digit Eq I Dom Cell Nz;rewrite Eq in Ne;destruct(YcrO en mid p i digit _ C I Pe Ne Dom Cell Nz Scan)as(x& [= <-] &X);lia.
- split;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Scan|reflexivity|change(One=rt);unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;congruence]]|auto].
Qed.
End QNi.
Module QaXv.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QQ QT QaN QaD QaY QU QaP Qbb.
Local Opaque evaluate Yi.
Import QbJ QY QE6 QKV QaX QN QJK Qw4 QaXt QaXu QJT QNi Qac.
Definition Ycrs {F} root(s:state 64 F)q r addr:=forall en out ret m n,reached root s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n<=w2n m ->w2n m<=8 ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr.
Theorem Ycrt {F}(s t:state 64 F)q r v u m addr ret:mapped s ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "v")v ->Ya s(strlit "u")u ->Ya s(strlit "m")m ->YRj s(strlit "d") ->w2n m<=8 ->w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->w2n v+64<=w2n addr ->Ycrs YcrG s q r addr ->evaluate(YcrG,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Q Rem V U Mm Nz Cap Qroom Rroom Vroom Multi Run.
destruct(YaE YbTl Yaza s t ret eq_refl Run)as(a&Pack&Pair).
destruct(Ycrq s a v addr(proj1 M)V Nz Vroom Pack)as(Mem&i&digit&I&Dom&Cell&Nonzero).
pose proof(Yh8 _ _ _ _ Pack)as La;pose proof(YI _ _ _ _ Pack M)as Ma.
assert(Va:Ya a(strlit "v")v)by(unfold Ya;rewrite La;exact V).
destruct(Ycrr a t "n" "v" (panLang.Const(n2w 8))_ v(n2w 8)ret(proj1 Ma)Va eq_refl Pair)as(n&mid&z&Nbound&Mg&Positive&Nsite&Tail&End).
specialize(Positive i digit eq_refl I Dom Cell Nonzero).
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ Ma Nsite)).
assert(Bm:Ya b(strlit "m")m/\Ya b(strlit "u")u)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
destruct Bm as(Bm&Bu).
destruct(Ycrr b z "mm" "u" (local_arg "m")scan_suffix u m ret(proj1 Mb)Bu Bm Tail)as(mm&mid2&last&Mbound&Mg2&_&Msite&End2&Ez).
lazymatch type of End2 with evaluate(_,?en)=_=>set(c:=en)in*end.
assert(MapC:mapped c)by(exact(path_mapped _ _ _ _ Mb Msite)).
assert(Lc:YWI c q r mm n)by(unfold YWI,c,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
assert(Reach:reached YcrG s scan_suffix c)by(eapply reached_trans;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]|exact Nsite]|exact Msite]).
rewrite End,Ez,(Ycrp c last q r mm n addr ret MapC Lc ltac:(lia)ltac:(lia)Qroom Rroom).
- change(memory mid2 addr=memory s addr);rewrite(f_equal fst Mg2:memory mid2=memory b);change(memory mid addr=memory s addr);rewrite(f_equal fst Mg:memory mid=memory a);exact Mem.
- intros en out rv R Qe Re Me Ne B;exact(Multi en out rv mm n(reached_trans _ _ _ _ _ _ Reach R)Qe Re Me Ne B ltac:(lia)).
- exact End2.
Qed.
End QaXv.
Module QaXw.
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
Import QU QN QT.
Open Scope N_scope.
Import asm.
Import Qa1N Qa1P.
Local Opaque evaluate.
Definition Ycru {F}(key:mlstring)(m n:word 64)(lo hi:N)(s:state 64 F):=code s=Yi/\Ya s(strlit "m")m/\Ya s(strlit "n")n/\ forall w,Ya s key w ->lo<=w2n w<=hi.
Definition Ycrv key(g:exp 64):(N*N):=match g with|Cmp asm.Lower(panLang.Const z)(Var Local k)=>if decide(z=n2w 0/\k=key)then(1,16)else(0,16) |Cmp asm.Lower(Var Local k)(Var Local bound)=>if decide(k=key/\(bound=strlit "m" \/bound=strlit "n"))then(0,8)else(0,16) |_=>(0,16)end.
Lemma Ycrw {F}(s:state 64 F)key m n lo hi g w:w2n m<=8 ->w2n n<=8 ->hi<=16 ->Ycru key m n lo hi s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->let '(l,h):=Ycrv key g in Ycru key m n(N.max lo l)(N.min hi h)(dec_clock s).
Proof.
intros M N H(C&Mm&Nn&R)G Nz.
assert(Default:Ycru key m n(N.max lo 0)(N.min hi 16)(dec_clock s)).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros v V;destruct(R _ V);lia. }
unfold Ycrv;destruct g;try exact Default.
destruct c;try exact Default;destruct g1;try exact Default.
- destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & ->)|];[|exact Default].
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(Ya s key a)in A;destruct(R _ A)as(L&U).
cbn[eval]in G;rewrite A in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 0:word 64))with 0 in G.
destruct(N.ltb_spec 0(w2n a));[lia|injection G as<-;contradiction].
- destruct v;try exact Default;destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & [->| ->])|];try exact Default.
all:split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(Ya s key a)in A;destruct(R _ A)as(L&U);cbn[eval]in G;rewrite A in G;rewrite Mm in G||rewrite Nn in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;lazymatch type of G with context[(w2n a<? ?v)%N]=>destruct(N.ltb_spec(w2n a)v)end;[lia|injection G as<-;contradiction].
Qed.
End QaXw.
Module QaXx.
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
Import QU QT.
Open Scope N_scope.
Import asm.
Import Qa1N QaO Qa1P.
Local Opaque evaluate.
Import QaXw QaVe QaVf Qav.
Section Flow.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(Ycru(F:=F)key m n).
Definition Ycrx p l h:=if framed key p then St l h else St 0 16.
Definition Ycry p l h:=Ycjf p(St l h) (Ycrx p l h) (St 0 16).
Lemma Ycrz l h s:h<=16 ->St l h s ->St 0 16 s.
Proof. intros Cap(C&M&Nn&V);split;[exact C|split;[exact M|split;[exact Nn|]]];intros w H;destruct(V _ H);lia. Qed.
Lemma Ycs0 p l h s:h<=16 ->Ycrx p l h s ->St 0 16 s.
Proof. unfold Ycrx;destruct(framed key p);intros H S;[apply(Ycrz l h s H S)|exact S]. Qed.
Lemma Ycs1 p l h:Ycjf p(St l h)(St 0 16)(St 0 16) ->Ycry p l h.
Proof.
intros(Post&Obs);split;[|exact Obs];intros s t H E;pose proof(Post _ _ H E)as W.
unfold Ycrx;destruct(framed key p)eqn:Frame;[|exact W].
destruct W as(C&M&Nn&_);destruct H as(_&_&_&R);split;[exact C|split;[exact M|split;[exact Nn|]]].
intros a A;apply R;unfold Ya in*;rewrite<-(Ybf _ _ Frame _ _ _ E Logic.I);exact A.
Qed.
Lemma Ycs2 p l h:framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->forall s t,St l h s ->evaluate(p,s)=(None,t) ->St l h t.
Proof.
intros K M Nn s t(C&Mm&N&R)E;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
split;[unfold Ya;rewrite(Ybf _ _ M _ _ _ E Logic.I);exact Mm|].
split;[unfold Ya;rewrite(Ybf _ _ Nn _ _ _ E Logic.I);exact N|].
intros a A;apply R;unfold Ya in*;rewrite<-(Ybf _ _ K _ _ _ E Logic.I);exact A.
Qed.
Lemma Ycs3 p l h:excludes_site Ycjl Ycjm p=true ->framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->Ycry p l h.
Proof.
intros Ex K M Nn;unfold Ycry,Ycrx;rewrite K;apply Ycjn;[exact Ex|intros s H;exact(proj1 H)|exact(Ycs2 p l h K M Nn)].
Qed.
Lemma counter_store a e l h:h<=16 ->Ycry(panLang.Store a e)l h.
Proof. intro Cap;apply Ycjo;[intros s;apply(Ycrz l h s Cap)|apply Ycs2;reflexivity]. Qed.
Lemma Ycs4 a b l h:h<=16 ->Ycry a l h ->Ycry b(if framed key a then l else 0)(if framed key a then h else 16) ->Ycry(Seq a b)l h.
Proof.
intros Cap A B;apply Ycs1;eapply Ycjh;[exact A|].
destruct(framed key a)eqn:K;unfold Ycrx at 1;rewrite K.
- refine(Ycjg b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(Ycs0 b l h s Cap Q)].
- refine(Ycjg b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(Ycs0 b 0 16 s(N.le_refl _)Q)].
Qed.
End Flow.
End QaXx.
Module QaXy.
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
Import QU QT.
Open Scope N_scope.
Import asm.
Import Qa1N Qa1P.
Local Opaque evaluate.
Import QaXw QaAA QaZ.
Definition Ycs5 {F} (key:mlstring)(m n:word 64)l h(e:exp 64):=forall(s:state 64 F)w,Ycru key m n l h s ->eval s e=Some(ValWord w) ->w2n w<=16.
Lemma Ycs6 {F} key m n l h:@Ycs5 F key m n l h(panLang.Const(n2w 0)).
Proof. intros s w _[= <-];change(0<=16);lia. Qed.
Lemma Ycs7 {F} key m n l h k: (k=strlit "m" \/k=strlit "n") ->w2n m<=8 ->w2n n<=8 ->@Ycs5 F key m n l h(Var Local k).
Proof. intros[-> | ->]M N s w(_&Mm&Nn&_)E;cbn[eval]in E;rewrite Mm in E||rewrite Nn in E;injection E as<-;lia. Qed.
Lemma Ycs8 {F} key m n l h k: ((k=key/\0<l/\h<=16) \/(k=strlit "m" /\1<=w2n m<=8) \/(k=strlit "n" /\1<=w2n n<=8)) -> @Ycs5 F key m n l h(Op asm.Sub[Var Local k;panLang.Const(n2w 1)]).
Proof.
intros Bound s w(_&M&Nn&K)E.
cbn[eval extra.OPT_MMAP]in E;destruct(FLOOKUP(locals s)k)as[[[a]| |]|]eqn:A;try discriminate E;injection E as<-.
assert(Fit:1<=w2n a<=16).
{ destruct Bound as[(-> &L&H)|[(-> &L)|(-> &L)]].
- destruct(K a A);lia.
- change(Ya s(strlit "m")a)in A;unfold Ya in M,A;rewrite M in A;injection A as<-;lia.
- change(Ya s(strlit "n")a)in A;unfold Ya in Nn,A;rewrite Nn in A;injection A as<-;lia. }
change(w2n(a-n2w 1)%w<=16);rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n a);lia].
Qed.
Lemma Ycs9 {F} key m n l h:h<16 ->@Ycs5 F key m n l h(increment key(n2w 1)).
Proof.
intros H s w(_&_&_&Range)E;cbn[increment eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals s)key)as[[[a]| |]|]eqn:A;try discriminate E;injection E as<-;destruct(Range a A)as(_&Cap).
rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.le_trans with(w2n a+1);[apply N.Div0.mod_le|lia].
Qed.
Lemma YcsA {F} key m n l h:w2n n<=w2n m<=8 ->@Ycs5 F key m n l h QaAA.count_expr.
Proof.
intros MN s w(_&M&Nn&_)E;change(eval s(Op asm.Add[Op asm.Sub[Var Local(strlit "m");Var Local(strlit "n")];panLang.Const(n2w 1)])=Some(ValWord w))in E;cbn[eval extra.OPT_MMAP]in E;rewrite M,Nn in E.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some(ValWord w))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
rewrite count_value;[lia|lia|change(w2n m+1<18446744073709551616);lia].
Qed.
End QaXy.
Module QaXz.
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
Import QU QT.
Open Scope N_scope.
Import asm.
Import Qa1N QbB Qa1P.
Local Opaque evaluate.
Import QaXw QaXy QaXx QaVf QaB.
Section Scopes.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(Ycru(F:=F)key m n).
Local Abbreviation Aud:=(Ycry(F:=F)key m n).
Lemma YcsB(s t:state 64 F)name v l h:name<>strlit "m" ->name<>strlit "n" ->name<>key ->code t=code s ->St l h s ->St l h(set_var name v(set_locals(locals s)t)).
Proof.
intros Nm Nn Nk C(Cs&M&Nw&R).
split;[exact(eq_trans C Cs)|];unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);congruence||auto.
Qed.
Lemma YcsC(s t:state 64 F)name l h:name<>strlit "m" ->name<>strlit "n" ->h<=16 ->St l h s ->St 0 16 t ->St 0 16(YcU s t name).
Proof.
intros Nm Nn Cap(Cs&M&Nw&R)(Ct&Mt&Nt&Rt);split;[exact Ct|].
split;[exact(Ycw s t name _ _ Nm Mt)|split;[exact(Ycw s t name _ _ Nn Nt)|]].
intros w W;unfold Ya,YcU in W;cbn[set_locals locals]in W;unfold res_var in W.
destruct(FLOOKUP(locals s)name)eqn:Old;rewrite FLOOKUP_UPDATE in W||rewrite DOMSUB_FLOOKUP_THM in W;destruct(decide _)as[Eq|Ne];try solve[apply Rt;exact W|discriminate W].
subst name;injection W as W;rewrite W in Old;destruct(R _ Old);lia.
Qed.
Lemma YcsD name sh e b l h:name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->Aud b l h ->Aud(Dec name sh e b)l h.
Proof.
intros Nm Nn Nk Cap Body;apply Ycs1.
eapply Ycjp;[intros;eapply(YcsB _ _ name);eauto|exact Body|].
intros s t H T;apply(YcsC s t name l h Nm Nn Cap H);exact(Ycs0 key m n b l h t Cap T).
Qed.
Lemma YcsE name sh f args b l h:name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->Ycjm f=true ->Aud b l h ->Aud(DecCall name sh f args b)l h.
Proof.
intros Nm Nn Nk Cap Read Body;apply Ycs1.
eapply Ycjq;[exact Read|intros s H;exact(proj1 H)| |exact Body|].
- intros s vs pc ls rt v z H _ E;apply(YcsB s z name v l h Nm Nn Nk);[exact(evaluate_code_invariant _ _ _ _ E)|exact H].
- intros s t H T;apply(YcsC s t name l h Nm Nn Cap H);exact(Ycs0 key m n b l h t Cap T).
Qed.
Lemma YcsF s keyval l h:key<>strlit "m" ->key<>strlit "n" ->St l h s -> (forall w,keyval=ValWord w ->w2n w<=16) ->St 0 16(set_var key keyval s).
Proof.
intros Nm Nn(C&M&Nw&_)Range;split;[exact C|];unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);try congruence;split;[exact M|split;[exact Nw|]];intros w Eq;injection Eq as Ev;split;[lia|apply Range;exact Ev].
Qed.
Lemma YcsG e l h:key<>strlit "m" ->key<>strlit "n" ->Ycs5(F:=F)key m n l h e ->Aud(Assign Local key e)l h.
Proof.
intros Nm Nn R;apply Ycs1;apply Ycjn;[reflexivity|intros s H;exact(proj1 H)|].
intros s t H E;destruct(YcZ _ _ _ _ E)as(v&A& ->).
apply(YcsF s v l h Nm Nn H);intros w ->;exact(R s w H A).
Qed.
Lemma YcsH sh e b l h:key<>strlit "m" ->key<>strlit "n" ->h<=16 ->Ycs5(F:=F)key m n l h e ->Aud b 0 16 ->Aud(Dec key sh e b)l h.
Proof.
intros Nm Nn Cap R Body;apply Ycs1;eapply Ycjp;[|exact Body|].
- intros s v H A;apply(YcsF s v l h Nm Nn H);intros w ->;exact(R s w H A).
- intros s t H T;apply(YcsC s t key l h Nm Nn Cap H);exact(Ycs0 key m n b 0 16 t(N.le_refl _)T).
Qed.
End Scopes.
End QaXz.
Module QaY0.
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
Import QT.
Open Scope N_scope.
Import asm.
Import Qa1N Qa1P.
Local Opaque evaluate.
Import QaXw QaXx QaVe QdM.
Section Control.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(Ycru(F:=F)key m n).
Local Abbreviation Aud:=(Ycry(F:=F)key m n).
Lemma YcsI g a b l h:h<=16 ->Aud a l h ->Aud b l h ->Aud(If g a b)l h.
Proof.
intros Cap A B;apply Ycs1;apply Ycjj.
- refine(Ycjg a _ _ _ _ _ _ _ A);[intros s H;exact(proj1 H)|intros s P;exact(Ycs0 key m n a l h s Cap P)].
- refine(Ycjg b _ _ _ _ _ _ _ B);[intros s H;exact(proj1 H)|intros s P;exact(Ycs0 key m n b l h s Cap P)].
Qed.
Lemma YcsJ g b l h:w2n m<=8 ->w2n n<=8 ->h<=16 ->ordinary_with_bytes b=true ->Aud b(fst(Ycrv key g))(snd(Ycrv key g)) ->Aud(While g b)l h.
Proof.
intros M N Cap O B;apply Ycs1;refine(Ycjg(While g b) (St 0 16)(St 0 16)(St 0 16)(St l h)(St 0 16)_ _ _);[intros s P;exact(Ycrz key m n l h s Cap P)|intros;assumption|].
eapply Ycjk with(T:=St(fst(Ycrv key g))(snd(Ycrv key g)));[|exact O|].
- intros s w H G Nz;pose proof(Ycrw s key m n 0 16 g w M N(N.le_refl _)H G Nz)as On.
destruct(Ycrv key g)as[lo hi];cbn[fst snd]in*;destruct On as(C&Mm&Nn&Bounds).
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;destruct(Bounds a A);lia.
- refine(Ycjg b _ _ _ _ _ _ _ B);[intros;assumption|].
intros s Q;apply(Ycs0 key m n b(fst(Ycrv key g))(snd(Ycrv key g))s);[|exact Q].
unfold Ycrv;destruct g;try reflexivity;destruct c;try reflexivity;destruct g1;try reflexivity;destruct g2;try reflexivity;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;cbn;lia.
Qed.
End Control.
End QaY0.
Module QaY1.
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
Import QT.
Open Scope N_scope.
Import asm.
Import Qa1N Qa1P.
Local Opaque evaluate.
Import QaXy QaXx QaXz QaY0.
Ltac closed_nat_range:=first[lia|solve[vm_compute;discriminate||reflexivity]].
Ltac divider_assignment:=first[apply Ycs6|apply Ycs7;[left;reflexivity|lia|lia] |apply Ycs7;[right;reflexivity|lia|lia] |apply Ycs8;first[solve[left;split;[reflexivity|split;closed_nat_range]]|solve[right;left;split;[reflexivity|lia]]|solve[right;right;split;[reflexivity|lia]]] |apply Ycs9;closed_nat_range|apply YcsA;lia].
Ltac divider_audit_step:=first[solve[apply Ycs3;vm_compute;reflexivity] |apply counter_store;closed_nat_range|apply YcsG;[discriminate|discriminate|divider_assignment] |apply Ycs4;[closed_nat_range| |] |apply YcsI;[closed_nat_range| |] |apply YcsJ;[lia|lia|closed_nat_range|vm_compute;reflexivity|] |apply YcsH;[discriminate|discriminate|closed_nat_range|divider_assignment|] |apply YcsD;[discriminate|discriminate|discriminate|closed_nat_range|] |apply YcsE;[discriminate|discriminate|discriminate|closed_nat_range|reflexivity|]].
Theorem YcsK {F} m n:2<=w2n n<=w2n m ->w2n m<=8 ->Ycry(F:=F)(strlit "i")m n(Yh guestFn_divmnu)0 16/\ Ycry(F:=F)(strlit "j")m n(Yh guestFn_divmnu)0 16.
Proof.
intros Low Cap;split;cbn[Yh guestFn_divmnu body];repeat divider_audit_step.
Qed.
End QaY1.
Module QaY2.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag QT QaN QU QaP Qbb.
Local Opaque evaluate Yi.
Import QbJ QaX QG QN QaO Qw4.
Import lemmas.
Import QaVf Qag Qel Qav.
Definition YcsL(e:exp 64):option N:=match e with|Op asm.Add[Var Global g;panLang.Const w]=>if decide(g=Yh2)then Some(w2n w)else None|_=>None end.
Lemma YcsM {F}(s:state 64 F)ws e off w:FLOOKUP(globals s)Yh2=Some(ValWord ws) ->YcsL e=Some off ->eval s e=Some(ValWord w) ->w2n w<=w2n ws+off.
Proof.
intros G K E;unfold YcsL in K;destruct e;try discriminate K;destruct b;try discriminate K;destruct l as[|a[|c[|other rest]]];try discriminate K;destruct a;try discriminate K;destruct v;try discriminate K;destruct c;try discriminate K;destruct(decide _)as[->|];[injection K as<-|discriminate K].
cbn[eval extra.OPT_MMAP]in E;rewrite G in E;injection E as<-;rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;apply N.Div0.mod_le.
Qed.
Definition YcsN(key:mlstring)cap(name:mlstring)e:=if decide(key=name)then match YcsL e with Some off=>off<=?cap|None=>false end else true.
Lemma YcsO {F}(s:state 64 F)ws key cap e w:FLOOKUP(globals s)Yh2=Some(ValWord ws) ->YcsN key cap key e=true ->eval s e=Some(ValWord w) ->w2n w<=w2n ws+cap.
Proof. intros G K E;unfold YcsN in K;destruct(decide(key=key));[|contradiction].
destruct(YcsL e)as[off|]eqn:Off;[apply N.leb_le in K|discriminate K].
pose proof(YcsM s ws e off w G Off E);lia. Qed.
Fixpoint pointer_stays_bounded key cap(p:prog 64):bool:=match p with|Seq a b|If _ a b=>pointer_stays_bounded key cap a&&pointer_stays_bounded key cap b|While _ b=>pointer_stays_bounded key cap b|Dec name _ e b=>YcsN key cap name e&&pointer_stays_bounded key cap b|DecCall name _ f _ b=>negb(bool_decide(key=name)) &&Ycjm f&&pointer_stays_bounded key cap b|panLang.Call(Some(None,None))f _=>Ycjm f|panLang.Call _ _ _=>false|_=>framed key p end.
Lemma YcsP key cap p:pointer_stays_bounded key cap p=true ->framed key p=true.
Proof.
induction p;cbn[pointer_stays_bounded framed];intros H;try assumption;repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end;try solve[auto|apply andb_true_iff;auto].
destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate;reflexivity.
Qed.
Definition YcsQ {F}(s:state 64 F)key cap:=forall w,Ya s key w ->w2n w<=cap.
Lemma YcsR {F} p(s t:state 64 F)r key cap bound:pointer_stays_bounded key cap p=true ->evaluate(p,s)=(r,t) ->resumes r ->YcsQ s key bound ->YcsQ t key bound.
Proof. intros P E Good B w H;apply B;unfold Ya in*;rewrite<-(Ybf key p(YcsP key cap p P)s t r E Good);exact H. Qed.
Lemma YcsS {F}(start:state 64 F)root ws key cap:code start=Yi ->FLOOKUP(globals start)Yh2=Some(ValWord ws) ->keeps_key Yh2 YLN root=true ->pointer_stays_bounded key cap root=true ->YcsQ start key(w2n ws+cap) ->forall a e u,reached root start(panLang.Store a e)u ->YcsQ u key(w2n ws+cap).
Proof.
intros C W Stable OK Init.
assert(All:forall p s,reached root start p s ->(pointer_stays_bounded key cap p=true/\YcsQ s key(w2n ws+cap)) \/excludes_site Ycjl Ycjm p=true).
{ intros p s R;induction R as[|p s q u At IH Edge];[left;auto|].
pose proof(YJ _ _ C _ _ At)as Cs.
destruct IH as[(P&B)|Ex];[|right;exact(YBS _ _ divider_reads_closed _ _ _ _ Cs Edge Ex)].
assert(G:FLOOKUP(globals s)Yh2=Some(ValWord ws))by(rewrite(proj2(Yaj _ _ workspace_table_checked _ _ _ _ C Stable At));exact W).
destruct Edge;cbn[pointer_stays_bounded]in P;repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end.
- left;split;[assumption|intros w L];unfold Ya in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L.
destruct(decide _)as[Eq|Ne];[subst x|apply B;exact L].
injection L as L;subst val;eapply(YcsO s ws key cap e w);eassumption.
- left;auto.
- left;split;[assumption|eapply YcsR;[|eassumption|exact Logic.I|exact B];eassumption].
- left;destruct(negb _);auto.
- right;assert(Allow:Ycjm f=true)by(destruct kind as[[dst handler]|];[destruct dst,handler|];try discriminate P;exact P).
match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>exact(YeL _ _ divider_reads_closed _ _ _ _ _ _ Cs A Allow)end.
- right;match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>exact(YeL _ _ divider_reads_closed _ _ _ _ _ _ Cs A ltac:(assumption))end.
- left;auto.
- left;split;[exact P|eapply YcsR;[exact P|eassumption| |exact B]].
match goal with H:_=None \/_=Some panSem.Continue|-_=>destruct H as[->| ->];exact Logic.I end.
- destruct dst;discriminate P.
- left;split;[assumption|intros w L];unfold Ya in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;destruct(decide _)as[Eq|Ne];[subst;exfalso;match goal with X:negb(bool_decide _)=true|-_=>rewrite bool_decide_eq_true_2 in X by reflexivity;discriminate X end|apply B;exact L]. }
intros a e u R;destruct(All _ _ R)as[(_&B)|Ex];[exact B|discriminate Ex].
Qed.
End QaY2.
Module QaY3.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QbJ QE6 QaX QN QcB Qav.
Definition YcsT(p:prog 64):=match p with|Dec i One _(Dec j One _(Seq(If(Cmp asm.Equal(Var Local n)(panLang.Const w)) (Dec d One(panLang.Load One(Var Local v)) (Dec k One _ _))_) (Dec un One _(Dec vn One _ _))))=>bool_decide(i=strlit "i" /\j=strlit "j" /\n=strlit "n" /\d=strlit "d" /\v=strlit "v" /\k=strlit "k" /\un=strlit "un" /\vn=strlit "vn" /\w=n2w 1)|_=>false end.
Definition YcsU f:=bool_decide(f=strlit "divmnu").
Example divider_entry_shape:YcsT(Yh guestFn_divmnu)=true/\ forallb(Yrh YcsT YcsU)(functions guestAst)=true/\ forallb(YaG(Yij YcsT(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. split;[reflexivity|split].
- vm_compute;reflexivity.
- vm_compute;reflexivity.
Qed.
Theorem YcsV {F}(s en:state 64 F):code s=Yi ->reached scan_body s(Yh guestFn_divmnu)en ->forall key,List.In key(map strlit["i";"j";"un";"vn"]) ->FLOOKUP(locals en)key=None.
Proof.
intros C R key Member;destruct divider_entry_shape as(Mark&Decls&Parents).
destruct(Ygd YcsT(fun _=>false)YcsU Decls Parents scan_body s en(Yh guestFn_divmnu)C eq_refl eq_refl R Mark)as(p&u&At&_& [Bad|(f&args&ls&rt&Filt&_& (vs&A&Look&_) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Filt;subst f.
assert(Fn:FLOOKUP Yi(strlit "divmnu")=Some(Yazg,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _ C _ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as LS SH;subst|discriminate Look].
destruct vs as[|a[|b[|c[|d[|e[|f rest]]]]]];destruct Member as[<-|[<-|[<-|[<-|[]]]]];reflexivity.
Qed.
End QaY3.
Module QaY4.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag QQ QT QaN QU QaP Qbb.
Local Opaque evaluate Yi.
Import QbJ QE6 QaX QN Qaa Qw4 QaXv QaXw QaY1 QaY2 QaY3 Qel Qag Qa9v Qa9w.
Import lemmas.
Theorem YcsW {F}(s:state 64 F)ws addr:mapped s ->FLOOKUP(globals s)Yh2=Some(ValWord ws) ->w2n ws+640<=w2n addr ->Ycrs QE6.scan_body s(ws+n2w 216)%w(ws+n2w 352)%w addr.
Proof.
intros M W Room en out ret m n At Q R Mm Nn Length Cap Run.
set(div:=Yh guestFn_divmnu)in*.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
assert(Stable:keeps_key Yh2 YLN div=true)by reflexivity.
assert(We:FLOOKUP(globals en)Yh2=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _ workspace_table_checked QE6.scan_body s div en(proj1 M)eq_refl At));exact W. }
pose proof(YcsV s en(proj1 M)At)as Fresh.
assert(Free:forall key,List.In key(map strlit["i";"j";"un";"vn"]) ->forall cap,YcsQ en key cap).
{ intros key In bound w H;unfold Ya in H;rewrite(Fresh _ In)in H;discriminate. }
assert(Ptrs:forall key off,((key=strlit "q" /\off=216) \/(key=strlit "r" /\off=352) \/(key=strlit "un" /\off=0) \/(key=strlit "vn" /\off=144)) ->forall a e u,reached div en(panLang.Store a e)u ->YcsQ u key(w2n ws+off)).
{ intros key off Choices;apply(YcsS en div ws key off C We Stable).
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];vm_compute;reflexivity.
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
+intros w H;unfold Ya in Q,H;rewrite Q in H;injection H as<-;rewrite Yo by(pose proof(w2n_lt addr);lia);lia.
+intros w H;unfold Ya in R,H;rewrite R in H;injection H as<-;rewrite Yo by(pose proof(w2n_lt addr);lia);lia.
+apply Free;simpl;auto.
+apply Free;simpl;auto. }
destruct(YcsK(F:=F)m n Length Cap)as(I&J).
assert(Idx:forall k,k=strlit "i" \/k=strlit "j" ->forall a e u,reached div en(panLang.Store a e)u ->Ycru k m n 0 16 u).
{ intros k K;assert(S:Ycru k m n 0 16 en).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros w H;split;[lia|apply(Free k ltac:(destruct K as[->| ->];simpl;auto)16 w H)]. }
destruct K as[->| ->];[exact(fun a e u=>proj2 I en u a e S)|exact(fun a e u=>proj2 J en u a e S)]. }
apply(YbR8 en out(w2n ws)addr(Some(panSem.Return ret))C Room);[|exact Run].
intros pat e u dst Member Site Dest key b w Bound H.
destruct(Idx _(or_introl eq_refl)_ _ _ Site)as(_&Mu&Nu&Ui).
unfold YbQw,YbQu in Bound.
destruct(decide(key=strlit "q"))as[->|Nq];[injection Bound as<-;exact(Ptrs _ _(or_introl(conj eq_refl eq_refl))_ _ _ Site w H)|].
destruct(decide(key=strlit "r"))as[->|Nr];[injection Bound as<-;exact(Ptrs _ _(or_intror(or_introl(conj eq_refl eq_refl)))_ _ _ Site w H)|].
destruct(decide(key=strlit "vn"))as[->|Nv];[injection Bound as<-;exact(Ptrs _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))_ _ _ Site w H)|].
destruct(decide(key=strlit "un"))as[->|Nu0];[injection Bound as<-;exact(Ptrs _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))_ _ _ Site w H)|].
destruct(decide(key=strlit "n"))as[->|Nn0];[injection Bound as<-;unfold Ya in H,Nu;rewrite Nu in H;injection H as<-;cbn[YbQv fst snd];lia|].
cbn[List.existsb]in Bound.
destruct(bool_decide(key=strlit "i"))eqn:Ki;[apply bool_decide_spec in Ki;subst key;injection Bound as<-;exact(proj2(Ui _ H))|].
destruct(bool_decide(key=strlit "j"))eqn:Kj;[apply bool_decide_spec in Kj;subst key;injection Bound as<-;exact(proj2(proj2(proj2(proj2(Idx _(or_intror eq_refl)_ _ _ Site)))_ H))|].
destruct(bool_decide(key=strlit "m"))eqn:Km;[apply bool_decide_spec in Km;subst key;injection Bound as<-;unfold Ya in H,Mu;rewrite Mu in H;injection H as<-;cbn[YbQv fst snd];lia|discriminate Bound].
Qed.
End QaY4.
Module QaY5.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QQ QT QaN QU QaP Qbb.
Local Opaque evaluate Yi.
Import QbJ QY QE6 QKV QaX QN Qaa Qw4 Qa1 QJT QaXv.
Theorem YcsX {F}(s t:state 64 F)ws u m addr ret:mapped s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->Ya s(strlit "u")u ->Ya s(strlit "m")m ->YRj s(strlit "d") ->w2n m<=8 ->w2n ws+640<=w2n addr ->Ycrs scan_body s(ws+n2w 216)%w(ws+n2w 352)%w addr ->evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M W U Mm(j&limb&J&Read&Nz)Cap Room Multi E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(q&z&Q&T1& ->).
change(eval s(YcrH 216)=Some q)in Q;rewrite(YcrI s ws 216 W)in Q;injection Q as<-.
destruct(returned_decl _ _ _ _ _ _ _ T1)as(r&z2&Rr&T2& ->).
lazymatch type of Rr with eval ?st _=_=>change(eval st(YcrH 352)=Some r)in Rr;rewrite(YcrI st ws 352 W)in Rr end;injection Rr as<-.
destruct(returned_decl _ _ _ _ _ _ _ T2)as(v&z3&Pv&T3& ->).
lazymatch type of Pv with eval ?st _=_=>change(eval st(YcrH 560)=Some v)in Pv;rewrite(YcrI st ws 560 W)in Pv end;injection Pv as<-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(h:=st)in*end.
assert(Reach:reached scan_body s YcrG h).
{ unfold h;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;[exact(YcrI s ws 216 W)|reflexivity]]|apply dec_run;[exact(YcrI _ ws 352 W)|reflexivity]]|apply dec_run;[exact(YcrI _ ws 560 W)|reflexivity]]. }
assert(Slots:Ya h(strlit "q")(ws+n2w 216)%w/\Ya h(strlit "r")(ws+n2w 352)%w/\Ya h(strlit "v")(ws+n2w 560)%w/\Ya h(strlit "u")u/\Ya h(strlit "m")m/\FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals s)(strlit "d"))by(unfold h,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 7).
destruct Slots as(Qh&Rh&Vh&Uh&Mh&D).
assert(Nh:YRj h(strlit "d"))by(exists j,limb;split;[exact J|split;[cbn[eval]in Read|- *;rewrite D;exact Read|exact Nz]]).
pose proof(w2n_lt addr)as Fit.
eapply(Ycrt h z3 _ _ _ _ _ addr ret M Qh Rh Vh Uh Mh Nh Cap);try solve[rewrite Yo by lia;lia].
- intros en out rv mm n R;apply(Multi en out rv mm n(reached_trans _ _ _ _ _ _ Reach R)).
- exact T3.
Qed.
End QaY5.
Module QM2.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QU QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QbJ QE6 QKV QaX QG QN.
Import Qel QLa.
Definition YcsY(numerator:bool):=strlit(if numerator then "u" else "v").
Definition YcsZ(numerator:bool):=strlit(if numerator then "a" else "d").
Definition Ycsa(numerator:bool):N:=if numerator then 424 else 560.
Definition Ycsb(numerator:bool):prog 64:=panLang.Call(Some(None,None))(strlit "u256_to_digits")[Var Local(YcsY numerator);Var Local(YcsZ numerator)].
Definition Ycsc num(p:prog 64):=match p with|panLang.Call(Some(None,None))f[Var Local k;Var Local x]=>bool_decide(f=strlit "u256_to_digits" /\k=YcsY num/\x=YcsZ num) |_=>false end.
Definition Ycsd(num:bool):=if num then Ycrb else Yaza.
Definition Ycse num:=Dec(YcsY num)One(YcrH(Ycsa num))(Seq(Ycsb num)(Ycsd num)).
Example pack_buffer_route num:unique_route[declaration_tail;seq_first](Ycsc num)(Ycse num)(Ycsb num).
Proof. destruct num;vm_compute;repeat split;reflexivity. Qed.
Theorem Ycsf {F}num(start s:state 64 F)ws:code start=Yi ->reached QG.entry_call start(Ycsb num)s ->FLOOKUP(globals s)Yh2=Some(ValWord ws) ->Ya s(YcsY num)(ws+n2w(Ycsa num))%w.
Proof.
intros C Site W;destruct(YeO _ _ _ _ _ _(pack_buffer_route num)C Site)as(p&At&b&t& [= <-] &Edge&q&u& [= <-] &Step&_& ->).
inversion Edge;subst;inversion Step;subst.
match goal with A:eval ?st ?e=Some ?v|-_=>change(eval st(YcrH(Ycsa num))=Some v)in A;assert(G:FLOOKUP(globals st)Yh2=Some(ValWord ws))by exact W;rewrite(YcrI st ws _ G)in A;injection A as<- end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
all:destruct num;discriminate.
Qed.
End QM2.
Module QMG.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaN QaD QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QbJ QY QE6 QaX QG QN QLa QcB Qav QM2 QaD QaV Qaq.
Definition Ycsg f:=existsb(fun x=>bool_decide(f=strlit x)) ["alloc";"bit_length64";"calculate_base_fee_per_gas";"calculate_blob_gas_price";"calculate_excess_blob_gas";"check_gas_limit";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"encode_header";"header_hash";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"memcpy";"memeq";"memzero";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_put_u256";"rlp_write_header";"taylor_exponential";"trap_with";"u256_add";"u256_bit_length";"u256_byte_length";"u256_div";"u256_divmod";"u256_eq";"u256_from_word";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mul";"u256_mul_full";"u256_sub";"u256_to_be_min";"u256_to_digits";"udiv";"udivmod";"validate_header"].
Definition Ycsh p:=Ycsc true p||Ycsc false p.
Definition Ycsi(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>if decide(f=strlit "digits_divmod")then negb(Ycrc p)else if decide(f=strlit "u256_to_digits")then negb(Ycsh p)else false|_=>false end.
Example validation_digit_sites:forallb(YaG Ycsi Ycsg)(functions guestAst)=true/\ excludes_site Ycsi Ycsg YxF=true/\ YeI Ycsh QG.entry_call=[Ycsb false;Ycsb true] /\ YeI Ycrc QG.entry_call=[Ycrb].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ycsj(p:prog 64):=match p with|Seq(panLang.Store(Var Local k)(Op asm.And[RField 0(Var Local a);panLang.Const w]))_=>bool_decide(k=strlit "p" /\a=strlit "a" /\w=n2w 4294967295)|_=>false end.
Definition Ycsk(p:prog 64):=match p with|Dec q One(Op asm.Add[Var Global g;panLang.Const w]) (Dec r One _(Dec v One _ _))=>bool_decide(q=strlit "q" /\g=strlit "u256_ws" /\w=n2w 216/\r=strlit "r" /\v=strlit "v")|_=>false end.
Definition Y7l(pack:bool):=strlit(if pack then "u256_to_digits" else "digits_divmod").
Definition Ycsl(pack:bool):=if pack then Yh guestFn_u256_to_digits else QE6.scan_body.
Definition Ycsm(pack:bool):=if pack then Ycsj else Ycsk.
Example digits_body_origin pack:let mark:=Ycsm pack in mark(Ycsl pack)=true/\mark YxF=false/\ forallb(Yrh mark(fun f=>bool_decide(f=Y7l pack)))(functions guestAst)=true/\ forallb(YaG(Yij mark(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yij mark(fun _=>false))(fun _=>true)YxF=true.
Proof. destruct pack;vm_compute;repeat split;reflexivity. Qed.
Theorem Ycsn {F}pack(start en s:state 64 F):code start=Yi ->reached QG.entry_call start YxF en ->reached YxF en(Ycsl pack)s ->exists p u args ls rt,reached QG.entry_call start p u/\reached YxF en p u/\ (if pack then p=Ycsb false \/p=Ycsb true else p=Ycrb) /\ YN p(Y7l pack)args/\QJ.entry_call u(Y7l pack)args(Ycsl pack)ls rt/\ s=set_locals ls(dec_clock u).
Proof.
intros C Root R;destruct(digits_body_origin pack)as(Mark&Off&Decls&Parents&No);pose proof(YJ _ _ C _ _ Root)as Ce.
destruct(Ygd(Ycsm pack)(fun _=>false)(fun f=>bool_decide(f=Y7l pack))Decls Parents _ en s _ Ce No Off R Mark)as(p&u&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct validation_digit_sites as(Closed&Safe&Packs&Wrappers).
pose proof(YaS _ _ Closed YxF en p u Ce Safe At)as Good.
exists p,u,args,ls,rt;split;[exact Full|split;[exact At|split;[|auto]]].
destruct pack.
- assert(Mp:Ycsh p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];lazymatch type of Good with Ycsi ?site=false=>change(negb(Ycsh site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(Yc3 Ycsh _ _ _ _ C Full Mp)as In;rewrite Packs in In;destruct In as[<-|[<-|[]]];auto.
- assert(Mp:Ycrc p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];lazymatch type of Good with Ycsi ?site=false=>change(negb(Ycrc site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(Yc3 Ycrc _ _ _ _ C Full Mp)as In;rewrite Wrappers in In;destruct In as[<-|[]];reflexivity.
Qed.
End QMG.
Module QM3.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QQ QT QaN QaY QU QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QE6 QDt QJT QaX QG QN QLa Qac QbJ Qaa QaY4 QaY5 Qel QM2 Qrd.
Lemma Ycso {F}num(start call mid:state 64 F)ls rt ws addr ret:mapped start ->reached QG.entry_call start(Ycsb num)call ->QJ.entry_call call(strlit "u256_to_digits")[Var Local(YcsY num);Var Local(YcsZ num)](Yh guestFn_u256_to_digits)ls rt ->FLOOKUP(globals call)Yh2=Some(ValWord ws) ->w2n ws+640<=w2n addr ->evaluate(Yh guestFn_u256_to_digits,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->memory mid addr=memory call addr.
Proof.
intros M Site(vs&Args&L&_)W Fit Run;pose proof(Ycsf num start call ws(proj1 M)Site W)as Ptr.
cbn[OPT_MMAP eval]in Args;rewrite Ptr in Args;destruct(FLOOKUP(locals call)(YcsZ num))as[v|]eqn:V;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
rewrite(YJ _ _(proj1 M)_ _ Site)in L;destruct(Ycr7 _ _ _ _ Fn _ _ _ _ L)as(_& ->).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(P:Ya entry(strlit "p")(ws+n2w(Ycsa num))%w)by reflexivity.
apply(YaeE _ _ _ digit_offsets entry mid _ addr(Some(panSem.Return ret))P);[|exact Run].
intros off Member Eq;assert(S:off<=56)by(simpl in Member;intuition lia).
assert(O:Ycsa num<=560)by(destruct num;cbn[Ycsa];lia).
pose proof(w2n_lt addr)as Hi;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(rewrite ?Yo by lia;lia);lia.
Qed.
Lemma Ycsp {F}(start call mid:state 64 F)ls rt ws addr ret:mapped start ->reached QG.entry_call start Ycrb call ->QJ.entry_call call(strlit "digits_divmod")[local_arg "u";panLang.Const(n2w 8);local_arg "b"]QE6.scan_body ls rt ->FLOOKUP(globals call)Yh2=Some(ValWord ws) ->w2n ws+640<=w2n addr ->evaluate(QE6.scan_body,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->memory mid addr=memory call addr.
Proof.
intros M Site(vs&Args&Lookup&_)Ws Room Run;pose proof(path_mapped _ _ _ _ M Site)as Mc.
pose proof(Ycrd start call(proj1 M)Site)as(j&limb&J&Read&Nz).
cbn[OPT_MMAP local_arg eval]in Args;destruct(FLOOKUP(locals call)(strlit "u"))as[inp|]eqn:Inp;[|discriminate Args].
destruct(FLOOKUP(locals call)(strlit "b"))as[b|]eqn:B;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(QE6.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Fn in Lookup;destruct(_&&_)%bool eqn:Sh;[injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in Sh as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a x aa xx Shape Rest];subst.
destruct(YfC inp(eq_sym Shape))as[u ->].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(D:YRj en(strlit "d")).
{ exists j,limb;split;[exact J|split;[|exact Nz]];cbn[eval]in Read;rewrite B in Read.
unfold en;cbn[eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read. }
exact(YcsX en mid ws u(n2w 8)addr ret Mc Ws eq_refl eq_refl D(N.le_refl _)Room(YcsW en ws addr Mc Ws Room)Run).
Qed.
End QM3.
Module QaY6.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag QQ QT QaN QaD QaP Qbb.
Local Opaque evaluate Yi.
Import Qw4 QE6 QaX QG QN QbJ Qel QM2 QMG QM3 QiD.
Lemma Ycsq {F}(start en:state 64 F)ws:mapped start ->reached QG.entry_call start YxF en ->FLOOKUP(globals en)Yh2=Some(ValWord ws) ->Ycqo en ws.
Proof.
intros M Root Ws f vs pc ls sh Writer Lookup u v rv Reach Run a Above.
assert(Keep:forall p call,reached YxF en p call ->FLOOKUP(globals call)Yh2=Some(ValWord ws)).
{ intros p call At;rewrite(proj2(Yaj _ _ workspace_table_checked YxF en p call(YJ _ _(proj1 M)_ _ Root)eq_refl At));exact Ws. }
apply orb_true_iff in Writer as[W|W];apply bool_decide_spec in W;subst f.
- assert(Fn:FLOOKUP Yi(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc;destruct(Ycsn true start en u(proj1 M)Root Reach)as(p&call&args&ps&rt&Full&At&Sites&Here&E& ->).
assert(S:exists num,p=Ycsb num)by(destruct Sites as[->| ->];[exists false|exists true];reflexivity).
destruct S as[num ->];destruct Here as[_<-];exact(Ycso num start call v ps rt ws a rv M Full E(Keep _ _ At)Above Run).
- assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(QE6.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc.
destruct(Ycsn false start en u(proj1 M)Root Reach)as(p&call&args&ps&rt&Full&At&Sites&Here&E& ->).
subst p;destruct Here as[_<-];exact(Ycsp start call v ps rt ws a rv M Full E(Keep _ _ At)Above Run).
Qed.
End QaY6.
