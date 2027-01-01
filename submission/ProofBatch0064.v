From Candidate Require Import ProofBatch0063 ProofBatch0000 ProofBatch0012 ProofBatch0007 ProofBatch0002 ProofBatch0021 ProofBatch0003 ProofBatch0011 ProofBatch0035 ProofBatch0040 ProofBatch0032 ProofBatch0038 ProofBatch0004 ProofBatch0023 ProofBatch0045 ProofBatch0024 ProofBatch0010 ProofBatch0013 ProofBatch0055 ProofBatch0056 ProofBatch0047 ProofBatch0054 ProofBatch0037 ProofBatch0022 ProofBatch0029 ProofBatch0059 ProofBatch0006 ProofBatch0018 ProofBatch0014 ProofBatch0057 ProofBatch0036 ProofBatch0025 ProofBatch0008 ProofBatch0058 ProofBatch0034 ProofBatch0005 ProofBatch0049 ProofBatch0001 ProofBatch0043 ProofBatch0050 ProofBatch0030 ProofBatch0033 ProofBatch0028 ProofBatch0026 ProofBatch0039 ProofBatch0031 ProofBatch0044 ProofBatch0017 ProofBatch0020 ProofBatch0051 ProofBatch0060 ProofBatch0009 ProofBatch0027 ProofBatch0052 ProofBatch0046 ProofBatch0042 ProofBatch0041 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QalZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QalY QU QT QN QJ Qab QQ QaB Qa1 QdV Qaa QaO Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition Ydgz off key:prog 64:=Store(Op asm.Add[Var Local(strlit "n");Const(n2w off)])(Var Local(strlit key)).
Local Lemma Ydh0 {F}(s t:state 64 F)base off key:mapped s ->Ya s(strlit "n")base ->w2n base+off<dimword 64 ->evaluate(Ydgz off key,s)=(None,t) ->mapped t/\globals t=globals s/\locals t=locals s/\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Map N Fit Run.
split;[exact(YI _ _ _ _ Run Map)|].
destruct(Ybr _ _ _ _ Run)as(Local&Global).
split;[exact Global|split;[exact Local|]].
intros a Older.
eapply(YtE s t _ _(base+n2w off)%w(w2n base)Map);[| |exact Run|lia].
- cbn[eval OPT_MMAP];rewrite N.
change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite Yq by exact Fit;lia.
Qed.
Local Definition Ydh1 stride:exp 64:=Panop Mul[Op asm.Add[Var Local(strlit "nodecap");Const(n2w 1)];stride].
Local Ltac copy_length_same:=intros z value;cbn[Ydh1 eval OPT_MMAP set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Theorem Ydh2 {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->exists next,ret=ValWord hp/\Yn t next/\w2n hp+88<=w2n next<=w2n Yy/\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Map Heap Limit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(cap&finished1&_&Body1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body1)as(stride&finished2&_&Body2& ->).
set(en:=set_var(strlit "stride")stride(set_var(strlit "nodecap")cap s))in*.
destruct(Ydgy en finished2(strlit "n")(Const(n2w 88))_ _ hp ret Map Heap Limit ltac:(copy_length_same)Body2)as(n0&header&last0&N0&Mh&Hh&G0&C0&Gh&Lh&Wh&Rest0&Exit0).
change(Some(ValWord(n2w 88:word 64))=Some(ValWord n0))in N0;injection N0 as<-.
set(hp1:=Yac hp(n2w 88))in*.
change(w2n(n2w 88:word 64))with 88 in G0.
assert(Header:Ya header(strlit "n")hp)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct(Ydgy header last0(strlit "keys")(Ydh1(Var Local(strlit "stride")))_ _ hp1 ret Mh Hh C0 ltac:(copy_length_same)Rest0)as(n1&keys&last1&_&Mk&Hk&G1&C1&Gk&Lk&Wk&Rest1&Exit1).
set(hp2:=Yac hp1 n1)in*.
assert(HkN:Ya keys(strlit "n")hp)by(unfold Ya;rewrite Lk,FLOOKUP_UPDATE;exact Header).
destruct(YaG(Ydgz 32 "keys")_ keys last1 ret eq_refl Rest1)as(keys_written&PutK&Follow1).
destruct(Ydh0 keys keys_written hp 32 "keys" Mk HkN ltac:(pose proof(w2n_lt hp1);lia)PutK)as(Mk' &Gk' &Lk' &Wk').
assert(Hk':Yn keys_written hp2)by(unfold Yn;now rewrite Gk').
destruct(Ydgy keys_written last1(strlit "nodes")(Ydh1(Const(n2w 32)))_ _ hp2 ret Mk' Hk' C1 ltac:(copy_length_same)Follow1)as(n2&nodes&last2&_&Mn&Hn&G2&C2&Gn&Ln&Wn&Rest2&Exit2).
set(hp3:=Yac hp2 n2)in*.
assert(HnN:Ya nodes(strlit "n")hp)by(unfold Ya;rewrite Ln,FLOOKUP_UPDATE,Lk';exact HkN).
destruct(YaG(Ydgz 40 "nodes")_ nodes last2 ret eq_refl Rest2)as(nodes_written&PutN&Follow2).
destruct(Ydh0 nodes nodes_written hp 40 "nodes" Mn HnN ltac:(pose proof(w2n_lt hp1);lia)PutN)as(Mn' &Gn' &Ln' &Wn').
assert(Hn':Yn nodes_written hp3)by(unfold Yn;now rewrite Gn').
destruct(Ydgy nodes_written last2(strlit "order")(Ydh1(Const(n2w 8)))_ _ hp3 ret Mn' Hn' C2 ltac:(copy_length_same)Follow2)as(n3&order&last3&_&Mo&Ho&G3&C3&Go&Lo&Wo&Rest3&Exit3).
set(hp4:=Yac hp3 n3)in*.
assert(HoN:Ya order(strlit "n")hp)by(unfold Ya;rewrite Lo,FLOOKUP_UPDATE,Ln';exact HnN).
destruct(YaG(Ydgz 48 "order")_ order last3 ret eq_refl Rest3)as(order_written&PutO&Finish).
destruct(Ydh0 order order_written hp 48 "order" Mo HoN ltac:(pose proof(w2n_lt hp1);lia)PutO)as(Mo' &Go' &Lo' &Wo').
assert(LastN:Ya order_written(strlit "n")hp)by(unfold Ya;rewrite Lo';exact HoN).
change(evaluate(panLang.Return(Var Local(strlit "n")),order_written)=(Some(panSem.Return ret),last3))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body eval]in Finish;rewrite LastN in Finish.
assert(Last:ret=ValWord hp/\Yj last3=Yj order_written).
{ destruct(_<=?_)in Finish;[|discriminate Finish].
injection Finish as<- <-;split;reflexivity. }
destruct Last as(Returned&Exit4).
assert(Frame:Yj last0=Yj last3).
{ rewrite Exit1,Exit2,Exit3;reflexivity. }
exists hp4;split;[exact Returned|split].
- unfold Yn;change(FLOOKUP(globals(Yj finished2))(strlit "heap_ptr")=Some(ValWord hp4)).
rewrite Exit0,Frame,Exit4;change(FLOOKUP(globals order_written)(strlit "heap_ptr")=Some(ValWord hp4)).
now rewrite Go'.
- split;[lia|split].
+intros key Other.
change(FLOOKUP(globals(Yj finished2))key=FLOOKUP(globals s)key).
rewrite Exit0,Frame,Exit4;change(FLOOKUP(globals order_written)key=FLOOKUP(globals s)key).
rewrite Go',Go,FLOOKUP_UPDATE,Gn',Gn,FLOOKUP_UPDATE,Gk',Gk,FLOOKUP_UPDATE,Gh,FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=key))as[Same|Apart];[congruence|reflexivity].
+intros a Older.
change(memory(Yj finished2)a=memory s a);rewrite Exit0,Frame,Exit4.
change(memory order_written a=memory s a).
rewrite Wo',Wo,Wn',Wn,Wk',Wk,Wh by lia;reflexivity.
Qed.
End QalZ.
Module Qala.
Import Base.
Import Ast.
Import QT.
Definition Ydh3(local:bool):=if local then Yh guestFn_ws_get_account_optional else Yh guestFn_compute_state_root.
End Qala.
Module Qalb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QalX QbK QaEj QalZ QaS Qo8 Qbt Qf2 QaV QQ QT QN QJ Qac Qad Qax Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Definition Ydh4(f:funname):bool:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "htab_new") ||bool_decide(f=strlit "htab_copy").
Lemma Ydh5 f:Ydh4 f=true ->f=strlit "alloc" \/f=strlit "htab_new" \/f=strlit "htab_copy".
Proof.
unfold Ydh4;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec;tauto.
Qed.
Lemma Ydh6 f:Ydh4 f=true ->YeU f=true.
Proof.
intros IsAllocator;destruct(Ydh5 f IsAllocator)as[H|[H|H]];subst f;vm_compute;reflexivity.
Qed.
Lemma Ydh7 {F}(s t:state 64 F)f vs pc ls sh hp ret:Ydh4 f=true ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YaJ(w2n hp)(globals t) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Name M Heap Limit Lookup Run.
destruct(Ydh5 f Name)as[Alloc|[New|Copy]];subst f.
- destruct(Yed _ _ _ _ _ _ _ _ Yey Lookup)as(bytes&_&Input& ->).
destruct(Yd8(set_locals ls(dec_clock s))t bytes ret(proj1 M)Input Run)as(old&Old&Grow&Max&_&Mem&G).
change(Yn s old)in Old;unfold Yn in Old,Heap;rewrite Heap in Old;injection Old as<-.
split.
+exists(Yac hp bytes);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|specialize(Grow Limit);lia].
+intros a _;exact(f_equal(fun m=>m a)Mem).
- assert(Decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
split.
+eapply(Y4D(set_locals ls(dec_clock s))t(Yh guestFn_htab_new)_(w2n hp)).
*vm_compute;reflexivity.
*exact M.
*exists hp;exact(conj Heap(conj(N.le_refl _)Limit)).
*exact Run.
*right;exists ret;reflexivity.
+exact(Ybo2(set_locals ls(dec_clock s))t hp ret M Heap Limit Run).
- assert(Decl:FLOOKUP Yi(strlit "htab_copy")=Some([(strlit "t",One)],(Yh guestFn_htab_copy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Ydh2(set_locals ls(dec_clock s))t hp ret M Heap Limit Run)as(next&_&Next&(Room&Max) &_&Words).
split;[exists next;split;[exact Next|lia]|exact Words].
Qed.
Import Qala.
Theorem Ydh8 {F}(local:bool)(en:state 64 F)ws hi q f args:mapped en ->Ydh4 f=true ->YcR(Ydh3 local)en(Yrt en ws hi)q f args.
Proof.
intros Map Name s pc ls sh r t At((hp&Heap&Fit&Limit) &Words)Entry Run Flow.
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct r as[[| | | |ret|tag value|evt]|];cbn[Yah]in Flow;try contradiction.
- destruct Entry as(vs&_&Lookup&_);rewrite(proj1 M)in Lookup.
destruct(Ydh7 s t f vs pc ls sh hp ret Name M Heap Limit Lookup Run)as((next&Next&Grow&Max) &Keep).
split;[exists next;split;[exact Next|lia]|].
intros a Low High;rewrite Keep by lia;exact(Words a Low High).
- subst tag.
pose proof(YsZ s f args pc ls sh(proj1 M)Entry(Ydh6 f Name))as Quiet.
exact(False_rect _(YjH(pc,set_locals ls(dec_clock s)) (proj1 M)Quiet _ _ Run value eq_refl)).
Qed.
Theorem Ydh9 {F}(en:state 64 F)ws hi q f args:mapped en ->Ydh4 f=true ->YcR replay_body en(Yrt en ws hi)q f args.
Proof. exact(Ydh8 false en ws hi q f args). Qed.
End Qalb.
Module Qalc.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QalX QbK QsX Qkr Qab Qaj QT QN QJ Qaf.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Definition YdhA(f:funname):bool:=List.existsb(fun name=>bool_decide(f=name))(List.map strlit["htab_item";"htab_has";"htab_get";"u256_is_zero"]).
Local Definition YdhB(f:funname):bool:=bool_decide(f=strlit "htab_find_leaf") ||bool_decide(f=strlit "memeq").
Local Lemma YdhC {F}:@Ya8e F _(fun s=>s)YdhB.
Proof.
intros f IsLookup;apply orb_true_iff in IsLookup as[Leaf|Equal];apply bool_decide_spec in Leaf||apply bool_decide_spec in Equal.
- subst f;eapply(Yaf9 _[(strlit "t",One);(strlit "key",One)]guestFn_htab_find_leaf One); [vm_compute;reflexivity|exact Yzz].
- subst f;eapply(Yaf9 _[(strlit "a",One);(strlit "b",One);(strlit "n",One)]guestFn_memeq One); [vm_compute;reflexivity|exact YVr].
Qed.
Local Lemma YdhD {F}:@Ya8e F _(fun s=>s)YdhA.
Proof.
intros f Check;unfold YdhA in Check;cbn[List.map List.existsb]in Check.
repeat rewrite orb_true_iff in Check.
destruct Check as[Item|[Has|[Get|[Zero|Impossible]]]];try discriminate Impossible.
all:match goal with H:bool_decide(?actual=_)=true|-_=>apply bool_decide_spec in H;subst actual end.
- eapply(Yaf9 _[(strlit "t",One);(strlit "ordinal",One)]guestFn_htab_item(Comb[One;One;One])); [vm_compute;reflexivity|apply YFJ;vm_compute;reflexivity].
- eapply(Yaf9 _[(strlit "t",One);(strlit "key",One)]guestFn_htab_has One); [vm_compute;reflexivity|].
exact(@YCM F _(fun s=>s)YdhB YdhC(Yh guestFn_htab_has)ltac:(vm_compute;reflexivity)).
- eapply(Yaf9 _[(strlit "t",One);(strlit "key",One)]guestFn_htab_get(Comb[One;One])); [vm_compute;reflexivity|].
exact(@YCM F _(fun s=>s)YdhB YdhC(Yh guestFn_htab_get)ltac:(vm_compute;reflexivity)).
- eapply(Yaf9 _[(strlit "a",Comb[One;One;One;One])]guestFn_u256_is_zero One); [vm_compute;reflexivity|apply YFJ;vm_compute;reflexivity].
Qed.
Theorem YdhE {F}(s t:state 64 F)f vs body ls rt r:code s=Yi ->YdhA f=true ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yx t=Yx s.
Proof.
intros Code Reader Lookup Run;rewrite Code in Lookup.
exact(f_equal(@Yx F) (YdhD f Reader vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)).
Qed.
Theorem YdhF {F}(en:state 64 F)ws hi q f args:code en=Yi ->YdhA f=true ->YcR replay_body en(Yrt en ws hi)q f args.
Proof.
intros Code Reader s pc ls sh r t At Own(vs&Args&Lookup&Time)Run _.
pose proof(YN _ _ Code _ _ At)as C;rewrite C in Lookup.
pose proof(YdhD f Reader vs pc ls sh Lookup(set_locals ls(dec_clock s))t r C Run)as Eq.
apply(Ydgv en s t ws hi);[exact(f_equal(@Yx F)Eq)|exact Own].
Qed.
End Qalc.
Module Qald.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qab QalL QcU Qfu Qat Qbh QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YdhG {F}(s t:state 64 F)hp row stop:YaT s hp row ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall b n a,YV row b n ->YD b n a ->memory t a=memory s a) ->YaT t stop row.
Proof. intros R H D B Fm;exact(Ydg4 t hp stop row(Yfc s t hp row R D B Fm)H). Qed.
Lemma YdhH {F}(s t:state 64 F)hp row stop:YaT s hp row ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YaT t stop row.
Proof.
intros R Grow D Byte Same;apply(YdhG s t hp row stop R Grow D Byte).
intros b n a Seg Cell;destruct(proj1 R)as(Base&Width&Wide&Content).
destruct(YcE s hp _ _ _ _ Content Base Wide b n Seg)as(_&_&Top).
apply Same;unfold YD in Cell;lia.
Qed.
End Qald.
Module Qale.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT Qab Q86 QaJ Qat Qa9 Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdhI {F}(en t:state 64 F)fence row ordinal key value:Ybl en fence row ->Ya en(strlit "t")(Yo row) ->Ya en(strlit "ordinal")ordinal ->evaluate(Yh guestFn_htab_item,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord key;value])),t) ->w2n key+Yaw row+7<=w2n fence.
Proof.
intros(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bounds&Shape)T O Run.
destruct Lay as((_&NR&_) &_&KN&Pc&Size&_&Str&K&_&Count&Ord).
destruct(Yblb _ _ _ _ _ _ T O Count Run)as[Bad|(Ix&Tail)];[discriminate Bad|].
destruct Shape as[(-> &_)|(Pos&root&tag& (_&_&_&_&_&_&_&_&Rows) &_)];[change(w2n ordinal<0)in Ix;lia|].
destruct(Rows ordinal Ix)as(leaf&Read&Alive);pose proof(Bounds leaf Alive)as Bound.
destruct(YblY _ _ _ _ _ _ _ _ _ T O K Str Ord Read Tail)as(v&Eq);injection Eq as ->_.
rewrite<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w,Yq.
- pose proof(N.mul_le_mono_r _ _(table_stride row)(N.lt_le_incl _ _(N.lt_le_trans _ _ _(proj2 Bound)(proj2 Nx))));nia.
- pose proof(w2n_lt fence);pose proof(N.mul_le_mono_r _ _(table_stride row)(N.lt_le_incl _ _(N.lt_le_trans _ _ _(proj2 Bound)(proj2 Nx))));nia.
Qed.
End Qale.
Module QoD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa4 Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import QZ.
Import Qa4 RunInvCont.
Import SiteEm Qwj QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qad SiteTracker Qam Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qw8 QwN Qq3 CoreSites3 Qa1 QaB Qvq QeS QcI Qwu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma store_step {F} de ve(s t:state 64 F)r:evaluate(panLang.Store de ve,s)=(r,t) -> (r=Some Error/\t=s) \/(r=None/\exists dst v m,eval s de=Some(ValWord dst) /\eval s ve=Some v/\ mem_stores dst(flatten v)(memaddrs s)(memory s)=Some m/\t=set_memory m s).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s de)as[[[dst]| |]|]eqn:D;try(left;injection E as<- <-;split;reflexivity).
destruct(eval s ve)as[v|]eqn:V;[|left;injection E as<- <-;split;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:M;[|left;injection E as<- <-;split;reflexivity].
right;injection E as<- <-;split;[reflexivity|exists dst,v,m;auto].
Qed.
  Lemma ev_store {F} k ve(s t:state 64 F)r(ev a:word 64):evaluate(panLang.Store(YfP(strlit "ev")k)ve,s)=(r,t) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->48<=k ->k+8<=232 ->YH ev ->hcell ev a -> (r=Some Error \/r=None) /\memory t a=memory s a/\locals t=locals s/\globals t=globals s/\code t=code s.
Proof.
intros E Ev Vw K1 K2 Fr Ha;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> &dst&v&m&D&V&M& ->)]; [split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(YdQ s _ ev k Ev)in D;injection D as<-.
destruct(Vw v V)as(w& ->).
destruct(YdIw ev a Ha)as(j& -> &J).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
apply(YEB _ _ _ _ _ _(YdIx ev j k(flatten(ValWord w))Fr J ltac:(right;left;rewrite(eq_refl:flatten(ValWord w)=[panSem.Word w]);cbn[length];change(N.of_nat 1)with 1;lia))M).
Qed.
Lemma YdhJ {F} x f args(s w:state 64 F):evaluate(panLang.Call(Some(Some(Local,x),None))f args,s)=(None,w) ->exists b ls rt v z,entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ w=set_var x v(set_locals(locals s)z).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
exists b,ls,rt,v,z;split;[exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]|split;[exact Bb|reflexivity]].
Qed.
Lemma YNu {F} p q(s t:state 64 F)res:evaluate(Seq p q,s)=(Some res,t) ->evaluate(p,s)=(Some res,t) \/exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(Some res,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]m]eqn:P;[left;injection E as -> ->;reflexivity|right;exists m;auto].
Qed.
Lemma YdhK {F} ex(s t:state 64 F)r:evaluate(panLang.Return ex,s)=(r,t) ->memory t=memory s/\r<>None.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat(match type of E with context[match ?x with _=>_ end]=>destruct x end);injection E as<- <-;split;try reflexivity;discriminate.
Qed.
Lemma YdhL {F}(x:state 64 F)k w:FLOOKUP(locals x)k=Some(ValWord w) ->forall v,eval x(Var Local k)=Some v ->exists w',v=ValWord w'.
Proof. intros L v V;cbn[eval]in V;rewrite L in V;injection V as<-;eexists;reflexivity. Qed.
Lemma YdhM {F}(x:state 64 F)k w:FLOOKUP(globals x)k=Some(ValWord w) ->forall v,eval x(Var Global k)=Some v ->exists w',v=ValWord w'.
Proof. intros L v V;cbn[eval]in V;rewrite L in V;injection V as<-;eexists;reflexivity. Qed.
Lemma YZD {F}(x:state 64 F)c:forall v,eval x(Const c)=Some v ->exists w',v=ValWord w'.
Proof. intros v V;cbn[eval]in V;injection V as<-;eexists;reflexivity. Qed.
  Theorem YdhN {F}(s t:state 64 F)(ev rec nv rd cp hp ew:word 64)ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord nv) ->w2n nv+40<dimword 64 ->Yl s ev 144=panSem.Word rd ->Yl s ev 216=panSem.Word cp ->w2n rd+w2n cp<=w2n rec ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->scratchStart<=w2n rec ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YH ev ->w2n rec+104<=w2n ev ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,hcell ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Nfit R144 R216 Old Hp Hpl Fl Emp Fr B E a Ha.
pose proof(YdNA ev rec a Fr B Ha)as Up;pose proof(w2n_lt rec)as Rlt.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold Yh in E;cbn[guestFn_set_retdata body]in E.
destruct(YNu _ _ _ _ _ E)as[E1|(m&E1&E2)].
-   apply YcJ2 in E1.
destruct(YNu _ _ _ _ _ E1)as[Es|(m1&Es&E1')]; [destruct(ev_store 144 _ _ _ _ _ a Es Ev(YdhM _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 144 _ _ _ _ _ a Es Ev(YdhM _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_&M1&_&G1&_).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YNu _ _ _ _ _ E1')as[Es2|(m2&Es2&E2')]; [destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&_&G2&_).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YNu _ _ _ _ _ E2')as[Es3|(m3&Es3&E3')]; [destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&_&_&_).
destruct(YdhK _ _ _ _ E3')as(Mt&_);rewrite Mt,M3,M2,M1;reflexivity.
- destruct(YdOK _ _ _ _ E1)as(g1&_& [(_&Ex)|(_& ->)]).
{ exfalso;destruct(seq_none _ _ _ _ Ex)as(x1&_&Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2&_&Ex2);destruct(seq_none _ _ _ _ Ex2)as(x3&_&Ex3);destruct(YdhK _ _ _ _ Ex3)as(_&N);exact(N eq_refl). }
destruct(returned_decl _ _ _ _ _ _ _ E2)as(cv&u1&Ecv&E3& ->).
pose proof(ev_load _ ev 216 _ cp Ev Ecv R216)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(dv&u2&Edv&E4& ->).
assert(Ev1:FLOOKUP(globals(set_var(strlit "cap")(ValWord cp)s))(strlit "ev")=Some(ValWord ev))by exact Ev.
pose proof(ev_load _ ev 144 _ rd Ev1 Edv R144)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "dst")(ValWord rd)(set_var(strlit "cap")(ValWord cp)s))in E4.
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nv))by(unfold x2;rewrite !YuO by discriminate;exact Ln).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cp))by(unfold x2;rewrite YuO by discriminate;exact(Ypo _ _ _)).
assert(Ld2:FLOOKUP(locals x2)(strlit "dst")=Some(ValWord rd))by exact(Ypo _ _ _).
assert(Ev2:FLOOKUP(globals x2)(strlit "ev")=Some(ValWord ev))by exact Ev.
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaG in E4;[|vm_compute;reflexivity];destruct E4 as(w&E5&E6).
assert(Inv:memory w a=memory s a/\code w=Yi/\FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(locals w)(strlit "n")=Some(ValWord nv) /\exists d,FLOOKUP(locals w)(strlit "dst")=Some(ValWord d) /\w2n d+w2n nv<=w2n rec).
{ destruct(YdOK _ _ _ _ E5)as(g2&G2& [(Nz2&Et)|(Z2& ->)]);rewrite(cmp_eval _ _ _ _ cp nv Lc2 Ln2)in G2;injection G2 as G2.
- destruct(seq_none _ _ _ _ Et)as(m1&Eac&Est).
destruct(YdhJ _ _ _ _ _ Eac)as(ba&lsa&rta&va&za&Ena&Eba& ->).
assert(Ar:extra.OPT_MMAP(eval x2)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some[ValWord(nv+n2w 8)%w]).
{ cbn[extra.OPT_MMAP eval];rewrite Ln2;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
destruct(YdNB x2 za _ ba lsa rta(nv+n2w 8)%w va C2 Ena Ar(ex_intro _ hp(conj Hp2 Hpl))Eba)as(pp& -> &Bd).
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(Yo1 x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>destruct(Yd8 en za(nv+n2w 8)%w(ValWord pp)(C2:code en=Yi)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)as(hq&_&_&_&_&Mza&Gza)end.
rewrite wadd in Bd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8 in Bd.
set(m1:=set_var(strlit "dst")(ValWord pp)(set_locals(locals x2)za))in Est.
assert(Lm1:FLOOKUP(locals m1)(strlit "n")=Some(ValWord nv))by(unfold m1;rewrite YuO by discriminate;exact Ln2).
assert(Ldm:FLOOKUP(locals m1)(strlit "dst")=Some(ValWord pp))by exact(Ypo _ _ _).
assert(Evm:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(unfold m1;cbn[globals set_var set_locals];rewrite Gza;exact Ev2).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Est)as(m2&Es1&Es2).
destruct(ev_store 144 _ _ _ _ _ a Es1 Evm(YdhL _ _ _ Ldm)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&L2&G2' &C2').
assert(Evm2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2';exact Evm).
destruct(ev_store 216 _ _ _ _ _ a Es2 Evm2(YdhL _ _ _ ltac:(rewrite L2;exact Lm1))ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&L3&G3&C3).
split;[rewrite M3,M2,Mm1;reflexivity|].
split;[rewrite C3,C2';exact Cm1|].
split;[rewrite G3;exact Evm2|].
split;[rewrite L3,L2;exact Lm1|].
exists pp;split;[rewrite L3,L2;exact Ldm|change scratchStart with 2952790016 in*;lia].
- pose proof(YdOM asm.Lower cp nv g2 G2 Z2)as Fq;cbn[asm.word_cmp]in Fq.
assert(Le:w2n nv<=w2n cp).
{ destruct(N.le_gt_cases(w2n nv)(w2n cp))as[L|Lt];[exact L|apply(proj2(WORD_LO cp nv))in Lt;rewrite Lt in Fq;discriminate Fq]. }
split;[reflexivity|split;[exact C2|split;[exact Ev2|split;[exact Ln2|exists rd;split;[exact Ld2|lia]]]]]. }
destruct Inv as(Mw&Cw&Evw&Lnw&d&Ldw&Bdw).
eapply YaG in E6;[|vm_compute;reflexivity];destruct E6 as(w2&Em&E7).
destruct(call_none _ _ _ _ Em)as(bm&lsm&rtm&vm&zm&Enm&Ebm& ->).
assert(Av:YdN8 w[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
cbn[eval]in A1,A3;rewrite Ldw in A1;rewrite Lnw in A3;injection A1 as<-;injection A3 as<-.
rewrite Dw in*;split;[lia|split;[lia|right;lia]]. }
pose proof(YdON w zm _ bm lsm rtm _ a Cw Enm Av Ebm)as Mz.
set(w2:=set_locals(locals w)zm)in E7.
assert(Pk:preserves_key(strlit "ev")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
assert(Evw2:FLOOKUP(globals w2)(strlit "ev")=Some(ValWord ev)).
{ unfold w2;cbn[globals set_locals].
pose proof Enm as(vsm&_&Lkm&_);rewrite Cw in Lkm.
rewrite(YbM(strlit "ev")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock w))zm _ Cw Ebm);exact Evw. }
assert(Lnw2:FLOOKUP(locals w2)(strlit "n")=Some(ValWord nv))by(unfold w2;cbn[locals set_locals];exact Lnw).
destruct(YNu _ _ _ _ _ E7)as[Es|(m4&Es&Er)]; [destruct(ev_store 152 _ _ _ _ _ a Es Evw2(YdhL _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es Evw2(YdhL _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as(_&M4&_).
destruct(YdhK _ _ _ _ Er)as(Mt&_);rewrite Mt,M4;unfold w2;cbn[memory set_locals];rewrite Mz;exact Mw.
Qed.
  Theorem YdhO {F}(s t:state 64 F)(ev ew:word 64)ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord(n2w 0)) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YH ev ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,hcell ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Emp Fr E a Ha.
unfold Yh in E;cbn[guestFn_set_retdata body]in E.
destruct(YNu _ _ _ _ _ E)as[E1|(m&E1&E2)].
- apply YcJ2 in E1.
destruct(YNu _ _ _ _ _ E1)as[Es|(m1&Es&E1')]; [destruct(ev_store 144 _ _ _ _ _ a Es Ev(YdhM _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 144 _ _ _ _ _ a Es Ev(YdhM _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_&M1&_&G1&_).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YNu _ _ _ _ _ E1')as[Es2|(m2&Es2&E2')]; [destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M2&_&G2&_).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YNu _ _ _ _ _ E2')as[Es3|(m3&Es3&E3')]; [destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(YZD _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_&M3&_&_&_).
destruct(YdhK _ _ _ _ E3')as(Mt&_);rewrite Mt,M3,M2,M1;reflexivity.
- exfalso;destruct(YdOK _ _ _ _ E1)as(g1&G1& [(_&Ex)|(Z&_)]).
+destruct(seq_none _ _ _ _ Ex)as(x1&_&Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2&_&Ex2);destruct(seq_none _ _ _ _ Ex2)as(x3&_&Ex3);destruct(YdhK _ _ _ _ Ex3)as(_&N);exact(N eq_refl).
+cbn[eval]in G1;rewrite Ln in G1;vm_compute in G1;injection G1 as<-;vm_compute in Z;discriminate Z.
Qed.
End QoD.
Module QCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qmp Qs9 HandlerFam3 Qvw CoreSites2 Qc0 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe Qq3 CoreSites3 QeS.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
      Lemma YdhP {F} root(e u:state 64 F)q args c:map(fun a=>nth_error a 1)(allcalls(strlit "keccak256")root)=[Some(Const(n2w c))] ->c+136<dimword 64 ->lreach root e q u ->YJ q(strlit "keccak256")args ->forall vs n,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 1=Some(ValWord n) ->w2n n+136<dimword 64.
Proof.
intros M Fit R Here vs n Av N1.
pose proof(YdOQ _ _ e u q args 1 _ vs _ R Here M Av N1)as E1;cbn[eval]in E1;injection E1 as<-.
rewrite w2n_n2w,N.mod_small;lia.
Qed.
    Section OTracker.
Variable tgt:funname.
Variable pos:nat.
Definition YdhQ(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=if bool_decide(f=tgt)then match nth_error args pos with|Some(Var Local x)=>cmem x 32 env|Some(Op asm.Add[Var Local x;Const c])=>cmem x(w2n c+32)env|_=>false end else true.
Fixpoint ob(env:list(varname*N))(p:prog 64):bool:=match p with|Seq a b=>ob env a&&ob(ck(fun k=>keeps_local k a)env)b|If _ a b=>ob env a&&ob env b|While _ b=>ob(ck(fun k=>keeps_local k b)env)b|Dec y _ _ b=>ob(ck(neqv y)env)b|DecCall y _ f args b=>YdhQ env f args&&ob(cbdc y f args env)b|panLang.Call o f args=>YdhQ env f args&&match o with Some(_,Some(_,(key,h)))=>ob(ck(neqv key)env)h|_=>true end|_=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
End OTracker.
  End QCQ.
Module QCV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qmp Qs9 HandlerFam3 Qvw CoreSites2 Qc0 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Section QTracker.
Variable tgt:funname.
Variables dpos spos:nat.
Definition YdhR(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=if bool_decide(f=tgt)then match nth_error args dpos,nth_error args spos with|Some(Var Local x),Some(Const c)=>cmem x(w2n c)env|_,_=>false end else true.
Fixpoint qb(env:list(varname*N))(p:prog 64):bool:=match p with|Seq a b=>qb env a&&qb(ck(fun k=>keeps_local k a)env)b|If _ a b=>qb env a&&qb env b|While _ b=>qb(ck(fun k=>keeps_local k b)env)b|Dec y _ _ b=>qb(ck(neqv y)env)b|DecCall y _ f args b=>YdhR env f args&&qb(cbdc y f args env)b|panLang.Call o f args=>YdhR env f args&&match o with Some(_,Some(_,(key,h)))=>qb(ck(neqv key)env)h|_=>true end|_=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
End QTracker.
    End QCV.
Module QsK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QbI Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 QbI Qc0 Qs9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition SP {F}(s t:state 64 F):=forall key v,FLOOKUP(locals s)key=Some v ->exists w,FLOOKUP(locals t)key=Some w/\shape_of w=shape_of v.
Lemma SP_refl {F}(s:state 64 F):SP s s.
Proof. intros k v L;exists v;auto. Qed.
Lemma SP_trans {F}(s t u:state 64 F):SP s t ->SP t u ->SP s u.
Proof. intros A B k v L;destruct(A k v L)as(w&Lw&Sw);destruct(B k w Lw)as(w' &Lw' &Sw');exists w';split;[exact Lw'|congruence]. Qed.
Lemma SP_set {F}(s:state 64 F)x v:(forall w,FLOOKUP(locals s)x=Some w ->shape_of v=shape_of w) ->SP s(set_var x v s).
Proof.
intros H k w L;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k))as[<-|N];[exists v;split;[reflexivity|exact(H w L)]|exists w;auto].
Qed.
Lemma SP_valid {F}(s:state 64 F)x v:is_valid_value s Local x v=true ->SP s(set_var x v s).
Proof. intro V;apply SP_set;intros w L;destruct(valid_local s x v V)as(w' &L' &S);rewrite L in L';injection L' as<-;exact S. Qed.
Lemma SP_locals {F}(s t:state 64 F):locals t=locals s ->SP s t.
Proof. intros E k v L;exists v;rewrite E;auto. Qed.
  Lemma SP_restore {F}(s u:state 64 F)x val:SP(set_var x val s)u ->SP s(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros H k v L;cbn[set_locals locals];rewrite YcMM;destruct(decide(x=k))as[<-|N];[exists v;auto|].
apply H;rewrite Yhx by exact N;exact L.
Qed.
Lemma SP_call {F}(s z:state 64 F):SP s(set_locals(locals s)z).
Proof. apply SP_locals;reflexivity. Qed.
Theorem YHo {F}(x:prog 64*state 64 F):forall r t,evaluate x=(r,t) ->YcML r ->SP(snd x)t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros r t E N.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->YcML rr ->SP u v).
{ intros q u Step rr v Ev Nv;exact(IH(q,u)(YPw _ _ _ _ Step)rr v Ev Nv). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D]].
-   destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
apply SP_restore with(val:=val);exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ B N).
-   destruct(eval st e);[|injection E as<- <-;apply SP_refl].
destruct(is_valid_value _ _ _ _)eqn:Vv;injection E as<- <-;[|apply SP_refl].
destruct vk;[exact(SP_valid _ _ _ Vv)|apply SP_locals;reflexivity].
-   destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;apply SP_refl];destruct(pan_primop _ _);[|injection E as<- <-;apply SP_refl].
destruct(is_valid_value _ _ _ _)eqn:Vv;injection E as<- <-;[exact(SP_valid _ _ _ Vv)|apply SP_refl].
-   destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+injection E as<- <-;exact(Desc _ _(seq_left_run p1 p2 st)_ _ L N).
+exact(SP_trans _ _ _(Desc _ _(seq_left_run p1 p2 st)_ _ L(or_introl eq_refl))(Desc _ _(seq_right_run _ _ _ _ L)_ _ E N)).
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;apply SP_refl].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ _ E N).
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;apply SP_refl].
destruct(negb _)eqn:Z;[|injection E as<- <-;apply SP_refl].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
assert(Dc:SP st(dec_clock st))by(apply SP_locals;reflexivity).
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+destruct res;try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D];try solve[injection E as<- <-;exact(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_intror(or_introl eq_refl))))];try solve[exact(SP_trans _ _ _(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_intror(or_intror eq_refl)))) (Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))_ _ E N))].
+exact(SP_trans _ _ _(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_introl eq_refl))) (Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))_ _ E N)).
-   destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;apply SP_refl].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;apply SP_refl].
destruct(clock st=?0)eqn:C;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
+destruct(negb _)in E;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as<- <-;first[apply SP_call|destruct N as[D|[D|D]];discriminate D]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as<- <-;[|destruct N as[D|[D|D]];discriminate D].
destruct k;[|apply SP_call].
apply SP_trans with(t:=set_locals(locals st)u);[apply SP_call|].
apply SP_set;intros w Lw;destruct(valid_local st name val Valid)as(w' &L' &S');cbn[locals set_locals]in Lw;rewrite L' in Lw;injection Lw as<-;exact S'.
+destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
apply Bool.andb_true_iff in Ok as[T V].
refine(SP_trans _ _ _ _(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh(proj1(bool_decide_spec _)T)V)_ _ E N)).
apply SP_trans with(t:=set_locals(locals st)u);[apply SP_call|].
apply SP_set;intros w Lw;destruct(valid_local st binding exn V)as(w' &L' &S');cbn[locals set_locals]in Lw;rewrite L' in Lw;injection Lw as<-;exact S'.
-   destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;apply SP_refl].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as<- <-;apply SP_refl].
destruct(clock st=?0)eqn:C;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_&&_)%bool eqn:Shp;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)_ _ Tail N)as Dt.
apply SP_restore with(val:=val);refine(SP_trans _ _ _(SP_locals _ _ eq_refl)Dt).
-   destruct vk.
+destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;apply SP_refl].
destruct(lookup_kvar Local x st)as[[[old]| | ]|]eqn:Lo;try solve[injection E as<- <-;apply SP_refl].
unfold sh_mem_load in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D| (apply SP_set;intros w0 Lw;unfold lookup_kvar in Lo;rewrite Lw in Lo;injection Lo as ->;reflexivity)| (eapply SP_trans;[apply SP_set;intros w0 Lw;unfold lookup_kvar in Lo;rewrite Lw in Lo;injection Lo as ->;reflexivity|apply SP_locals;reflexivity])].
+repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D].
- unfold sh_mem_store in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D].
Qed.
End QsK.
Module QJI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YdhS {F}(s:state 64 F)i(b iv g:word 64):FLOOKUP(locals s)i=Some(ValWord iv) ->eval s(Cmp asm.Lower(Var Local i)(Const b))=Some(ValWord g) ->g<>n2w 0 ->w2n iv<w2n b.
Proof.
intros Li G Nz;cbn[eval]in G;rewrite Li in G;injection G as G;cbn[asm.word_cmp]in G.
destruct(word_lo iv b)eqn:Lo;[exact(proj1(WORD_LO iv b)Lo)|subst g;contradiction Nz;reflexivity].
Qed.
Lemma YdhT {F}(s:state 64 F)i(iv k:word 64):FLOOKUP(locals s)i=Some(ValWord iv) ->eval s(Panop Mul[Var Local i;Const k])=Some(ValWord(iv*k)%w) /\eval s(Panop Mul[Const k;Var Local i])=Some(ValWord(k*iv)%w).
Proof. intro L;split;cbn[eval extra.OPT_MMAP];rewrite L;reflexivity. Qed.
Lemma Y00(a k:word 64):w2n a*w2n k<dimword 64 ->w2n(a*k)%w=w2n a*w2n k.
Proof. intro H;unfold word_mul;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
  Theorem YdhU {F}(s:state 64 F)x i(p iv k a:word 64)b n H:H<dimword 64 ->FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->n<=w2n k ->w2n p+b*w2n k<=H -> (eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->w2n a+n<=H.
Proof.
intros Hd Lx Li Lt Ln Room E;destruct(YdhT s i iv k Li)as(M1&M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(YKX _ _ _ _ E)as(aa&bb&A1&B1&Ed);injection Ed as ->;cbn[eval]in A1;rewrite Lx in A1;injection A1 as<-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as<-.
- rewrite wadd by(rewrite Y00 by exact Mk;nia);rewrite Y00 by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite Y00 by exact Mk;nia);rewrite Y00 by exact Mk;nia.
Qed.
  End QJI.
Module Qk2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qmp HandlerFam3 Qvw Qag CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe QwN Qq3 CoreSites3 QeS QcI Qc0 Qs9 QsK QJI.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition renv:=list(varname*N).
Definition senv:=list(varname*shape).
Definition okH {F}(H:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->w2n p+c<=H.
Fixpoint sget(se:senv)(x:varname):option shape:=match se with[]=>None|(y,sh)::r=>if bool_decide(y=x)then Some sh else sget r x end.
Definition sok {F}(se:senv)(s:state 64 F):=forall x sh,sget se x=Some sh ->exists v,FLOOKUP(locals s)x=Some v/\shape_of v=sh.
Fixpoint aget(env:renv)(x:varname):option N:=match env with[]=>None|(y,c)::r=>if bool_decide(y=x)then Some c else aget r x end.
Lemma YdhV env x c:aget env x=Some c ->In(x,c)env.
Proof. induction env as[|[y d]r IH];cbn;[discriminate|];destruct(bool_decide(y=x))eqn:B;[apply bool_decide_spec in B;subst;intro E;injection E as ->;left;reflexivity|intro E;right;exact(IH E)]. Qed.
  Fixpoint cval(e:exp 64):option(word 64):=match e with|Const w=>Some w|Op asm.Add[a;b]=>match cval a,cval b with Some x,Some y=>Some(x+y)%w|_,_=>None end|Panop Mul[a;b]=>match cval a,cval b with Some x,Some y=>Some(x*y)%w|_,_=>None end|_=>None end.
Lemma YdhW {F}(s:state 64 F):forall e w,cval e=Some w ->eval s e=Some(ValWord w).
Proof.
fix IH 1;intros e w0 Cv;destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[cval]in Cv;try discriminate Cv.
- injection Cv as<-;reflexivity.
- destruct bop;try discriminate Cv;destruct l as[|a[|b[|c rest]]];try discriminate Cv.
destruct(cval a)as[x|]eqn:Ca;[|discriminate Cv];destruct(cval b)as[y|]eqn:Cb;[|discriminate Cv];injection Cv as<-.
cbn[eval extra.OPT_MMAP];rewrite(IH a x Ca),(IH b y Cb);cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct pop;try discriminate Cv;destruct l as[|a[|b[|c rest]]];try discriminate Cv.
destruct(cval a)as[x|]eqn:Ca;[|discriminate Cv];destruct(cval b)as[y|]eqn:Cb;[|discriminate Cv];injection Cv as<-.
cbn[eval extra.OPT_MMAP];rewrite(IH a x Ca),(IH b y Cb);reflexivity.
Qed.
Fixpoint pform(e:exp 64):option(varname*N):=match e with|Var Local x=>Some(x,0) |Op asm.Add[e1;e2]=>match pform e1,cval e2 with Some(x,c),Some w=>Some(x,c+w2n w) |_,_=>None end|Op asm.Add[e1;e2;e3]=>match pform e1,cval e2,cval e3 with Some(x,c),Some w,Some w'=>Some(x,c+w2n w+w2n w') |_,_,_=>None end|_=>None end.
Lemma YdhX {F}(s:state 64 F):forall e x c a,pform e=Some(x,c) ->eval s e=Some(ValWord a) ->exists p,FLOOKUP(locals s)x=Some(ValWord p) /\(w2n p+c<dimword 64 ->w2n a=w2n p+c).
Proof.
fix IH 1;intros e x c a P E;destruct e as[c0|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[pform]in P;try discriminate P.
- destruct vk;try discriminate P;injection P as<- <-;cbn[eval]in E;exists a;split;[exact E|lia].
- destruct bop;try discriminate P;destruct l as[|e1[|e2[|e3[|e4 rest]]]];try discriminate P.
2:{ destruct(pform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];destruct(cval e3)as[w'|]eqn:C3;[|discriminate P];injection P as<- <-.
cbn[eval extra.OPT_MMAP]in E;rewrite(YdhW s e2 w C2),(YdhW s e3 w' C3)in E.
destruct(eval s e1)as[[[a1]| |]|]eqn:A1;cbn in E;try discriminate E;injection E as<-.
destruct(IH e1 x1 c1 a1 P1 A1)as(p&Lp&Wa);exists p;split;[exact Lp|].
intro Lt;rewrite(proj1 WORD_ADD_0).
assert(Ww:w2n(w+w')%w=w2n w+w2n w')by(apply wadd;lia).
rewrite wadd by(rewrite Wa,Ww by lia;lia);rewrite Wa,Ww by lia;lia. }
destruct(pform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];injection P as<- <-.
destruct(YKX _ _ _ _ E)as(aa&bb&A1&B1&Ed);injection Ed as ->.
rewrite(YdhW s e2 w C2)in B1;injection B1 as<-.
destruct(IH e1 x1 c1 aa P1 A1)as(p&Lp&Wa);exists p;split;[exact Lp|].
intro Lt;rewrite wadd by(rewrite Wa by lia;lia);rewrite Wa by lia;lia.
Qed.
Definition ptr_ok(env:renv)(e:exp 64)(n:N):bool:=match pform e with Some(x,c)=>cmem x(c+n)env|None=>false end.
Lemma YdhY x n env:cmem x n env=true ->exists c,In(x,c)env/\n<=c.
Proof.
unfold cmem;intro Q;apply existsb_exists in Q as([x' c'] &I&Q);apply andb_true_iff in Q as(Q1&Q2);apply bool_decide_spec in Q1;apply N.leb_le in Q2;cbn in Q1,Q2;subst x';exists c';auto.
Qed.
Lemma YdhZ {F} H env(s:state 64 F)e n a:H<dimword 64 ->okH H env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(YdhY _ _ _ P)as(r&I&Le);destruct(YdhX s e x c a Pf E)as(p&Lp&Wa).
pose proof(O _ _ _ I Lp)as Bd;rewrite Wa by lia;lia.
Qed.
  Fixpoint gform(e:exp 64):option(varname*N):=match e with|Var Global g=>Some(g,0) |Op asm.Add[e1;e2]=>match gform e1,cval e2 with Some(x,c),Some w=>Some(x,c+w2n w) |_,_=>None end|Op asm.Add[e1;e2;e3]=>match gform e1,cval e2,cval e3 with Some(x,c),Some w,Some w'=>Some(x,c+w2n w+w2n w') |_,_,_=>None end|_=>None end.
Lemma Ydha {F}(s:state 64 F):forall e x c a,gform e=Some(x,c) ->eval s e=Some(ValWord a) ->exists p,FLOOKUP(globals s)x=Some(ValWord p) /\(w2n p+c<dimword 64 ->w2n a=w2n p+c).
Proof.
fix IH 1;intros e x c a P E;destruct e as[c0|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[gform]in P;try discriminate P.
- destruct vk;try discriminate P;injection P as<- <-;cbn[eval]in E;exists a;split;[exact E|lia].
- destruct bop;try discriminate P;destruct l as[|e1[|e2[|e3[|e4 rest]]]];try discriminate P.
2:{ destruct(gform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];destruct(cval e3)as[w'|]eqn:C3;[|discriminate P];injection P as<- <-.
cbn[eval extra.OPT_MMAP]in E;rewrite(YdhW s e2 w C2),(YdhW s e3 w' C3)in E.
destruct(eval s e1)as[[[a1]| |]|]eqn:A1;cbn in E;try discriminate E;injection E as<-.
destruct(IH e1 x1 c1 a1 P1 A1)as(p&Lp&Wa);exists p;split;[exact Lp|].
intro Lt;rewrite(proj1 WORD_ADD_0).
assert(Ww:w2n(w+w')%w=w2n w+w2n w')by(apply wadd;lia).
rewrite wadd by(rewrite Wa,Ww by lia;lia);rewrite Wa,Ww by lia;lia. }
destruct(gform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];injection P as<- <-.
destruct(YKX _ _ _ _ E)as(aa&bb&A1&B1&Ed);injection Ed as ->.
rewrite(YdhW s e2 w C2)in B1;injection B1 as<-.
destruct(IH e1 x1 c1 aa P1 A1)as(p&Lp&Wa);exists p;split;[exact Lp|].
intro Lt;rewrite wadd by(rewrite Wa by lia;lia);rewrite Wa by lia;lia.
Qed.
  Definition okG {F}(H:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->w2n p+c<=H.
Definition Ydhb(stat:renv)(e:exp 64)(n:N):bool:=match gform e with Some(g,c)=>cmem g(c+n)stat|None=>false end.
Lemma Ydhc {F} H stat(s:state 64 F)e n a:H<dimword 64 ->okG H stat s ->Ydhb stat e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O P E;unfold Ydhb in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(YdhY _ _ _ P)as(r&I&Le);destruct(Ydha s e x c a Pf E)as(p&Lp&Wa).
pose proof(O _ _ _ I Lp)as Bd;rewrite Wa by lia;lia.
Qed.
  Definition is_const(e:exp 64):bool:=match e with Const _=>true|_=>false end.
Definition vsize(se:senv)(e:exp 64):option N:=match e with|Const _=>Some 1|Var Local x=>match sget se x with Some sh=>if is_wf_shape_nil sh then Some(size_of_shape sh)else None|None=>None end|panLang.RStruct es=>if forallb is_const es then Some(N.of_nat(length es))else None|panLang.Load sh _=>if is_wf_shape_nil sh then Some(size_of_shape sh)else None|Op _ _|Panop _ _|Cmp _ _ _|Shift _ _ _|LoadByte _|Load32 _=>Some 1|_=>None end.
Lemma Ydhd {F}(s:state 64 F)es vs:forallb is_const es=true ->extra.OPT_MMAP(eval s)es=Some vs ->LENGTH(FLAT(MAP flatten vs))=N.of_nat(length es).
Proof.
revert vs;induction es as[|e0 es IH];intros vs A M;cbn[extra.OPT_MMAP]in M.
- injection M as<-;reflexivity.
- cbn[forallb]in A;apply andb_true_iff in A as(A0&A1);destruct e0;try discriminate A0.
cbn[eval]in M;destruct(extra.OPT_MMAP(eval s)es)as[vs'|]eqn:M';[|discriminate M];cbn in M;injection M as<-.
pose proof(IH vs' A1 eq_refl)as I;simpl;rewrite I;lia.
Qed.
Lemma Ydhe {F} se(s:state 64 F)e vv n:sok se s ->eval s e=Some vv ->vsize se e=Some n ->LENGTH(flatten vv)=n.
Proof.
intros So E V;destruct e as[c|vk x|es| | | |sh e1| | | | | | | | |];try discriminate V;try solve[cbn[vsize]in V;injection V as<-;cbn[eval]in E;repeat(match type of E with context[match ?zz with _=>_ end]=>destruct zz end);try discriminate E;repeat match type of E with option_map _ ?o=Some _=>destruct o;cbn in E;[|discriminate E]end;injection E as<-;reflexivity].
- destruct vk;try discriminate V;cbn[vsize]in V.
destruct(sget se x)as[sh|]eqn:G;[|discriminate V];destruct(is_wf_shape_nil sh)eqn:Wf;[|discriminate V];injection V as<-.
destruct(So _ _ G)as(w&L&Sw);cbn[eval]in E;rewrite L in E;injection E as ->.
rewrite length_flatten_eq_size_of_shape by(rewrite Sw;exact Wf);rewrite Sw;reflexivity.
- cbn[vsize]in V;destruct(forallb is_const es)eqn:A;[injection V as<-|discriminate V].
cbn[eval]in E;destruct(extra.OPT_MMAP(eval s)es)as[vs|]eqn:M;[|discriminate E];injection E as<-.
cbn[flatten];exact(Ydhd s es vs A M).
- cbn[vsize]in V;destruct(is_wf_shape_nil sh)eqn:Wf;[injection V as<-|discriminate V].
cbn[eval]in E;destruct(is_wf_shape _ _);[|discriminate E].
destruct(eval s e1)as[[[w]| |]|];try discriminate E.
pose proof(mem_load_some_shape_eq _ _ _ _ _ _ E)as Sh.
rewrite length_flatten_eq_size_of_shape by(rewrite Sh;exact Wf);rewrite Sh;reflexivity.
Qed.
Lemma Y1M(a dst:word 64)ws:w2n dst+8*LENGTH ws<=w2n a ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Le;cbn[misses_words];[exact I|].
cbn[LENGTH]in Le;pose proof(w2n_lt a)as La;change(dimword 64)with 18446744073709551616 in La.
split;[intro E;subst;lia|].
apply IH;change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite wadd by(change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;lia);change(w2n(n2w 8:word 64))with 8;lia.
Qed.
Definition cbdc2(y:varname)(f:funname)(args:list(exp 64))(env:renv):renv:=let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc")then match args with[a]=>match cval a with Some w=>(y,w2n w)::e' |None=>e' end|_=>e' end else e'.
  Section Prov.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
  Definition okIx {F}(ix:renv)(s:state 64 F):=forall i b iv,In(i,b)ix ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b.
Lemma okIx_keep {F} ix pr(s u:state 64 F):okIx ix s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okIx(ck pr ix)u.
Proof. intros O K x c p I L;destruct(ck_sub pr ix x c I)as(I' &Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Definition ipat(e:exp 64):option(varname*varname*word 64*bool):=match e with|Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]]=>Some(x,i,k,true) |Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]]=>Some(x,i,k,false) |_=>None end.
Lemma Ydhf e x i k o:ipat e=Some(x,i,k,o) ->e=(if o then Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]]else Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]]).
Proof.
unfold ipat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as<- <- <- <-;reflexivity.
Qed.
Definition Ydhg(env ix:renv)(e:exp 64)(n:N):bool:=match ipat e with|Some(x,i,k,_)=>(n<=?w2n k) &&existsb(fun ib=>bool_decide(fst ib=i) &&cmem x(snd ib*w2n k)env)ix|None=>false end.
Definition YR9(env ix:renv)(e:exp 64)(n:N):bool:=ptr_ok env e n||Ydhg env ix e n||Ydhb stat e n.
Lemma Ydhh {F} H env ix(s:state 64 F)e n a:H<dimword 64 ->okH H env s ->okIx ix s ->okG H stat s ->YR9 env ix e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O Oi Og P E;apply orb_true_iff in P as[P|P];[|exact(Ydhc H stat s e n a Hd Og P E)].
apply orb_true_iff in P as[P|P];[exact(YdhZ H env s e n a Hd O P E)|].
unfold Ydhg in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln&Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] &Ib&Q);apply andb_true_iff in Q as(Q1&Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(YdhY _ _ _ Q2)as(r&Ir&Le).
pose proof(Ydhf e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(YKX _ _ _ _ E)as(aa&bb&A1&B1&_);cbn[eval]in A1;cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p&iv&Lx&Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(YdhU s x i p iv k a bnd n H Hd Lx Li Lt Ln ltac:(nia)_).
destruct o;[left|right];exact E.
Qed.
Definition gpat(g:exp 64):option(varname*word 64):=match g with Cmp asm.Lower(Var Local i)(Const c)=>Some(i,c) |_=>None end.
Lemma Ydhi g i c:gpat g=Some(i,c) ->g=Cmp asm.Lower(Var Local i)(Const c).
Proof. unfold gpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as<- <-;reflexivity. Qed.
Definition ixadd(g:exp 64)(ix:renv):renv:=match gpat g with Some(i,c)=>(i,w2n c)::ix|None=>ix end.
Lemma Ydhj {F} g ix(s:state 64 F)w:okIx ix s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->okIx(ixadd g ix)s.
Proof.
intros O G Nz;unfold ixadd;destruct(gpat g)as[[i c]|]eqn:Gp;[|exact O].
pose proof(Ydhi g i c Gp)as ->.
intros i' b iv[Eq|I]L;[injection Eq as<- <-;exact(YdhS s i c iv w L G Nz)|exact(O _ _ _ I L)].
Qed.
Definition callok(env ix:renv)(f:funname)(args:list(exp 64)):bool:=if isW f then match wreq f args with Some rs=>forallb(fun r=>YR9 env ix(fst r)(snd r))rs|None=>false end else inS f&&forallb(fun jr=>match nth_error args(fst jr)with Some e=>YR9 env ix e(snd jr) |None=>false end)(spec f).
Definition decenv(y:varname)(e:exp 64)(env:renv):renv:=let e':=ck(neqv y)env in match pform e with Some(x,c)=>match aget env x with Some r=>if c<=?r then(y,r-c)::e' else e' |None=>e' end|None=>match gform e with Some(g,c)=>match aget stat g with Some r=>if c<=?r then(y,r-c)::e' else e' |None=>e' end|None=>e' end end.
Definition srem(k:varname)(se:senv):senv:=filter(fun p=>negb(bool_decide(fst p=k)))se.
Fixpoint chk(se:senv)(env ix:renv)(p:prog 64):bool:=match p with|Seq a b=>chk se env ix a&&chk se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b|If _ a b=>chk se env ix a&&chk se env ix b|While g b=>chk se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b|Dec y sh e b=>chk((y,sh)::se)(decenv y e env)(ck(neqv y)ix)b|DecCall y sh f args b=>callok env ix f args&&chk((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b|panLang.Call o f args=>callok env ix f args&&match o with Some(_,Some(_,(key,h)))=>chk(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h|_=>true end|panLang.Store de dv=>match Ykr de with Some _=>true|None=>match vsize se dv with Some n=>YR9 env ix de(8*n) |None=>false end end|StoreByte de _=>YR9 env ix de 1|_=>true end.
Lemma okH_keep {F} H env pr(s u:state 64 F):okH H env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okH H(ck pr env)u.
Proof. intros O K x c p I L;destruct(ck_sub pr env x c I)as(I' &Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Lemma sok_SP {F} se(s u:state 64 F):sok se s ->SP s u ->sok se u.
Proof. intros So Sp x sh G;destruct(So x sh G)as(v&L&Sv);destruct(Sp x v L)as(w&Lw&Sw);exists w;split;[exact Lw|congruence]. Qed.
Lemma YGS {F} se(s:state 64 F)y sh val:sok se s ->shape_of val=sh ->sok((y,sh)::se)(set_var y val s).
Proof.
intros So Sv x sh' G;cbn[sget]in G;destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst x;injection G as<-;exists val;split;[exact(Ypo _ _ _)|exact Sv].
- assert(N:y<>x)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in B;discriminate B).
destruct(So x sh' G)as(v&L&Sv');exists v;split;[rewrite YuO by exact N;exact L|exact Sv'].
Qed.
Lemma Ydhk k se x:sget(srem k se)x=if bool_decide(k=x)then None else sget se x.
Proof.
unfold srem;induction se as[|[y sh]r IH];[cbn;destruct(bool_decide(k=x));reflexivity|].
cbn[filter fst];destruct(bool_decide(y=k))eqn:Byk;cbn[negb].
- apply bool_decide_spec in Byk;subst y;rewrite IH;destruct(bool_decide(k=x))eqn:B;[reflexivity|];cbn[sget];rewrite B;reflexivity.
- cbn[sget];destruct(bool_decide(y=x))eqn:Byx.
+apply bool_decide_spec in Byx;subst y;destruct(bool_decide(k=x))eqn:B;[|reflexivity].
apply bool_decide_spec in B;subst k;rewrite bool_decide_eq_true_2 in Byk by reflexivity;discriminate Byk.
+rewrite IH;reflexivity.
Qed.
Lemma Ydhl {F} se(s u:state 64 F)k:sok se s ->(forall x,x<>k ->FLOOKUP(locals u)x=FLOOKUP(locals s)x) ->sok(srem k se)u.
Proof.
intros So K x sh G;rewrite Ydhk in G;destruct(bool_decide(k=x))eqn:B;[discriminate G|].
assert(N:x<>k)by(intro Q;subst;rewrite bool_decide_eq_true_2 in B by reflexivity;discriminate B).
rewrite(K x N);exact(So x sh G).
Qed.
Lemma Ydhm {F} H env(s:state 64 F)x e0 val:H<dimword 64 ->okH H env s ->okG H stat s ->eval s e0=Some val ->okH H(decenv x e0 env)(set_var x val s).
Proof.
intros Hd O Og Ev.
assert(Kp:okH H(ck(neqv x)env)(set_var x val s))by(apply(okH_keep H env _ s _ O);intros k K;apply Yhx;exact(YtA x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as ->.
destruct(YdhX s e0 y c p0 Pf Ev)as(p&Lp&Wa);pose proof(O _ _ _(YdhV _ _ _ Ag)Lp)as Bd.
rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as ->.
destruct(Ydha s e0 g c p0 Gf Ev)as(p&Lp&Wa);pose proof(Og _ _ _(YdhV _ _ _ Ag)Lp)as Bd.
rewrite Wa by lia;lia.
Qed.
Section Act.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Lemma Ydhn se env ix p(s:state 64 F)q u:lreach b e p s ->chk se env ix p=true ->okH H env s ->okIx ix s ->sok se s ->lchild p s q u ->exists se' env' ix',chk se' env' ix' q=true/\okH H env' u/\okIx ix' u/\sok se' u.
Proof.
intros At A O Oi So L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[chk]in A;repeat rewrite andb_true_iff in A.
-   exists((x,sh)::se),(decenv x e0 env),(ck(neqv x)ix);split;[exact A|split;[|split;[|exact(YGS se s x sh val So(eq_sym H1))]]].
+exact(Ydhm H env s x e0 val Hd O(HG _ _ At)H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yhx;exact(YtA x k K).
- exists se,env,ix;split;[tauto|split;[|split];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[tauto|split;[|split]].
+apply(okH_keep H env _ s u O);intros k K;exact(YeO k(p,s)K None u H0(or_introl eq_refl)).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeO k(p,s)K None u H0(or_introl eq_refl)).
+exact(sok_SP se s u So(YHo(p,s)None u H0(or_introl eq_refl))).
- exists se,env,ix;split;[destruct(negb _);tauto|split;[|split];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix));split;[exact A|split;[|split]].
+apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+exact(Ydhj g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[cbn[chk];rewrite !YdO3;exact A|].
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u)|- _=>assert(NE:YcML r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);split; [apply(okH_keep H env _ s u O);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |split;[apply(okIx_keep ix _ s u Oi);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |exact(sok_SP se(dec_clock s)u So(YHo(p,dec_clock s)r u Ev NE))]]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix);split;[exact A|split;[|split]].
+apply(okH_keep H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(Ydhl se s _ key So);intros x N;rewrite Yhx by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix);split;[exact A|split;[|split]].
3:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YGS se _ key sh val So' Hs)end. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(YdhW s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(YdNB s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite Ypo;intro Q;injection Q as<-;lia.
Qed.
Theorem Ydho se env ix q(u:state 64 F):chk se env ix b=true ->okH H env e ->okIx ix e ->sok se e ->lreach b e q u ->exists se' env' ix',chk se' env' ix' q=true/\okH H env' u/\okIx ix' u/\sok se' u.
Proof.
intros A O Oi So R;induction R as[|p s q u R IH L];[exists se,env,ix;auto|].
destruct IH as(se' &env' &ix' &A' &O' &Oi' &S');exact(Ydhn se' env' ix' p s q u R A' O' Oi' S' L).
Qed.
End Act.
  Lemma Ydhp {F} H se env ix de dv(s:state 64 F)dst v:H<dimword 64 ->chk se env ix(panLang.Store de dv)=true ->Ykr de=None ->okH H env s ->okIx ix s ->okG H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O Oi Og So D V;cbn[chk]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydhe se s dv v n So V Vs);exact(Ydhh H env ix s de(8*n)dst Hd O Oi Og A D).
Qed.
Lemma Ydhq {F} H se env ix de dv(s:state 64 F)dst:H<dimword 64 ->chk se env ix(StoreByte de dv)=true ->okH H env s ->okIx ix s ->okG H stat s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros Hd A O Oi Og D;cbn[chk]in A;exact(Ydhh H env ix s de 1 dst Hd O Oi Og A D). Qed.
Lemma Ydhr se env ix q f args:chk se env ix q=true ->YJ q f args ->callok env ix f args=true.
Proof. intros A Here;destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[chk]in A;apply andb_true_iff in A;tauto. Qed.
Lemma Ydhs {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok env ix f args=true ->isW f=true ->okH H env s ->okIx ix s ->okG H stat s ->exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;destruct(wreq f args)as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A;exact(Ydhh H env ix s x n a Hd O Oi Og(A(x,n)I)E).
Qed.
Lemma Ydht {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok env ix f args=true ->isW f=false ->okH H env s ->okIx ix s ->okG H stat s ->inS f=true/\forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(Si&A);split;[exact Si|].
intros j r x a I N E;rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(Ydhh H env ix s x r a Hd O Oi Og P E).
Qed.
  Definition params(f:funname):list(varname*shape):=match FLOOKUP Yi f with Some(ps,_)=>ps|None=>[]end.
Definition pname(f:funname)(j:nat):varname:=match nth_error(params f)j with Some(x,_)=>x|None=>strlit "" end.
Definition env0(f:funname):renv:=map(fun jr=>(pname f(fst jr),snd jr))(spec f).
Definition fcheck(f:funname):bool:=match FLOOKUP Yi f with|Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) &&chk ps(env0 f)[]bd|None=>false end.
End Prov.
Lemma Ydhu(fm:fmap varname(v 64))ks vs k:~In k ks ->FLOOKUP(fm|++ZIP(ks,vs))k=FLOOKUP fm k.
Proof.
revert fm vs;induction ks as[|k0 ks IH];intros fm vs N;[reflexivity|];destruct vs as[|v0 vs];[reflexivity|].
change(FLOOKUP((fm|+ (k0,v0)) |++ZIP(ks,vs))k=FLOOKUP fm k).
rewrite IH by(intro I;exact(N(or_intror I)));rewrite FLOOKUP_UPDATE;destruct(decide(k0=k))as[<-|_];[contradiction(N(or_introl eq_refl))|reflexivity].
Qed.
Lemma Ydhv(fm:fmap varname(v 64))ks vs j k:NoDup ks ->length ks=length vs ->nth_error ks j=Some k ->FLOOKUP(fm|++ZIP(ks,vs))k=nth_error vs j.
Proof.
revert fm vs j;induction ks as[|k0 ks IH];intros fm vs j Nd Ln Nj;[destruct j;discriminate Nj|].
destruct vs as[|v0 vs];[discriminate Ln|];cbn in Ln;injection Ln as Ln;inversion Nd as[|? ? Nin Nd'];subst.
change(FLOOKUP((fm|+ (k0,v0)) |++ZIP(ks,vs))k=nth_error(v0::vs)j).
destruct j as[|j];cbn in Nj;cbn[nth_error].
- injection Nj as<-;rewrite Ydhu by exact Nin;rewrite FLOOKUP_UPDATE;destruct(decide(k0=k0))as[_|Q];[reflexivity|contradiction Q;reflexivity].
- exact(IH _ vs j Nd' Ln Nj).
Qed.
Lemma Ydhw se x sh:sget se x=Some sh ->exists j,nth_error se j=Some(x,sh).
Proof.
induction se as[|[y sh0]r IH];cbn[sget];[discriminate|];destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst;intro E;injection E as ->;exists O;reflexivity.
- intro G;destruct(IH G)as(j&Nj);exists(S j);exact Nj.
Qed.
Lemma Ydhx(ps:list(varname*shape))(vs:list(v 64))j p v:LIST_REL(fun vshape arg=>snd vshape=shape_of arg)ps vs ->nth_error ps j=Some p ->nth_error vs j=Some v ->snd p=shape_of v.
Proof.
intro R;revert j;induction R as[|p0 v0 ps0 vs0 Hd Tl IH];intros j Np Nv;[destruct j;discriminate Np|].
destruct j;cbn in Np,Nv;[injection Np as<-;injection Nv as<-;exact Hd|exact(IH j Np Nv)].
Qed.
Lemma YSd(ps:list(varname*shape))(vs:list(v 64)):LIST_REL(fun vshape arg=>snd vshape=shape_of arg)ps vs ->length ps=length vs.
Proof. induction 1;cbn;congruence. Qed.
Lemma Ydhy {A B}(f:A->option B)xs ys k y:extra.OPT_MMAP f xs=Some ys ->nth_error ys k=Some y ->exists x,nth_error xs k=Some x/\f x=Some y.
Proof.
revert ys k;induction xs as[|x0 xs IH];intros ys k M N;cbn[extra.OPT_MMAP]in M;[injection M as<-;destruct k;discriminate N|].
destruct(f x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP f xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as<-.
destruct k as[|k];cbn in N|-*;[injection N as<-;exists x0;auto|exact(IH ys' k eq_refl N)].
Qed.
Section Entry.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Lemma entry_ok {F} H(s:state 64 F)f args bd ls rt:H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->fcheck isW wreq spec inS stat f=true -> (forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) ->chk isW wreq spec inS stat(params f)(env0 spec f)[]bd=true/\okH H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs&Av&L&_)Fc Sp;unfold lookup_code in L;rewrite C in L.
unfold fcheck,env0,pname,params in*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx&Ck);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YSd _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply Ydhv;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split.
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(Ydhy _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Ydhw ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(Ydhx _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YSd _ _ Rel);lia.
Qed.
End Entry.
  Section Global.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0[]rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
  Inductive act:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:= |act0 q u:lreach rb start q u ->act rb start q u|act1 b0 e0 p s f args bd ls rt q u:act b0 e0 p s ->YJ p f args ->isW f=false ->entry_call s f args bd ls rt ->lreach bd(set_locals ls(dec_clock s))q u ->act bd(set_locals ls(dec_clock s))q u.
Lemma Ydhz p(s:state 64 F)q u:reached rb start p s ->lreach p s q u ->reached rb start q u.
Proof. intros Rp R;induction R as[|p0 s0 q0 u0 R IH L];[exact Rp|exact(reached_child _ _ _ _ _ _ IH(Ys6 _ _ _ _ L))]. Qed.
Lemma call_child p(s:state 64 F)f args bd ls rt:YJ p f args ->entry_call s f args bd ls rt ->child_run p s bd(set_locals ls(dec_clock s)).
Proof. intros Here En;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];[exact(called_run _ _ _ _ _ _ _ En)|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. Qed.
Lemma Yk1 b0 e0 q(u:state 64 F):act b0 e0 q u ->reached rb start q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here _ En R].
- exact(Ydhz rb start q u(reached_root _ _)R).
- exact(Ydhz _ _ q u(reached_child _ _ _ _ _ _ IH(call_child p s f args bd ls rt Here En))R).
Qed.
Lemma act_step b0 e0 p(s:state 64 F)q u:act b0 e0 p s ->lchild p s q u ->act b0 e0 q u.
Proof.
intros A L;destruct A as[q0 u0 R|b1 e1 p0 s0 f args bd ls rt q0 u0 A0 Here Wf En R]; [apply act0;exact(lrs _ _ _ _ _ _ R L)|exact(act1 _ _ _ _ _ _ _ _ _ _ _ A0 Here Wf En(lrs _ _ _ _ _ _ R L))].
Qed.
Lemma okIx_nil {G}(x:state 64 G):okIx[]x.
Proof. intros i b iv I;destruct I. Qed.
Theorem Ydi0 b0 e0 q(u:state 64 F):act b0 e0 q u ->exists se env ix,chk isW wreq spec inS stat se env ix q=true/\okH H env u/\okIx ix u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(Ydho isW wreq spec inS stat H rb start C Hd HS _ _ se0 en0[]q u Root Ro(okIx_nil _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(Ydhz rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(Ydhz rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&ix&Ap&Op&Oip&Sp).
pose proof(Ydhr isW wreq spec inS stat se env ix p f args Ap Here)as Cok.
destruct(Ydht isW wreq spec inS stat H env ix f args s Hd Cok Wf Op Oip(HGall p s(Yk1 _ _ _ _ A)))as(Si&Bds).
pose proof(YN _ _ C _ _(Yk1 _ _ _ _ A))as Cs.
destruct(entry_ok isW wreq spec inS stat H s f args bd ls rt Hd Cs En(Fall f Si)Bds)as(Ab&Ob&Sb).
refine(Ydho isW wreq spec inS stat H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _[]q u Ab Ob(okIx_nil _)Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(Yk1 _ _ _ _(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(Yk1 _ _ _ _(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
  Theorem reached_split q(u:state 64 F):reached rb start q u ->(exists b0 e0,act b0 e0 q u) \/exists b0 e0 p s f args bd ls rt,act b0 e0 p s/\YJ p f args/\isW f=true/\entry_call s f args bd ls rt/\ reached bd(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Step].
- left;exists rb,start;apply act0,lr0.
- destruct IH as[(b0&e0&A)|(b0&e0&p0&s0&f&args&bd&ls&rt&A&Here&Wf&En&Rw)].
+destruct(YdNC p s q u Step)as[L|(f&args&ls&rt&Here&En& ->)];[left;exists b0,e0;exact(act_step _ _ _ _ _ _ A L)|].
destruct(isW f)eqn:Wf;[right;exists b0,e0,p,s,f,args,q,ls,rt;repeat split;try assumption;apply reached_root|].
left;exists q,(set_locals ls(dec_clock s));exact(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En(lr0 _ _)).
+right;exists b0,e0,p0,s0,f,args,bd,ls,rt;repeat split;try assumption;exact(reached_child _ _ _ _ _ _ Rw Step).
Qed.
  Theorem Ydi1 b0 e0 de dv(s:state 64 F)dst v:act b0 e0(panLang.Store de dv)s ->Ykr de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof. intros A K D V;destruct(Ydi0 _ _ _ _ A)as(se&env&ix&Ap&Op&Oip&Sp);exact(Ydhp isW wreq spec inS stat H se env ix de dv s dst v Hd Ap K Op Oip(HGall _ _(Yk1 _ _ _ _ A))Sp D V). Qed.
Theorem Ydi2 b0 e0 de dv(s:state 64 F)dst:act b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros A D;destruct(Ydi0 _ _ _ _ A)as(se&env&ix&Ap&Op&Oip&Sp);exact(Ydhq isW wreq spec inS stat H se env ix de dv s dst Hd Ap Op Oip(HGall _ _(Yk1 _ _ _ _ A))D). Qed.
Theorem Ydi3 b0 e0 q(s:state 64 F)f args:act b0 e0 q s ->YJ q f args ->isW f=true ->exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros A Here Wf;destruct(Ydi0 _ _ _ _ A)as(se&env&ix&Ap&Op&Oip&Sp).
exact(Ydhs isW wreq spec inS stat H env ix f args s Hd(Ydhr isW wreq spec inS stat se env ix q f args Ap Here)Wf Op Oip(HGall _ _(Yk1 _ _ _ _ A))).
Qed.
  End Global.
End Qk2.
Module QG1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qa4 RunInvCont.
Import SiteEm QiZ PlacedSites Qmp HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma okG_transfer {F} H stat(s u:state 64 F):okG H stat s ->(forall g c,In(g,c)stat ->FLOOKUP(globals u)g=FLOOKUP(globals s)g) ->okG H stat u.
Proof. intros O K g c p I L;rewrite(K g c I)in L;exact(O g c p I L). Qed.
  Definition gapat(a:prog 64):option(varname*exp 64):=match a with|panLang.Call(Some(Some(Global,g),None))f[x]=>if bool_decide(f=strlit "alloc")then Some(g,x)else None|_=>None end.
Lemma Ydi4 a g x:gapat a=Some(g,x) ->a=panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x].
Proof.
unfold gapat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz eqn:?;try discriminate P end).
all:try(injection P as<- <-;match goal with B:bool_decide _=true|- _=>apply bool_decide_spec in B;subst;reflexivity end).
Qed.
Definition gk(d:nat)(k:varname)(p:prog 64):bool:=call_global_check k(preserves_key k d)p.
Definition gpost(d:nat)(a:prog 64)(env:renv):renv:=match gapat a with|Some(g,x)=>let e':=ck(fun k=>negb(bool_decide(k=g)) &&preserves_key k d(strlit "alloc"))env in match cval x with Some c=>(g,w2n c)::e' |None=>e' end|None=>ck(fun k=>gk d k a)env end.
Fixpoint gtrack(d:nat)(env:renv)(p:prog 64):bool:=match p with|Seq a b=>gtrack d env a&&gtrack d(gpost d a env)b|If _ a b=>gtrack d env a&&gtrack d env b|While _ b=>gtrack d(ck(fun k=>gk d k b)env)b|Dec _ _ _ b=>gtrack d env b|DecCall _ _ f _ b=>gtrack d(ck(fun k=>preserves_key k d f)env)b|panLang.Call o f _=>match o with Some(_,Some(_,(_,h)))=>gtrack d(ck(fun k=>preserves_key k d f)env)h|_=>true end|panLang.Store de dv=>match Ykr de with Some _=>true|None=>match gform de,vsize[]dv with Some(g,c),Some n=>cmem g(c+8*n)env|_,_=>false end end|StoreByte de _=>match gform de with Some(g,c)=>cmem g(c+1)env|None=>false end|_=>true end.
Section GT.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HAg:forall g x(s:state 64 F),lreach b e(panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x])s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
End GT.
  End QG1.
Module Qv3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qag QG1.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition statT:renv:=[(strlit "u256_ws",640);(strlit "sha_pad",128);(strlit "pre_hdr_buf",96);(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)].
Definition Ydi5(g:varname):list funname:=if bool_decide(g=strlit "u256_ws")then[strlit "u256_ws_init"]else if bool_decide(g=strlit "sha_pad")then[strlit "sha256_init"]else if bool_decide(g=strlit "pre_hdr_buf")then[strlit "evm_init"]else if bool_decide(g=strlit "b2_v")then[strlit "blake2_init"]else[strlit "ripemd160_init"].
Definition sallow(g:varname)(f:funname):bool:=negb(memb f(strlit "main"::Ydi5 g)).
  Example stat_closed:forallb(fun gc=>forallb(entry_ok(fst gc)(sallow(fst gc)))(functions guestAst))statT=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YIS g c:In(g,c)statT ->forallb(entry_ok g(sallow g))(functions guestAst)=true.
Proof. intro I;pose proof stat_closed as A;rewrite forallb_forall in A;exact(A(g,c)I). Qed.
  Definition root_keeps(rb:prog 64):bool:=forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))rb)statT.
Theorem okG_reached {F} H rb(start:state 64 F):code start=Yi ->root_keeps rb=true ->okG H statT start ->forall q u,reached rb start q u ->okG H statT u.
Proof.
intros C K O q u R;apply(okG_transfer H statT start u O);intros g c I.
assert(Kg:keeps_key g(sallow g)rb=true)by(unfold root_keeps in K;rewrite forallb_forall in K;exact(K(g,c)I)).
exact(proj2(Yaf g(sallow g)(YIS g c I)rb start q u C Kg R)).
Qed.
End Qv3.
Module Qy9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QbI Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qmp HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe Qq3 CoreSites3 QbI QeS Qc0 Qs9 QsK QJI Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition ienv:=list(varname*(N*N)).
Fixpoint iget(ie:ienv)(x:varname):option(N*N):=match ie with[]=>None|(y,b)::r=>if bool_decide(y=x)then Some b else iget r x end.
Definition iok {F}(ie:ienv)(s:state 64 F):=forall x lo hi,In(x,(lo,hi))ie ->exists w,FLOOKUP(locals s)x=Some(ValWord w) /\lo<=w2n w<=hi.
Lemma Ydi6 ie x b:iget ie x=Some b ->In(x,b)ie.
Proof. induction ie as[|[y c]r IH];cbn;[discriminate|];destruct(bool_decide(y=x))eqn:B;[apply bool_decide_spec in B;subst;intro E;injection E as ->;left;reflexivity|intro E;right;exact(IH E)]. Qed.
  Definition rok {F}(rl:list(varname*varname))(s:state 64 F):=forall x y wx wy,In(x,y)rl ->FLOOKUP(locals s)x=Some(ValWord wx) ->FLOOKUP(locals s)y=Some(ValWord wy) ->w2n wy<=w2n wx.
Definition W64:N:=18446744073709551616.
Definition W63:N:=9223372036854775808.
Fixpoint aev(ie:ienv)(rl:list(varname*varname))(e:exp 64):option(N*N):=match e with|Const c=>Some(w2n c,w2n c) |Var Local x=>iget ie x|Op asm.Add[a;b]=>match aev ie rl a,aev ie rl b with Some(la,ha),Some(lb,hb)=>if ha+hb<?W64 then Some(la+lb,ha+hb)else None|_,_=>None end|Op asm.Sub[a;b]=>match aev ie rl a,aev ie rl b with|Some(la,ha),Some(lb,hb)=>if hb<=?la then Some(la-hb,ha-lb)else match a,b with Var Local x,Var Local y=>if existsb(fun p=>bool_decide(fst p=x) &&bool_decide(snd p=y))rl then Some(0,ha-lb)else None|_,_=>None end|_,_=>None end|Panop Mul[a;Const k]=>match aev ie rl a with Some(la,ha)=>if ha*w2n k<?W64 then Some(la*w2n k,ha*w2n k)else None|None=>None end|_=>None end.
Lemma Ydi7 {F} ie rl(s:state 64 F):iok ie s ->rok rl s ->forall e lo hi v,aev ie rl e=Some(lo,hi) ->eval s e=Some v ->exists w,v=ValWord w/\lo<=w2n w<=hi.
Proof.
intros O R;fix IH 1;intros e lo hi v A E;destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[aev]in A;try discriminate A.
- injection A as<- <-;cbn[eval]in E;injection E as<-;exists c;split;[reflexivity|lia].
- destruct vk;try discriminate A;destruct(O x lo hi(Ydi6 _ _ _ A))as(w&L&B);cbn[eval]in E;rewrite L in E;injection E as<-;exists w;auto.
- destruct bop;try discriminate A;destruct l as[|a[|b[|c rest]]];try discriminate A.
+destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|discriminate A].
destruct(ha+hb<?W64)eqn:Lt;[|discriminate A];apply N.ltb_lt in Lt;injection A as<- <-.
destruct(YKX _ _ _ _ E)as(wa&wb&Ea&Eb& ->).
destruct(IH a la ha _ Aa Ea)as(xa&Qa&Ba);injection Qa as<-;destruct(IH b lb hb _ Ab Eb)as(xb&Qb&Bb);injection Qb as<-.
exists(wa+wb)%w;split;[reflexivity|];rewrite wadd by(unfold W64 in Lt;change(dimword 64)with 18446744073709551616;lia);lia.
+destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|discriminate A].
cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(eval s b)as[vb|]eqn:Eb;[|discriminate E].
destruct(IH a la ha _ Aa Ea)as(xa& -> &Ba);destruct(IH b lb hb _ Ab Eb)as(xb& -> &Bb).
cbn in E;injection E as<-.
assert(Sub:forall lo' hi',lo'<=w2n xa-w2n xb<=hi' ->w2n xb<=w2n xa ->exists w,ValWord(word_sub xa xb)=ValWord w/\lo'<=w2n w<=hi').
{ intros lo' hi' Bd Le;exists(word_sub xa xb);split;[reflexivity|];rewrite word_sub_w2n;[lia|apply WORD_LS;exact Le]. }
destruct(hb<=?la)eqn:Hl;[apply N.leb_le in Hl;injection A as<- <-;apply Sub;lia|].
destruct a as[ |vka xa'| | | | | | | | | | | | | |];try discriminate A;destruct vka;try discriminate A;destruct b as[ |vkb xb'| | | | | | | | | | | | | |];try discriminate A;destruct vkb;try discriminate A.
destruct(existsb _ rl)eqn:Ex;[|discriminate A];injection A as<- <-.
apply existsb_exists in Ex as([x0 y0] &I&Q);apply andb_true_iff in Q as(Q1&Q2);apply bool_decide_spec in Q1,Q2;cbn in Q1,Q2;subst.
cbn[eval]in Ea,Eb;pose proof(R _ _ _ _ I Ea Eb)as Le;apply Sub;lia.
- destruct pop;try discriminate A;destruct l as[|a[|b[|c rest]]];try discriminate A.
2:{ destruct b;discriminate A. }
destruct b as[k| | | | | | | | | | | | | | |];try discriminate A.
destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(ha*w2n k<?W64)eqn:Lt;[|discriminate A];apply N.ltb_lt in Lt;injection A as<- <-.
cbn[eval extra.OPT_MMAP]in E;destruct(eval s a)as[va|]eqn:Ea;[|discriminate E].
destruct(IH a la ha _ Aa Ea)as(xa& -> &Ba);cbn in E;injection E as<-.
exists(xa*k)%w;split;[reflexivity|];rewrite Y00 by(unfold W64 in Lt;change(dimword 64)with 18446744073709551616;nia);nia.
Qed.
  Definition ikill(x:varname)(ie:ienv):ienv:=filter(fun p=>negb(bool_decide(fst p=x)))ie.
Definition iset(ie:ienv)(x:varname)(b:N*N):ienv:=(x,b)::ikill x ie.
Definition iassign(ie:ienv)(rl:list(varname*varname))(x:varname)(e:exp 64):ienv:=match aev ie rl e with Some b=>iset ie x b|None=>ikill x ie end.
Definition ijoin(a b:ienv):ienv:=flat_map(fun p=>match iget b(fst p)with Some(l2,h2)=>[(fst p,(N.min(fst(snd p))l2,N.max(snd(snd p))h2))] |None=>[]end)a.
Definition isub(a b:ienv):bool:=forallb(fun p=>match iget a(fst p)with Some(l,h)=>(fst(snd p)<=?l) && (h<=?snd(snd p)) |None=>false end)b.
Definition ikeep(pr:varname->bool)(ie:ienv):ienv:=filter(fun p=>pr(fst p))ie.
Lemma Ydi8 {F} pr ie(s u:state 64 F):iok ie s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->iok(ikeep pr ie)u.
Proof. intros O K x lo hi I;unfold ikeep in I;apply filter_In in I as(I&P);cbn in P;rewrite(K x P);exact(O x lo hi I). Qed.
Lemma Y7W {F} x ie(s u:state 64 F):iok ie s ->(forall k,k<>x ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->iok(ikill x ie)u.
Proof.
intros O K y lo hi I;unfold ikill in I;apply filter_In in I as(I&P);cbn in P.
assert(N:y<>x)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
rewrite(K y N);exact(O y lo hi I).
Qed.
Lemma Ydi9 {F} x b ie(s:state 64 F)w:iok ie s ->fst b<=w2n w<=snd b ->iok(iset ie x b)(set_var x(ValWord w)s).
Proof.
intros O B y lo hi[Eq|I].
- injection Eq as<- Eb;subst b;exists w;split;[exact(Ypo _ _ _)|exact B].
- unfold ikill in I;apply filter_In in I as(I&P);cbn in P.
assert(N:x<>y)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
rewrite YuO by exact N;exact(O y lo hi I).
Qed.
Lemma YdiA {F} a b(s:state 64 F):iok a s ->iok(ijoin a b)s.
Proof.
intros O x lo hi I;unfold ijoin in I;apply in_flat_map in I as([y[l1 h1]] &Ia&Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|];[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as<- <- <-.
destruct(O y l1 h1 Ia)as(w&L&B);exists w;split;[exact L|lia].
Qed.
Lemma YdiB {F} a b(s:state 64 F):iok b s ->iok(ijoin a b)s.
Proof.
intros O x lo hi I;unfold ijoin in I;apply in_flat_map in I as([y[l1 h1]] &Ia&Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|]eqn:G;[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as<- <- <-.
destruct(O y l2 h2(Ydi6 _ _ _ G))as(w&L&B);exists w;split;[exact L|lia].
Qed.
Lemma YdiC {F} a b(s:state 64 F):isub a b=true ->iok a s ->iok b s.
Proof.
intros Sb O x lo hi I;unfold isub in Sb;rewrite forallb_forall in Sb;pose proof(Sb _ I)as P;cbn in P.
destruct(iget a x)as[[l h]|]eqn:G;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(O x l h(Ydi6 _ _ _ G))as(w&L&B);exists w;split;[exact L|lia].
Qed.
  Section Post.
Variable rl:list(varname*varname).
Definition refT(g:exp 64)(ie:ienv):ienv:=match g with|Cmp asm.Lower a b=>let ie1:=match b with Var Local y=>match aev ie rl a,iget ie y with Some(la,_),Some(ly,hy)=>if la+1<=?hy then iset ie y(N.max ly(la+1),hy)else ie|_,_=>ie end|_=>ie end in match a with Var Local x=>match aev ie rl b,iget ie1 x with Some(_,hb),Some(lx,hx)=>if(1<=?hb) && (lx<=?hb-1)then iset ie1 x(lx,N.min hx(hb-1))else ie1|_,_=>ie1 end|_=>ie1 end|Cmp asm.Less(Var Local x)b=>match aev ie rl b,iget ie x with|Some(_,hb),Some(lx,hx)=>if(hx<?W63) && (hb<?W63) && (1<=?hb) && (lx<=?hb-1)then iset ie x(lx,N.min hx(hb-1))else ie|_,_=>ie end|_=>ie end.
Lemma lower_true {F}(s:state 64 F)a b w:eval s(Cmp asm.Lower a b)=Some(ValWord w) ->w<>n2w 0 ->exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\w2n va<w2n vb.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lo va vb)eqn:Lo;[exact(proj1(WORD_LO va vb)Lo)|subst w;contradiction Nz;reflexivity].
Qed.
Lemma less_true {F}(s:state 64 F)a b w:eval s(Cmp asm.Less a b)=Some(ValWord w) ->w<>n2w 0 ->exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\word_lt va vb=true.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lt va vb)eqn:Lt;[reflexivity|subst w;contradiction Nz;reflexivity].
Qed.
Lemma lt_small(va vb:word 64):word_lt va vb=true ->w2n va<W63 ->w2n vb<W63 ->w2n va<w2n vb.
Proof.
intros Lt A B;rewrite word_lt_Zs in Lt;unfold Zs in Lt;change(INT_MIN 64)with W63 in Lt;unfold W63 in*.
destruct(N.leb_spec 9223372036854775808(w2n va));[lia|];destruct(N.leb_spec 9223372036854775808(w2n vb));[lia|].
apply Z.ltb_lt in Lt;lia.
Qed.
Lemma refT_ok {F} g ie(s:state 64 F)w:iok ie s ->rok rl s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->iok(refT g ie)s.
Proof.
intros O R G Nz;destruct g as[ | | | | | | | | | | |cm a b| | | |];try exact O;destruct cm;try exact O.
2:{ destruct(less_true s a b w G Nz)as(va&vb&Ea&Eb&Lt).
cbn[refT];destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O.
destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|exact O];destruct(iget ie x)as[[lx hx]|]eqn:Gx;[|exact O].
destruct((hx<?W63) && (hb<?W63) && (1<=?hb) && (lx<=?hb-1))eqn:Cond;[|exact O].
repeat rewrite andb_true_iff in Cond;destruct Cond as(((C1&C2) &_) &_);apply N.ltb_lt in C1,C2.
destruct(Ydi7 ie rl s O R b lb hb _ Ab Eb)as(xb&Qb&Bb);injection Qb as<-.
destruct(O x lx hx(Ydi6 _ _ _ Gx))as(wx&Lx&Bx);cbn[eval]in Ea;rewrite Lx in Ea;injection Ea as ->.
pose proof(lt_small va vb Lt ltac:(lia)ltac:(lia))as Ltn.
intros z lo hi[Eq|I];[injection Eq as<- <- <-;exists va;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I&_);exact(O z lo hi I). }
destruct(lower_true s a b w G Nz)as(va&vb&Ea&Eb&Lt).
cbn[refT].
set(I1:=match b with Var Local y=>match aev ie rl a,iget ie y with Some(la,_),Some(ly,hy)=>if la+1<=?hy then iset ie y(N.max ly(la+1),hy)else ie|_,_=>ie end|_=>ie end).
assert(O1:iok I1 s).
{ unfold I1;destruct b as[ |vk y| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O.
destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|exact O];destruct(iget ie y)as[[ly hy]|]eqn:Gy;[|exact O];destruct(la+1<=?hy)eqn:Le;[|exact O].
apply N.leb_le in Le;destruct(Ydi7 ie rl s O R a la ha _ Aa Ea)as(xa&Qa&Ba);injection Qa as<-.
destruct(O y ly hy(Ydi6 _ _ _ Gy))as(wy&Ly&By);cbn[eval]in Eb;rewrite Ly in Eb;injection Eb as ->.
intros z lo hi[Eq|I];[injection Eq as<- <- <-;exists vb;split;[exact Ly|lia]|].
unfold ikill in I;apply filter_In in I as(I&_);exact(O z lo hi I). }
clearbody I1.
destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O1;destruct vk;try exact O1.
destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|exact O1].
destruct(iget I1 x)as[[lx hx]|]eqn:Gx;[|exact O1];destruct((1<=?hb) && (lx<=?hb-1))eqn:C;[|exact O1].
apply andb_true_iff in C as(_&C);apply N.leb_le in C.
destruct(Ydi7 ie rl s O R b lb hb _ Ab Eb)as(xb&Qb&Bb);injection Qb as<-.
destruct(O1 x lx hx(Ydi6 _ _ _ Gx))as(wx&Lx&Bx);cbn[eval]in Ea;rewrite Lx in Ea;injection Ea as ->.
intros z lo hi[Eq|I];[injection Eq as<- <- <-;exists va;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I&_);exact(O1 z lo hi I).
Qed.
  Definition refF(g:exp 64)(ie:ienv):ienv:=match g with|Cmp asm.Equal(Var Local x)(Const c)=>match iget ie x with Some(lx,hx)=>if(lx=?w2n c) && (lx+1<=?hx)then iset ie x(lx+1,hx)else ie|None=>ie end|_=>ie end.
Lemma refF_ok {F} g ie(s:state 64 F):iok ie s ->eval s g=Some(ValWord(n2w 0)) ->iok(refF g ie)s.
Proof.
intros O G;destruct g as[ | | | | | | | | | | |cm a b| | | |];try exact O;destruct cm;try exact O.
destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O;destruct b as[c| | | | | | | | | | | | | | |];try exact O.
cbn[refF];destruct(iget ie x)as[[lx hx]|]eqn:Gx;[|exact O];destruct((lx=?w2n c) && (lx+1<=?hx))eqn:C;[|exact O].
apply andb_true_iff in C as(C1&C2);apply N.eqb_eq in C1;apply N.leb_le in C2.
destruct(O x lx hx(Ydi6 _ _ _ Gx))as(wx&Lx&Bx).
cbn[eval]in G;rewrite Lx in G;injection G as G;cbn[asm.word_cmp]in G.
assert(Ne:wx<>c)by(intro Q;subst;rewrite bool_decide_eq_true_2 in G by reflexivity;vm_compute in G;discriminate G).
assert(Nw:w2n wx<>w2n c)by(intro Q;apply Ne;apply w2n_11;exact Q).
intros z lo hi[Eq|I];[injection Eq as<- <- <-;exists wx;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I&_);exact(O z lo hi I).
Qed.
End Post.
    Definition iwiden(a b:ienv):ienv:=flat_map(fun p=>match iget b(fst p)with|Some(l2,h2)=>[(fst p,(if l2<?fst(snd p)then 0 else fst(snd p),if snd(snd p)<?h2 then(if h2<?W63 then W63-1 else W64-1)else snd(snd p)))] |None=>[]end)a.
Lemma YdiD {F} a b(s:state 64 F):iok a s ->iok(iwiden a b)s.
Proof.
intros O x lo hi I;unfold iwiden in I;apply in_flat_map in I as([y[l1 h1]] &Ia&Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|];[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as<- <- <-.
destruct(O y l1 h1 Ia)as(w&L&B);exists w;split;[exact L|].
pose proof(w2n_lt w)as Lw;change(dimword 64)with 18446744073709551616 in Lw;unfold W64.
destruct(l2<?l1);destruct(N.ltb_spec h1 h2);try destruct(N.ltb_spec h2 W63);unfold W63 in*;lia.
Qed.
Fixpoint ifix(f:ienv->ienv)(n:nat)(J:ienv):option ienv:=match n with O=>None|S n=>if isub(f J)J then Some J else ifix f n(iwiden J(f J))end.
Lemma YdiE {F} f n J0 J:ifix f n J0=Some J ->isub(f J)J=true/\forall s:state 64 F,iok J0 s ->iok J s.
Proof.
revert J0;induction n as[|n IH];intros J0 E;cbn in E;[discriminate E|].
destruct(isub(f J0)J0)eqn:Sb;[injection E as<-;split;[exact Sb|auto]|].
destruct(IH _ E)as(C&M);split;[exact C|intros s O;apply M,YdiD,O].
Qed.
Lemma YdiF f n J:isub(f J)J=true ->ifix f(S n)J=Some J.
Proof. intro C;cbn;rewrite C;reflexivity. Qed.
Section PostDef.
Variable rl:list(varname*varname).
Fixpoint post(p:prog 64)(ie:ienv){struct p}:ienv:=match p with|Assign Local x e=>iassign ie rl x e|Seq a b=>ijoin(post a ie)(post b(post a ie)) |Dec y _ e b=>filter(fun q=>bool_decide(fst q=y))ie++ikill y(post b(iassign ie rl y e)) |If _ a b=>ijoin(post a ie)(post b ie) |While g b=>match ifix(fun J0=>post b(refT rl g J0))8 ie with Some J1=>J1|None=>ikeep(fun k=>keeps_local k p)ie end|DecCall y _ _ _ b=>filter(fun q=>bool_decide(fst q=y))ie++ikill y(post b(ikill y ie)) |_=>ikeep(fun k=>keeps_local k p)ie end.
Definition rlkeep(p:prog 64):bool:=forallb(fun xy=>keeps_local(fst xy)p&&keeps_local(snd xy)p&&nobind(fst xy)p&&nobind(snd xy)p)rl.
End PostDef.
Lemma YdiG rl a b:rlkeep rl(Seq a b)=true ->rlkeep rl a=true/\rlkeep rl b=true.
Proof.
unfold rlkeep;rewrite !forallb_forall;intro H;split;intros xy I;pose proof(H xy I)as P;cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
Qed.
Lemma YdiH {F} rl p(s t:state 64 F)r:rlkeep rl p=true ->rok rl s ->evaluate(p,s)=(r,t) ->YcML r ->rok rl t.
Proof.
intros K R E N x y wx wy I Lx Ly;unfold rlkeep in K;rewrite forallb_forall in K;pose proof(K(x,y)I)as P;cbn[fst snd]in P.
repeat rewrite andb_true_iff in P;destruct P as(((Kx&Ky) &_) &_).
rewrite(YeO x(p,s)Kx r t E N)in Lx;rewrite(YeO y(p,s)Ky r t E N)in Ly;exact(R x y wx wy I Lx Ly).
Qed.
Lemma YdiI {F} k sh f args q(s t:state 64 F)r:evaluate(DecCall k sh f args q,s)=(r,t) ->YcML r ->exists val u last,child_run(DecCall k sh f args q)s q(set_var k val(set_locals(locals s)u)) /\ evaluate(q,set_var k val(set_locals(locals s)u))=(r,last) /\t=set_locals(res_var(locals last)(k,FLOOKUP(locals s)k))last.
Proof.
intros E Nr;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(clock s=?0)eqn:C;[injection E as<- _;destruct Nr as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r0|]z]eqn:Run;[destruct r0|];try solve[injection E as<- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- _;destruct Nr as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r' last]eqn:Body;injection E as<- <-.
exists v,z,last;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|split;[exact Body|reflexivity]].
Qed.
Theorem YdiJ {F} rl(x:prog 64*state 64 F):forall ie r t,rlkeep rl(fst x)=true ->iok ie(snd x) ->rok rl(snd x) ->evaluate x=(r,t) ->YcML r ->iok(post rl(fst x)ie)t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros ie r t K O R E N.
assert(Desc:forall q u,child_run p st q u ->forall ie' rr v,rlkeep rl q=true ->iok ie' u ->rok rl u ->evaluate(q,u)=(rr,v) ->YcML rr ->iok(post rl q ie')v).
{ intros q u Step ie' rr v Kq Oq Rq Ev Nv;exact(IH(q,u)(YPw _ _ _ _ Step)ie' rr v Kq Oq Rq Ev Nv). }
assert(Dflt:iok(ikeep(fun k=>keeps_local k p)ie)t).
{ apply(Ydi8 _ ie st t O);intros k Kk;exact(YeO k(p,st)Kk r t E N). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];try exact Dflt.
-   cbn[post].
pose proof E as E0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
assert(Kd:rlkeep rl p=true/\forall xy,In xy rl ->fst xy<>x/\snd xy<>x).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;split.
- intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
- intros xy I;pose proof(K xy I)as P;cbn[nobind keeps_local]in P;repeat rewrite andb_true_iff in P.
destruct P as(((_&_) & (N1&_)) & (N2&_));split;intro Q;[rewrite Q,bool_decide_eq_true_2 in N1 by reflexivity|rewrite Q,bool_decide_eq_true_2 in N2 by reflexivity];discriminate. }
destruct Kd as(Kp&Nx).
assert(Oi:iok(iassign ie rl x e)(set_var x val st)).
{ unfold iassign;destruct(aev ie rl e)as[[lo hi]|]eqn:A.
- destruct(Ydi7 ie rl st O R e lo hi val A V)as(w& -> &Bw);exact(Ydi9 x(lo,hi)ie st w O Bw).
- apply(Y7W x ie st _ O);intros k Nk;apply YuO;intro Q;exact(Nk(eq_sym Q)). }
assert(Ri:rok rl(set_var x val st)).
{ intros a b wa wb I La Lb;destruct(Nx(a,b)I)as(Na&Nb);cbn in Na,Nb.
rewrite YuO in La by(intro Q;exact(Na(eq_sym Q)));rewrite YuO in Lb by(intro Q;exact(Nb(eq_sym Q)));exact(R a b wa wb I La Lb). }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ _ Kp Oi Ri B N)as Op.
intros z lo hi I;apply in_app_iff in I as[I|I].
+apply filter_In in I as(I&P);apply bool_decide_spec in P;cbn in P;subst z.
destruct(O x lo hi I)as(w&L&Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];rewrite L,FLOOKUP_UPDATE;destruct(decide(x=x))as[_|Q];[reflexivity|contradiction Q;reflexivity].
+unfold ikill in I;apply filter_In in I as(I&P);cbn in P.
assert(Nz:x<>z)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
destruct(Op z lo hi I)as(w&L&Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];destruct(FLOOKUP(locals st)x);[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM]; (destruct(decide(x=z))as[Q|_];[contradiction|exact L]).
-   destruct vk;[|exact Dflt];cbn[post].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[v|]eqn:V;[|injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|destruct N as[D|[D|D]];discriminate D].
unfold iassign;destruct(aev ie rl e)as[[lo hi]|]eqn:A.
+destruct(Ydi7 ie rl st O R e lo hi v A V)as(w& -> &Bw);exact(Ydi9 x(lo,hi)ie st w O Bw).
+apply(Y7W x ie st _ O);intros k Nk;apply YuO;intro Q;exact(Nk(eq_sym Q)).
-   cbn[post];destruct(YdiG rl p1 p2 K)as(K1&K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+injection E as<- <-;apply YdiA;exact(Desc _ _(seq_left_run p1 p2 st)_ _ _ K1 O R L N).
+apply YdiB.
pose proof(Desc _ _(seq_left_run p1 p2 st)_ _ _ K1 O R L(or_introl eq_refl))as O1.
exact(Desc _ _(seq_right_run _ _ _ _ L)_ _ _ K2 O1(YdiH rl p1 st u None K1 R L(or_introl eq_refl))E N).
-   cbn[post].
assert(K12:rlkeep rl p1=true/\rlkeep rl p2=true).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K;split;rewrite forallb_forall;intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _).
+apply YdiA;exact(Desc _ _ Step _ _ _(proj1 K12)O R E N).
+apply YdiB;exact(Desc _ _ Step _ _ _(proj2 K12)O R E N).
-   cbn[post].
destruct(ifix(fun J0=>post rl p(refT rl e J0))8 ie)as[J|]eqn:Fx;[|exact Dflt].
destruct(YdiE(F:=F)_ _ _ _ Fx)as(Cl&Mono);pose proof(Mono st O)as OJ.
assert(Kb:rlkeep rl p=true)by(unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;exact P).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact OJ].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
rewrite ?fix_clock_evaluate in E.
assert(Or:iok(refT rl e J)(dec_clock st))by exact(refT_ok rl e J st w OJ R G Nz).
assert(Rd:rok rl(dec_clock st))by exact R.
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
assert(BodyOk:forall rr,o=rr ->YcML rr ->iok J u).
{ intros rr ->Nr;exact(YdiC _ _ u Cl(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ _ Kb Or Rd B Nr)). }
destruct o as[res|].
+destruct res;try solve[injection E as<- <-;destruct N as[D|[D|D]];discriminate D];try solve[injection E as<- <-;exact(BodyOk _ eq_refl(or_intror(or_introl eq_refl)))].
pose proof(BodyOk _ eq_refl(or_intror(or_intror eq_refl)))as Ou.
pose proof(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))J _ _ K Ou(YdiH rl p(dec_clock st)u _ Kb Rd B(or_intror(or_intror eq_refl)))E N)as Fin.
cbn[post]in Fin;rewrite(YdiF _ 7 J Cl)in Fin;exact Fin.
+pose proof(BodyOk _ eq_refl(or_introl eq_refl))as Ou.
pose proof(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))J _ _ K Ou(YdiH rl p(dec_clock st)u _ Kb Rd B(or_introl eq_refl))E N)as Fin.
cbn[post]in Fin;rewrite(YdiF _ 7 J Cl)in Fin;exact Fin.
-   cbn[post].
destruct(YdiI _ _ _ _ _ _ _ _ E N)as(val&u&last&Child&Ev& ->).
assert(Kd:rlkeep rl p=true/\forall xy,In xy rl ->fst xy<>x/\snd xy<>x).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;split.
- intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
- intros xy I;pose proof(K xy I)as P;cbn[nobind keeps_local]in P;repeat rewrite andb_true_iff in P.
destruct P as(((_&_) & (N1&_)) & (N2&_));split;intro Q;[rewrite Q,bool_decide_eq_true_2 in N1 by reflexivity|rewrite Q,bool_decide_eq_true_2 in N2 by reflexivity];discriminate. }
destruct Kd as(Kp&Nx).
assert(Oi:iok(ikill x ie)(set_var x val(set_locals(locals st)u))).
{ apply(Y7W x ie st _ O);intros k Nk;rewrite YuO by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
assert(Ri:rok rl(set_var x val(set_locals(locals st)u))).
{ intros a b wa wb I La Lb;destruct(Nx(a,b)I)as(Na&Nb);cbn in Na,Nb.
rewrite YuO in La by(intro Q;exact(Na(eq_sym Q)));rewrite YuO in Lb by(intro Q;exact(Nb(eq_sym Q)));exact(R a b wa wb I La Lb). }
pose proof(Desc _ _ Child _ _ _ Kp Oi Ri Ev N)as Op.
intros z lo hi I;apply in_app_iff in I as[I|I].
+apply filter_In in I as(I&P);apply bool_decide_spec in P;cbn in P;subst z.
destruct(O x lo hi I)as(w&L&Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];rewrite L;cbn[res_var];rewrite FLOOKUP_UPDATE;destruct(decide(x=x))as[_|Q];[reflexivity|contradiction Q;reflexivity].
+unfold ikill in I;apply filter_In in I as(I&P);cbn in P.
assert(Nz:x<>z)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
destruct(Op z lo hi I)as(w&L&Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];destruct(FLOOKUP(locals st)x);cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM]; (destruct(decide(x=z))as[Q|_];[contradiction|exact L]).
Qed.
  Definition vsz(se:senv)(e:exp 64):option N:=match e with|RField _(Var Local x)=>match sget se x with Some(Comb shs)=>if forallb(fun sh=>match sh with One=>true|_=>false end)shs then Some 1 else None|_=>None end|_=>vsize se e end.
Lemma YdiK {F} se(s:state 64 F)e vv n:sok se s ->eval s e=Some vv ->vsz se e=Some n ->LENGTH(flatten vv)=n.
Proof.
intros So E V;destruct e as[ | |es|i e1| | | | | | | | | | | |];try exact(Ydhe se s _ vv n So E V).
cbn[vsz]in V;destruct e1 as[ |vk x| | | | | | | | | | | | | |];try discriminate V;destruct vk;try discriminate V.
destruct(sget se x)as[[|shs|nm]|]eqn:G;try discriminate V;destruct(forallb _ shs)eqn:A;[injection V as<-|discriminate V].
destruct(So x _ G)as(w&L&Sw);cbn[eval]in E;rewrite L in E.
destruct w as[wv|vs|nm fs];cbn in Sw;try discriminate Sw;injection Sw as Sw.
destruct(i<?LENGTH vs)eqn:Li;[injection E as<-|discriminate E];apply N.ltb_lt in Li.
assert(Iv:In(EL i vs)vs).
{ assert(LL:forall l:list(panSem.v 64),LENGTH l=N.of_nat(length l))by(clear;induction l as[|a r IH];cbn[LENGTH length];[reflexivity|rewrite IH;lia]).
rewrite EL_nth by exact Li;apply nth_In;rewrite LL in Li;lia. }
rewrite forallb_forall in A;pose proof(A(shape_of(EL i vs)))as P.
rewrite<-Sw in P;specialize(P(in_map _ _ _ Iv)).
destruct(EL i vs)as[wv| |];cbn in P;try discriminate P;reflexivity.
Qed.
Section Track.
Variable rl:list(varname*varname).
Variable stat:renv.
Definition ipat2(e:exp 64):option(varname*exp 64*word 64):=match e with|Op asm.Add[Var Local b;Panop Mul[E;Const k]]=>Some(b,E,k) |_=>None end.
Lemma YdiL e b E k:ipat2 e=Some(b,E,k) ->e=Op asm.Add[Var Local b;Panop Mul[E;Const k]].
Proof. unfold ipat2;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as<- <- <-;reflexivity. Qed.
Definition gpat2(e:exp 64):option(varname*exp 64*word 64):=match e with|Op asm.Add[Var Global g;Panop Mul[E;Const k]]=>Some(g,E,k) |_=>None end.
Lemma YdiM e g E k:gpat2 e=Some(g,E,k) ->e=Op asm.Add[Var Global g;Panop Mul[E;Const k]].
Proof. unfold gpat2;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as<- <- <-;reflexivity. Qed.
  Definition iptr(env:renv)(ie:ienv)(e:exp 64)(n:N):bool:=match ipat2 e with|Some(b,E,k)=>match aev ie rl E with Some(_,h)=>cmem b(h*w2n k+n)env|None=>ptr_ok env e n end|None=>match gpat2 e with|Some(g,E,k)=>match aev ie rl E,aget stat g with Some(_,h),Some r=>(h*w2n k+n<=?r) |_,_=>ptr_ok env e n end|None=>ptr_ok env e n end end.
Lemma YdiN {F} H env ie(s:state 64 F)e n a:H<dimword 64 ->okH H env s ->okG H stat s ->iok ie s ->rok rl s ->iptr env ie e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O G Oi R P E;unfold iptr in P.
destruct(ipat2 e)as[[[b E0]k]|]eqn:Ip.
2:{ destruct(gpat2 e)as[[[g E0]k]|]eqn:Gp;[|exact(YdhZ H env s _ n a Hd O P E)].
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(YdhZ H env s _ n a Hd O P E)].
destruct(aget stat g)as[r|]eqn:Ag;[|exact(YdhZ H env s _ n a Hd O P E)].
apply N.leb_le in P;pose proof(YdiM e g E0 k Gp)as ->.
destruct(YKX _ _ _ _ E)as(pa&mb&Ea&Mb&Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(G _ _ _(YdhV _ _ _ Ag)Ea)as Rm.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Ydi7 ie rl s Oi R E0 lo h ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite Y00 by exact Mk';lia);rewrite Y00 by exact Mk';lia. }
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(YdhZ H env s _ n a Hd O P E)].
pose proof(YdiL e b E0 k Ip)as ->.
destruct(YdhY _ _ _ P)as(r&Ir&Le).
destruct(YKX _ _ _ _ E)as(pa&mb&Ea&Mb&Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(O _ _ _ Ir Ea)as Rm.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Ydi7 ie rl s Oi R E0 lo h ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite Y00 by exact Mk';lia);rewrite Y00 by exact Mk';lia.
Qed.
Fixpoint itrk(se:senv)(env:renv)(ie:ienv)(p:prog 64):bool:=match p with|Seq a b=>rlkeep rl a&&itrk se env ie a&&itrk se(ck(fun k=>keeps_local k a)env)(post rl a ie)b|If g a b=>itrk se env(refT rl g ie)a&&itrk se env(refF g ie)b|While g b=>rlkeep rl b&&match ifix(fun J0=>post rl b(refT rl g J0))8 ie with|Some J=>itrk se(ck(fun k=>keeps_local k b)env)(refT rl g J)b|None=>false end|Dec y sh e b=>itrk((y,sh)::se)(decenv stat y e env)(iassign ie rl y e)b|DecCall y sh _ _ b=>itrk((y,sh)::se)(ck(neqv y)env)(ikill y ie)b|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>itrk(srem key se)(ck(neqv key)env)(ikill key ie)h|_=>true end|panLang.Store de dv=>match Ykr de with Some _=>true|None=>match vsz se dv with Some n=>iptr env ie de(8*n) |None=>false end end|StoreByte de _=>iptr env ie de 1|_=>true end.
Section TA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis Hd:H<dimword 64.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis RK:forall p(s:state 64 F),lreach b e p s ->rok rl s.
Lemma YdiO(s:state 64 F)x e0 val ie:iok ie s ->rok rl s ->eval s e0=Some val ->iok(iassign ie rl x e0)(set_var x val s).
Proof.
intros O R V;unfold iassign;destruct(aev ie rl e0)as[[lo hi]|]eqn:A.
- destruct(Ydi7 ie rl s O R e0 lo hi val A V)as(w& -> &Bw);exact(Ydi9 x(lo,hi)ie s w O Bw).
- apply(Y7W x ie s _ O);intros k Nk;apply YuO;intro Q;exact(Nk(eq_sym Q)).
Qed.
Lemma YdiP se env ie p(s:state 64 F)q u:lreach b e p s ->itrk se env ie p=true ->okH H env s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' ie',itrk se' env' ie' q=true/\okH H env' u/\iok ie' u/\sok se' u.
Proof.
intros At A O Oi So L;pose proof(RK _ _ At)as R.
destruct L;cbn[itrk]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decenv stat x e0 env),(iassign ie rl x e0);split;[exact A|split;[|split]].
+exact(Ydhm(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)stat H env s x e0 val Hd O(HG _ _ At)H0).
+exact(YdiO s x e0 val ie Oi R H0).
+exact(YGS se s x sh val So(eq_sym H1)).
- exists se,env,ie;split;[tauto|split;[|split];assumption].
- destruct A as((Ka&_) &Ab);exists se,(ck(fun k=>keeps_local k p)env),(post rl p ie);split;[exact Ab|split;[|split]].
+apply(okH_keep H env _ s u O);intros k K;exact(YeO k(p,s)K None u H0(or_introl eq_refl)).
+exact(YdiJ rl(p,s)ie None u Ka Oi R H0(or_introl eq_refl)).
+exact(sok_SP se s u So(YHo(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+exists se,env,(refT rl g ie);split;[tauto|split;[exact O|split;[|exact So]]].
apply negb_true_iff in Z;exact(refT_ok rl g ie s w Oi R H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+exists se,env,(refF g ie);split;[tauto|split;[exact O|split;[|exact So]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Oi H0).
- destruct A as(Kb&A);destruct(ifix(fun J0=>post rl p(refT rl g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdiE(F:=F)_ _ _ _ Fx)as(Cl&Mono).
exists se,(ck(fun k=>keeps_local k p)env),(refT rl g J);split;[exact A|split;[|split]].
+apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+lazymatch goal with G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>exact(refT_ok rl g J s w(Mono s Oi)R G Nz:iok _(dec_clock s))end.
+intros x sh G;exact(So x sh G).
- destruct A as(Kb&A);destruct(ifix(fun J0=>post rl p(refT rl g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(YdiE(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcML r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),J;split;[cbn[itrk];rewrite Kb,(YdiF _ 7 J Cl),YdO3;exact A|split;[|split]]; [apply(okH_keep H env _ s u O);intros k K;exact(YeO k(p,dec_clock s)K r u Ev NE) |refine(YdiC _ _ u Cl(YdiJ rl(p,dec_clock s)(refT rl g J)r u Kb _ R Ev NE));exact(refT_ok rl g J s w(Mono s Oi)R G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YHo(p,dec_clock s)r u Ev NE))]end.
- exists(srem key se),(ck(neqv key)env),(ikill key ie);split;[exact A|split;[|split]].
+apply(okH_keep H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(Y7W key ie s _ Oi);intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Ydhl se s _ key So);intros x N;rewrite Yhx by(intro Q;exact(N(eq_sym Q)));reflexivity.
- exists((key,sh)::se),(ck(neqv key)env),(ikill key ie);split;[exact A|split;[|split]].
+apply(okH_keep H env _ s _ O);intros k K;rewrite Yhx by exact(YtA key k K);reflexivity.
+apply(Y7W key ie s _ Oi);intros k Nk;rewrite Yhx by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
exact(YGS se _ key sh val So' H2).
Qed.
Theorem YdiQ se env ie q(u:state 64 F):itrk se env ie b=true ->okH H env e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' ie',itrk se' env' ie' q=true/\okH H env' u/\iok ie' u/\sok se' u.
Proof.
intros A O Oi So R;induction R as[|p s q u R IH L];[exists se,env,ie;auto|].
destruct IH as(se' &env' &ie' &A' &O' &Oi' &S');exact(YdiP se' env' ie' p s q u R A' O' Oi' S' L).
Qed.
Theorem YdiR se env ie de dv(s:state 64 F)dst v:itrk se env ie b=true ->okH H env e ->iok ie e ->sok se e ->lreach b e(panLang.Store de dv)s ->Ykr de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A O Oi So R K D V;destruct(YdiQ se env ie _ s A O Oi So R)as(se' &env' &ie' &A' &O' &Oi' &S').
cbn[itrk]in A';rewrite K in A';destruct(vsz se' dv)as[n|]eqn:Vs;[|discriminate A'].
rewrite(YdiK se' s dv v n S' V Vs);exact(YdiN H env' ie' s de(8*n)dst Hd O'(HG _ _ R)Oi'(RK _ _ R)A' D).
Qed.
End TA.
End Track.
End Qy9.
Module QM6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qc0 Qs9 Qk2 Qv3 Qy9 QeS.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Y23:=Yh guestFn_divmnu.
Definition dv_ps:=params(strlit "divmnu").
Definition dv_rl:=[(strlit "m",strlit "n")].
Definition dv_env:renv:=[(strlit "q",128);(strlit "r",64)].
Definition dv_ie:ienv:=[(strlit "m",(1,16));(strlit "n",(1,8))].
Example dv_checked:itrk dv_rl statT dv_ps dv_env dv_ie Y23=true/\ (keeps_local(strlit "m")Y23&&nobind(strlit "m")Y23&&keeps_local(strlit "n")Y23&&nobind(strlit "n")Y23)=true/\ root_keeps Y23=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdiS {F}(e s:state 64 F)H de dv dst v:code e=Yi ->H<dimword 64 ->okH H dv_env e ->iok dv_ie e ->rok dv_rl e ->sok dv_ps e ->okG H statT e ->lreach Y23 e(panLang.Store de dv)s ->Ykr de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros C Hd O Oi R So G Rs K D V.
destruct dv_checked as(A&Kmn&Rk).
repeat rewrite andb_true_iff in Kmn;destruct Kmn as(((Km&Nm) &Kn) &Nn).
assert(HG:forall p(x:state 64 F),lreach Y23 e p x ->okG H statT x).
{ intros p x Rx;exact(okG_reached H Y23 e C Rk G p x(Y8 _ _ _ _ Rx)). }
assert(RK:forall p(x:state 64 F),lreach Y23 e p x ->rok dv_rl x).
{ intros p x Rx a b wa wb I La Lb;destruct I as[Eq|[]];injection Eq as<- <-.
rewrite(YjI _ _ e p x(proj2(andb_true_iff _ _)(conj Km Nm))Rx)in La.
rewrite(YjI _ _ e p x(proj2(andb_true_iff _ _)(conj Kn Nn))Rx)in Lb.
exact(R _ _ wa wb(or_introl eq_refl)La Lb). }
exact(YdiR dv_rl statT H Y23 e Hd HG RK dv_ps dv_env dv_ie de dv s dst v A O Oi So Rs K D V).
Qed.
End QM6.
Module Qca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiZ Qeh PlacedSites HandlerFam3 Qvw CoreSites2 Qrv Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qv3 Qy9 QM6 SiteTracker.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Fixpoint subs(p:prog 64):list(prog 64):=p::match p with|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>subs b|Seq a b|If _ a b=>subs a++subs b|panLang.Call(Some(_,Some(_,(_,h))))_ _=>subs h|_=>[]end.
Lemma YdiT p:In p(subs p).
Proof. destruct p;left;reflexivity. Qed.
Lemma YdiU:forall p q r,In q(subs p) ->In r(subs q) ->In r(subs p).
Proof.
fix IH 1;intros p q r Iq Ir;destruct p;cbn[subs]in Iq|-*;destruct Iq as[<-|Iq];try exact Ir;right;try match goal with o:option _|- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-*end;first[exact(IH _ _ _ Iq Ir)|destruct Iq|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ Iq Ir))].
Qed.
Lemma lchild_sub {F} p(s:state 64 F)q u:lchild p s q u ->In q(subs p).
Proof.
destruct 1;cbn[subs];try(right;apply YdiT);try(right;apply in_app_iff;left;apply YdiT);try(right;apply in_app_iff;right;apply YdiT).
- destruct(negb _);right;apply in_app_iff;[left|right];apply YdiT.
- left;reflexivity.
Qed.
Lemma lreach_sub {F} root(e:state 64 F)q u:lreach root e q u ->In q(subs root).
Proof. induction 1 as[|p s q u R IH L];[apply YdiT|exact(YdiU _ _ _ IH(lchild_sub _ _ _ _ L))]. Qed.
Fixpoint callees(p:prog 64):list funname:=match p with|Dec _ _ _ b|While _ b=>callees b|Seq a b|If _ a b=>callees a++callees b|DecCall _ _ g _ b=>g::callees b|panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>callees h|_=>[]end|_=>[]end.
Lemma YK4:forall p q f args,In q(subs p) ->YJ q f args ->In f(callees p).
Proof.
fix IH 1;intros p q f args Iq Here;destruct p;cbn[subs]in Iq;cbn[callees];destruct Iq as[<-|Iq];try(cbn[YJ]in Here;try contradiction;destruct Here as[->_];left;reflexivity);try match goal with o:option _|- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-*end;first[exact(IH _ _ _ _ Iq Here)|(right;exact(IH _ _ _ _ Iq Here))|destruct Iq|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ _ Iq Here))].
Qed.
Definition bodyof(f:funname):prog 64:=match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Lemma entry_body {F}(s:state 64 F)f args b ls rt:code s=Yi ->entry_call s f args b ls rt ->b=bodyof f.
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L;unfold bodyof.
destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_&&_)%bool;[injection L as<- _ _;reflexivity|discriminate L].
Qed.
Section Closure.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:list funname).
Hypothesis Cs:code start=Yi.
Hypothesis Croot:forall f,In f(callees root) ->In f C.
Hypothesis Cclosed:forall g f,In g C ->In f(callees(bodyof g)) ->In f C.
Theorem YdiV q(u:state 64 F):reached root start q u ->lreach root start q u \/exists g,In g C/\In q(subs(bodyof g)).
Proof.
induction 1 as[|p s q u R IH Step];[left;apply lr0|].
pose proof(YN _ _ Cs _ _ R)as Cp.
destruct(YdNC p s q u Step)as[L|(f&args&ls&rt&Here&En& ->)].
- destruct IH as[A|(g&Ig&Iq)];[left;exact(lrs _ _ _ _ _ _ A L)|right;exists g;split;[exact Ig|exact(YdiU _ _ _ Iq(lchild_sub _ _ _ _ L))]].
- right;exists f;rewrite(entry_body s f args q ls rt Cp En);split;[|apply YdiT].
destruct IH as[A|(g&Ig&Ip)].
+exact(Croot f(YK4 _ _ f args(lreach_sub _ _ _ _ A)Here)).
+exact(Cclosed g f Ig(YK4 _ _ f args Ip Here)).
Qed.
End Closure.
Definition nostore(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>false|_=>true end.
  Definition dvC:=[strlit "nlz32";strlit "div64by32"].
Example dvC_ok:forallb(fun f=>memb f dvC)(callees Y23)=true/\ forallb(fun g=>forallb(fun f=>memb f dvC)(callees(bodyof g)))dvC=true/\ forallb(fun g=>forallb nostore(subs(bodyof g)))dvC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YdiW {G}(e s:state 64 G)H de dv dst v:code e=Yi ->H<dimword 64 ->okH H dv_env e ->iok dv_ie e ->rok dv_rl e ->sok dv_ps e ->okG H statT e ->reached Y23 e(panLang.Store de dv)s ->Ykr de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros C Hd O Oi R So Gk Rs K D V.
destruct dvC_ok as(A1&A2&A3).
destruct(YdiV Y23 e dvC C(fun f I=>YsY f dvC(proj1(forallb_forall _ _)A1 f I)) (fun g f Ig If=>YsY f dvC(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A2 g Ig)f If))_ _ Rs)as[L|(g&Ig&Iq)].
- exact(YdiS e s H de dv dst v C Hd O Oi R So Gk L K D V).
- exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS.
Qed.
End Qca.
Module Qalf.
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
Import Qam QN QT QU QQ Qbe Qax Qaa QaZ Qad QaIw QaN QAr Qar Qae.
Import Parameters.
Import Qar QAr QaM.
Import alignment.
Import Qar Qlc.
Import ProtectedGlobal.
Import QaSw QAT QdH QaM Qsr QyY QaQ QAr Qae.
Import finite_map alist.
Import QN QT QU QJ Qad QaZ QaQ QyY Qaa QoR Qar QaN QaK QgM QaX QAT QaO Qax Qam QQ QbX QaT.
Import SourceSemantics.
Import Qsr QaSw QAr QaQ Qae.
Import panSem.
Import asm.
Import Qae Qar Qsr QaWd QaWc QAr QaQ QyY QT Qam QaK QaO QiF Qad Qax QN Qa7 QU QaM QJ QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7j QWx Qa7 QaO QaK QgI QyP Qf0 Qar QtU QbX QbY Qbe Qr7 QaN QyY Qg2 Qsr QaSw QAr QaQ Qae.
Import Base.
Import QafN QaSw QHE QaWT QtU Qsg QaWU QHh Q5A QaWY Qa75 Qa16 Qa7 Qa1A Qa19 Qa76 Qam QyP QaWZ QaK QaO QaWa QN Qab QaWy QaX3 Qax QaN Qa72 Q53 QdH QaZ Qg2 QaQ Qsr QyY QaWS Qar Qad QT QU QQ QAr.
Import QaWc Qae Qaa QaWV QaWj QaX5 QaWd.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Example leaf_item_binding:YaGy=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item") (YcmW(strlit "arr")1)Ycma.
Proof. reflexivity. Qed.
Local Transparent Yi.
Local Example leaf_constructor_lookup:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)], (Yh guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
  Theorem decoded_leaf_cache {F}(s t:state 64 F)hp fp sp arr path path_len flag p n lo hi out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "arr")arr ->Yrp s arr 2 lo hi ->hi<dimword 64 ->FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(YaGy,s)=(Some(panSem.Return out),t) ->exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\ memory t(hp+n2w 48)%w=panSem.Word ptr/\memory t(hp+n2w 56)%w=panSem.Word len/\ lo<=w2n ptr/\w2n ptr+w2n len<=hi/\memory t hp=panSem.Word(n2w 1) /\memory t(hp+n2w 16)%w=panSem.Word n.
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(YaH2 s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)as(Returned&_&_).
rewrite leaf_item_binding in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&body&ls&rt&val&parsed&last&Args&Look&Parse&Tail& ->).
destruct(YcmY s parsed(strlit "arr")arr 1 2 lo hi args body ls rt val Map Arr Rows ltac:(lia)Limit Args Look Parse)as(tag&ptr&len&total& -> &Lo&Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:QtU.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(Y0d _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)as(Mapped&Ordered&Pointers&_&_).
unfold Ycma in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(values&leaf&le&sh&result&made&last' &Values&Lookup&Construct&Finish& ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as<-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY|+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len) |+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:Ya make(strlit "nib")path/\Ya make(strlit "nlen")path_len/\ Ya make(strlit "vptr")ptr/\Ya make(strlit "vlen")len).
{ unfold Ya;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A&B&X&Y).
pose proof(YcmZ make made hp path path_len ptr len result C(proj1 Pointers)A B X Y Construct)as(_&Ptr&Len).
pose proof(YcIp make made hp path path_len ptr len result C(proj1 Pointers)A B X Y Construct)as Tag.
assert(Sc:YAw(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(Y5G make made hp result C(proj1 Pointers) (proj1(proj2 Ordered))Sc Construct)as(-> &_&_&_).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:Ya leaf_entry(strlit "lf")hp)by(unfold leaf_entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:Ya leaf_entry(strlit "p")p/\Ya leaf_entry(strlit "n")n)by(unfold leaf_entry,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval&Nval).
destruct(Yc4 _ _ _ _ _ _ Finish)as(u&First&Next).
destruct(Yc4 _ _ _ _ _ _ Next)as(v&Second&Return).
destruct(Ybr _ _ _ _ First)as(Lu&_).
assert(Lf:Ya u(strlit "lf")hp)by(unfold Ya;now rewrite Lu).
assert(Nf:Ya u(strlit "n")n)by(unfold Ya;now rewrite Lu).
destruct(YbT leaf_entry u _(Var Local(strlit "p"))_ _(Ybj leaf_entry _ _(n2w 8)Leaf)Pval First)as(_&_&Keep1).
destruct(YbT u v _(Var Local(strlit "n"))_ _(Ybj u _ _(n2w 16)Lf)Nf Second)as(_&Stored2&Keep2).
pose proof(f_equal(@memory _ _) (YbW5 _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off[->| ->];rewrite Keep2,Keep1;try reflexivity;intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|split]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite<-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- change(memory last'(hp+n2w 16)%w=panSem.Word n);rewrite Mem;exact Stored2.
Qed.
Definition decoded_extras {F}(s:state 64 F)(live:word 64->Prop)kinds:=holds(indexed_cache_nodes live)(memory s) /\witness_edges s live kinds.
  Lemma decoded_extras_old {F}(s t:state 64 F)hp live kinds:YjO(w2n hp)live kinds ->decoded_extras s live kinds ->YO0 s t hp ->decoded_extras t live kinds.
Proof.
intros Blocks(Cache&Edges)Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=Yc6(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yq by lia;lia. }
split.
- apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n&I& ->);apply Field;[assumption|pose proof(YkQ(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+rewrite Field by(first[exact I|rewrite K;cbn[Yc6];lia]);exact E.
+intros i B;unfold Ylm,slot_address;rewrite Field by(first[exact I|rewrite K;cbn[Yc6];lia]);exact(E i B).
Qed.
  Lemma decoded_extras_extend {F}(s:state 64 F)live kinds base k:decoded_extras s live kinds ->~live base ->aligned 3 base ->ordinaryDomain(base+n2w 16)%w ->w2n(theWord(memory s(base+n2w 16)%w))<=heapEnd ->match k with hashed_block=>True|extension_block=>theWord(memory s(base+n2w 48)%w)<>base|branch_block=>forall i,i<16 ->Ylm(memory s)base i<>base|leaf_block=>True end ->decoded_extras s(fun n=>live n \/n=base)(Ygy kinds base k).
Proof.
intros(Cache&Edges)Fresh Al Dom Len Own;split.
- intros n[I| ->];[exact(Cache n I)|exact(conj Al(conj Dom Len))].
- intros n[I| ->].
+unfold Ygy;destruct(decide(n=base))as[->|_];[contradiction|exact(Edges n I)].
+unfold Ygy;destruct(decide(base=base))as[_|N];[exact Own|contradiction].
Qed.
Lemma fresh_cache_domain(base:word 64):sourceBase<=w2n base ->w2n base+32<=scratchStart ->aligned 3 base ->ordinaryDomain(base+n2w 16)%w.
Proof.
intros Low High Al;assert(P:w2n(base+n2w 16)%w=w2n base+16)by(apply Yq;change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia).
apply Y7L;[rewrite P;lia|rewrite P;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
change((w2n base+16)mod 8=0);rewrite N.add_mod by discriminate;rewrite Al;reflexivity.
Qed.
Local Lemma trie_blocks_raise hp upper kinds live:hp<=upper ->YjO hp live kinds ->YjO upper live kinds.
Proof.
intros Grow[Fit Sep];split;[intros n In;exact(N.le_trans _ _ _(Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends(hp base:word 64)kinds live kind:YjO(w2n hp)live kinds ->w2n hp<=w2n base ->forall node,live node ->(live node \/node=base) /\Ygy kinds base kind node=kinds node.
Proof.
intros(Fit&_)Grow n In;split;[left;exact In|].
unfold Ygy;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn[Yc6]in Fit;lia.
Qed.
Theorem decoded_step_extras {F}(s t:state 64 F) (hp fp sp input size:word 64)lo hi kinds live out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->Ykp s hp lo hi kinds live ->decoded_extras s live kinds ->evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->exists next ks more,Yn t next/\w2n hp<=w2n next/\ Ykp t next lo hi ks more/\ (forall n,live n ->more n/\ks n=kinds n) /\ Ycmx(w2n hp)live more/\ YcnG t next lo hi ks more out/\decoded_extras t more ks.
Proof.
intros M Arena Order P N Low High Upper(Layout&Graph&Values)Extras Run.
pose proof(Yb7l s t hp fp sp input size out M Arena Order P N Run)as Keep.
pose proof(decoded_extras_old s t hp live kinds Layout Extras Keep)as OldX.
pose proof Order as(HBase&HCap&_&_&_&HAl&_).
assert(Below:forall n,live n ->w2n n+Yc6(kinds n)<=w2n hp)by exact(proj1 Layout).
pose proof(Ycn1 _ _ hp _ _ Layout Graph Keep)as Structure.
pose proof(YcmR _ _ hp lo hi _ _ Layout Values Keep)as Payload.
destruct(Ycmm s t hp fp sp input size lo hi out M Arena Order P N Low High Upper Run)as[(Empty&End)|(count&entry&final&Map&Pointers&ArenaOrder&Size&Arr&Rows&Pe&Ne&Mem&G&Case)].
{ exists hp,kinds,live;split;[exact(proj1 End)|split;[lia|]].
split;[exact(conj Layout(conj Structure Payload))|split;[intros q Q;auto|]].
split;[intros q Q;now left|].
split;[left;exists(n2w 0);split;[exact Empty|left;reflexivity]|exact OldX]. }
destruct Case as[(-> &Pair)|(-> &Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=Yac hp(n2w 32))in*.
destruct(Yb7i entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)as(arm&end_arm&base&path&plen&flag&MappedArm&PtrArm&OrderArm&GrowArm&OldCells&A&Ps&Ns&Compact&GArm&MArm&Arm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(Ycmn entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(YaH0 arm end_arm out Arm)as[Leaf|Extension].
+destruct(decoded_leaf_cache arm end_arm base fp sp hp path plen flag input size lo hi out MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia)Compact Ps Ns Leaf)as(ptr&len&Answer&Value&Length&L&H&Tag&Cache16).
destruct(YaH2 arm end_arm base fp sp path plen flag input size out MappedArm PtrArm OrderArm Compact Ps Ns Leaf)as(_&Room&Next&ONext&_).
set(next:=Yac base(n2w 64))in*.
set(ks:=Ygy kinds base leaf_block).
set(more:=fun n=>live n \/n=base).
pose proof(Ycn2(memory t)(memory t)base(w2n next)lo hi kinds live leaf_block(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)Room Structure Payload(fun _ _=>eq_refl)ltac:(rewrite Mem,MArm;exact Tag)Logic.I(YcmT(memory t)base lo hi ptr len ltac:(rewrite Mem,MArm;exact Value)ltac:(rewrite Mem,MArm;exact Length)L H))as(New&NewGraph&NewValue).
exists next,ks,more;split;[unfold Yn;rewrite G,GArm;exact(proj1 Next)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q[Q| ->];[now left|right;lia]|].
split;[left;exists base;split;[exact Answer|right;right;reflexivity]|].
pose proof OrderArm as(BLo&_&_&_&_&BAl&_);pose proof ONext as(_&NHi&_).
apply(decoded_extras_extend t live kinds base leaf_block OldX).
*intro Lb;pose proof(Below base Lb);pose proof(YkQ(kinds base));lia.
*exact BAl.
*apply fresh_cache_domain;[exact BLo|lia|exact BAl].
*rewrite Mem,MArm,Cache16;cbn[theWord];change heapEnd with 33806089704;change scratchStart with 2952790016 in HCap;lia.
*exact Logic.I.
+destruct(Ycmr arm end_arm base fp sp hp input size path plen(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)as(record&Answer&Record&_).
destruct(YaHM arm end_arm base fp sp(n2w 0)[]hp input size path plen(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm eq_refl Logic.I A Ps Ns Compact Extension)as((fresh&Ret&_&_&_&End&_&Fields&_) &_).
rewrite Answer in Ret;unfold Yus in Ret;injection Ret as Match;subst fresh.
exists base,kinds,live.
split;[unfold Yn;rewrite G,GArm;exact(proj1 End)|split;[lia|]].
split;[exact(conj(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)(conj Structure Payload))|split;[intros q Q;auto|]].
split;[intros q Q;now left|].
split;[|exact OldX].
right;exists ExtensionFrame,record,hp;split;[exact Answer|split;[now left|split;[exact Available|]]].
split.
*unfold Ycmo,Yrp,descriptor in*;rewrite Mem,MArm;exact Record.
*split;[exact Logic.I|split;[rewrite Mem,MArm;exact Fields|]].
intros q Q;left;exact(proj1 Layout q Q).
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=Yac hp(n2w 272))in*.
change(w2n hp+272<=w2n base)in Size.
destruct(Ycmq entry final base fp sp hp input size lo hi out Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record&Answer&Record&Link&Tag&Zeros).
destruct(YaHJ entry final base fp sp(n2w 0)[]hp input size out Map Pointers ArenaOrder eq_refl Logic.I Arr Pe Ne Branch)as((fresh&Ret&_&_&_&End&ONext&Fields&_) &_).
rewrite Answer in Ret;unfold Yus in Ret;injection Ret as Match;subst fresh.
set(next:=Yac base(n2w 176))in*.
assert(Room:w2n base+176<=w2n next).
{ pose proof(proj1(proj2 ArenaOrder))as B;change(w2n base<=2952790016)in B.
exact(proj1(YaHP base 176 ltac:(change(w2n base+176+7<18446744073709551616);lia))). }
assert(NextEdges:YET(fun n=>live n \/n=base)branch_block(memory t)base).
{ intros j J;left;unfold Ylm,slot_address.
rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;reflexivity. }
assert(Zero:memory t(base+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Mem;exact(Zeros 21 ltac:(lia)). }
pose proof(Ycn2(memory t)(memory t)base(w2n next)lo hi kinds live branch_block(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)Room Structure Payload(fun _ _=>eq_refl)ltac:(rewrite Mem;exact Tag)NextEdges(YcmU _ _ _ _ Zero))as(New&NewGraph&NewValue).
exists next,(Ygy kinds base branch_block),(fun n=>live n \/n=base).
split;[unfold Yn;rewrite G;exact(proj1 End)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q[Q| ->];[now left|right;lia]|].
split.
2: { pose proof ONext as(_&NHi&_).
assert(BAl:aligned 3 base)by(unfold base,Yac;apply aligned_align).
assert(Bnz:base<>n2w 0)by(intro Z;rewrite Z in Size;change(w2n(n2w 0:word 64))with 0 in Size;lia).
apply(decoded_extras_extend t live kinds base branch_block OldX).
*intro Lb;pose proof(Below base Lb);pose proof(YkQ(kinds base));lia.
*exact BAl.
*apply fresh_cache_domain;[lia|lia|exact BAl].
*rewrite Mem;replace 16 with(8*2)by lia;rewrite Zeros by lia;cbn[theWord];change heapEnd with 33806089704;cbn;lia.
*intros j J;unfold Ylm,slot_address;rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;cbn[theWord];intro E;apply Bnz;symmetry;exact E. }
right;exists(BranchFrame 0),record,hp;split;[exact Answer|split;[now right|]].
split;[change(w2n hp+272<=w2n next);lia|].
split.
+unfold Ycmo,Yrp,descriptor in*;rewrite Mem;exact Record.
+split.
*exists base;split;[right;reflexivity|split;[unfold Ygy;destruct(decide _);congruence|rewrite Mem;exact Link]].
*split;[rewrite Mem;exact Fields|].
intros q[Q| ->].
-- left;rewrite(proj2(fresh_kind_extends hp base kinds live branch_block Layout ltac:(lia)q Q)).
exact(proj1 Layout q Q).
-- right;change(w2n hp+272<=w2n base);exact Size.
Qed.
End Qalf.
Module Qalg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import Qan QaQ QgF QyY Qaa Qr9 QoR QgM.
Import QaX QAT QbX QGF.
Import QaM QaL9 QAr.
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
Import alignment.
Import finite_map alist.
Import panSem.
Import asm.
Import Base.
Import alignment.
Import QFA Qalf Qsr QyY QaSw QgL QaT0 QaL9 QGF QgF Qae QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition node_cells(kinds:word 64->trie_block_kind)(live:word 64->Prop)(a:word 64):Prop:=exists n,live n/\w2n n<=w2n a/\w2n a+8<=w2n n+Yc6(kinds n).
Definition YdiX(m:YxU)(kinds:word 64->trie_block_kind)(live:word 64->Prop):Prop:=forall n,live n ->match kinds n with|hashed_block=>True|extension_block=>theWord(m(n+n2w 48)%w)<>n|branch_block=>forall i,i<16 ->Ylm m n i<>n|leaf_block=>True end.
Definition YdiY(hp:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=node_cells kinds live;holds:=fun m=>holds(Ylx kinds live)m/\holds(YdPv hp kinds live)m/\ holds(indexed_cache_nodes live)m/\YdiX m kinds live/\(forall n,live n ->w2n n+Yc6(kinds n)<=w2n hp)|}.
intros m m' Same(G&V&C&E&B).
assert(Field:forall n o,live n ->o+8<=Yc6(kinds n) ->m'(n+n2w o)%w=m(n+n2w o)%w).
{ intros n o In Fit;apply Same;exists n;split;[exact In|].
pose proof(B n In);pose proof(w2n_lt hp);assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply Yq;lia).
rewrite P;lia. }
split;[|split;[|split;[|split;[|exact B]]]].
- apply(holds_local _ m m');[|exact G];intros a(n&In&Edge).
pose proof(B n In);pose proof(w2n_lt hp);destruct(YcIu(kinds n)n a ltac:(lia)Edge);apply Same;exists n;split;[exact In|lia].
- apply(holds_local _ m m');[|exact V];intros a Cell;destruct(YcfG _ _ _ Cell)as(n&off&In& -> &Fit&_);exact(Field n off In Fit).
- apply(holds_local _ m m');[|exact C];intros a(n&In& ->);apply Field;[exact In|pose proof(YkQ(kinds n));lia].
- intros n In;pose proof(E n In)as En;destruct(kinds n)eqn:K;try exact En.
+rewrite Field by(first[exact In|rewrite K;cbn[Yc6];lia]);exact En.
+intros i I;unfold Ylm,slot_address;rewrite Field by(first[exact In|rewrite K;cbn[Yc6];lia]);exact(En i I).
Defined.
Lemma YdiZ {F}(s:state 64 F)hp live kinds:YM2 s hp live kinds<->Yn s hp/\YjO(w2n hp)live kinds/\(forall n,live n ->w2n YG+16<=w2n n) /\holds(YdiY hp kinds live)(memory s).
Proof.
split.
- intros(H&B&G&Fl&V&C&E);split;[exact H|split;[exact B|split;[exact Fl|]]].
exact(conj G(conj V(conj C(conj E(proj1 B))))).
- intros(H&B&Fl&G&V&C&E&_);exact(conj H(conj B(conj G(conj Fl(conj V(conj C E)))))).
Qed.
  Lemma Ydia hp kinds live out:YjO(w2n hp)live kinds ->(forall n,live n ->Yg2 out<=w2n n) ->owned_below(YdiY hp kinds live)hp/\YzR(YdiY hp kinds live)YcZ YcY out.
Proof.
intros(Fit&_)Above.
assert(Range:forall a,cells(YdiY hp kinds live)a ->Yg2 out<=w2n a/\w2n a+8<=w2n hp).
{ intros a(n&In&L&U);specialize(Fit n In);specialize(Above n In);lia. }
split;[intros a R;exact(proj2(Range a R))|apply YcGN;intros a R;exact(proj1(Range a R))].
Qed.
  Definition Ydib(m:YxU)(h:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):Prop:=forall n off,live n ->YU3(kinds n)=Some off -> (n2w 0<+theWord(m(n+n2w(off+8))%w))%w=true ->YdPt(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))<=w2n h \/w2n h+16<=w2n(byte_align(theWord(m(n+n2w off)%w))).
Definition YQk(h hp:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=node_cells kinds live;holds:=fun m=>holds(YdiY hp kinds live)m/\Ydib m h kinds live|}.
intros m m' Same(D&A);split;[exact(holds_local(YdiY hp kinds live)m m' Same D)|].
destruct D as(_&_&_&_&B).
assert(Field:forall n o,live n ->o+8<=Yc6(kinds n) ->m'(n+n2w o)%w=m(n+n2w o)%w).
{ intros n o In Fit;apply Same;exists n;split;[exact In|].
pose proof(B n In);pose proof(w2n_lt hp);assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply Yq;lia).
rewrite P;lia. }
intros n off In Key;assert(Fit:off+16<=Yc6(kinds n))by(destruct(kinds n);cbn[YU3 Yc6]in Key|-*;try discriminate;injection Key as<-;lia).
rewrite !Field by(first[exact In|lia]);exact(A n off In Key).
Defined.
Lemma Ydic h hp hp' kinds live m:w2n hp<=w2n hp' ->holds(YQk h hp kinds live)m ->holds(YQk h hp' kinds live)m.
Proof.
intros G((Gr&V&C&E&B) &A);split;[|exact A].
split;[exact Gr|split;[exact(YdQ0 hp hp' kinds live m G V)|split;[exact C|split;[exact E|intros n In;pose proof(B n In);lia]]]].
Qed.
    Definition Ydid {F}(s:state 64 F)h root:=exists hp out sec live kinds,Yn s hp/\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp/\ Yg2 out<=w2n h/\(forall n,live n ->Yg2 out<=w2n n) /\ (forall n,live n ->w2n n+Yc6(kinds n)<=w2n h \/w2n h+16<=w2n n) /\ YjO(w2n hp)live kinds/\(forall n,live n ->w2n YG+16<=w2n n) /\ holds(YQk h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=Word sec/\YfX live root.
  End Qalg.
Module Qalh.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Import lemmas.
Import QoR.
Import Parameters.
Import QaQ Qaa QoR QgM.
Import QaX QAT QbX.
Import QaM QAr.
Import alist.
Import finite_map.
Import option.
Import alignment.
Import Parameters SourceSemantics.
Import panSem.
Import asm.
Import Base.
Import QFA QaQ Qalf QHE.
Import alignment.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ydie(base:word 64)o:sourceBase<=w2n base ->o mod 8=0 ->w2n base+o+8<=scratchStart ->aligned 3 base ->ordinaryDomain(base+n2w o)%w.
Proof.
intros Low Om High Al;assert(P:w2n(base+n2w o)%w=w2n base+o)by(apply Yq;change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia).
apply Y7L;[rewrite P;lia|rewrite P;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
change((w2n base+o)mod 8=0);rewrite N.add_mod by discriminate;rewrite Al,Om;reflexivity.
Qed.
  Definition YB1(hp h:word 64)kinds(live:word 64->Prop)(ptr len:word 64):Prop:=YdPu hp kinds live ptr len/\((n2w 0<+len)%w=true ->YdPt ptr len<=w2n h \/w2n h+16<=w2n(byte_align ptr)).
    End Qalh.
Module Qali.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QaQ Qwp Qr9.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX Qwp QGF QAr QWU.
Import alignment.
Import QZs.
Definition indexed_path_witness {F}(s:state 64 F)h hp out dst root sec live kinds:=FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ Yg2 out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\ holds(YcGF h root sec)(memory s) /\YjO(w2n hp)live kinds/\holds(Ylx kinds live)(memory s) /\YfX live root/\Yxa s(w2n hp)live kinds/\Yx5 s(w2n h+16)live kinds.
Import Qalg QZs Qae.
  Definition YnN {F}(s:state 64 F)(h hp out root sec:word 64)live kinds:=Yn s hp/\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp/\ Yg2 out<=w2n h/\(forall n,live n ->Yg2 out<=w2n n) /\ (forall n,live n ->w2n n+Yc6(kinds n)<=w2n h \/w2n h+16<=w2n n) /\ YjO(w2n hp)live kinds/\(forall n,live n ->w2n YG+16<=w2n n) /\ holds(YQk h hp kinds live)(memory s) /\holds(YcGF h root sec)(memory s) /\YfX live root/\ Yxa s(w2n hp)live kinds/\Yx5 s(Yg2 out)live kinds.
Definition Ydif {F}(s:state 64 F)(h:word 64):=exists hp out root sec live kinds,YnN s h hp out root sec live kinds.
  End Qali.
Module Qalj.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qali Qalg QaQ Qwp Q84 Q61 QAr Qaa Qae.
Open Scope N_scope.
Definition Ydig {F}(s:state 64 F)live kinds:footprint:=fun a=>exists n key len,live n/\Yu4(kinds n) /\memory s(n+n2w 32)%w=panSem.Word key/\ memory s(n+n2w 40)%w=panSem.Word len/\YNd key(w2n len)a.
Theorem Ydih {F}(s t:state 64 F)h hp next out root sec live kinds p r writes:YnN s h hp out root sec live kinds ->Yn t next ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->evaluate(p,s)=(r,t) ->Ywz writes(memory s)(memory t) ->YiR(cells(YQk h hp kinds live))writes ->YiR(cells(YcGF h root sec))writes ->YiR(Ydig s live kinds)writes ->YnN t h next out root sec live kinds.
Proof.
intros(Hp&Hash&Size&Low&Above&Apart&Blocks&Floor&Mem&Handle&Child&Paths&Keys)Next Growth HashSlot Run Changed Nodes Header Slices.
assert(Field:forall n,live n ->Yu4(kinds n) ->forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off Off;apply Changed;intro Hit;refine(Nodes(n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit.
destruct Kind as[K|K];rewrite K in Fit|-*;cbn[Yc6]in Fit|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Next|split;[now rewrite HashSlot|split;[lia|split;[exact Low|split;[exact Above|split;[exact Apart|]]]]]].
split;[destruct Blocks as(Fit&Distinct);split;[intros n In;specialize(Fit n In);lia|exact Distinct]|split;[exact Floor|]].
split;[apply(Ydic h hp next _ _ _ Growth);exact(Y7K _ _ _ _ Changed Nodes Mem)|].
split;[exact(Y7K _ _ _ _ Changed Header Handle)|split;[exact Child|]].
split.
- intros n In Kind;destruct(Paths n In Kind)as(key&len&P&L&Slice&Sep).
exists key,len;rewrite(Field n In Kind 32(or_introl eq_refl)),(Field n In Kind 40(or_intror eq_refl)).
split;[exact P|split;[exact L|split;[|exact Sep]]].
destruct Slice as[Zero|Bytes];[now left|right].
assert(Protected:YiR(YNd key(w2n len))writes).
{ intros a A Hit;refine(Slices a _ Hit);exists n,key,len;auto. }
destruct(YcFv s t p r key len _ writes Run Bytes Changed Protected)as(Fit&Nibs);split;[lia|exact Nibs].
- intros n In Kind key len P L;rewrite(Field n In Kind 32(or_introl eq_refl))in P;rewrite(Field n In Kind 40(or_intror eq_refl))in L;exact(Keys n In Kind key len P L).
Qed.
End Qalj.
Module Qalk.
Import Base.
Import words.
Import panSem.
Import Qalj Qali Qalg QaQ Qwp Q84 QAr Qae QGF.
Open Scope N_scope.
Definition Y4b {F}(s:state 64 F)h hp root sec live kinds(writes:footprint):=YiR(cells(YQk h hp kinds live))writes/\ YiR(cells(YcGF h root sec))writes/\YiR(Ydig s live kinds)writes.
Lemma Ydii {F}(s:state 64 F)h hp out root sec live kinds writes:YnN s h hp out root sec live kinds -> (forall a,writes a ->w2n hp<=w2n a) ->Y4b s h hp root sec live kinds writes.
Proof.
intros(_&_&Room&Low&Above&_&Blocks&_&_&_&_&Paths&_)Fresh.
destruct(Ydia hp kinds live out Blocks Above)as(Nodes&_).
destruct(YcGO h root sec hp out Room Low)as(Handle&_).
split;[intros a Cell Write;specialize(Nodes a Cell);specialize(Fresh a Write);lia|split].
- intros a Cell Write;specialize(Handle a Cell);specialize(Fresh a Write);lia.
- intros a(n&k&l&In&Pb&K&L&Cell)Write.
destruct(Paths n In Pb)as(key&len&P&Size&Slice&_).
rewrite K in P;injection P as<-;rewrite L in Size;injection Size as<-.
destruct Slice as[->|(Fit&_)].
+destruct Cell as(i&Bound&_);change(i<0)in Bound;lia.
+pose proof(YcFw k l(w2n hp)a Fit(w2n_lt hp)Cell);specialize(Fresh a Write);lia.
Qed.
Import finite_map.
Import string.
Import mlstring.
Import Ast.
Import Qad QN QT QU.
Theorem Ydij {F}(s t:state 64 F)h hp out root sec live kinds bytes ret:code s=Yi ->w2n hp<=w2n Yy ->Ya s(strlit "n")bytes ->YnN s h hp out root sec live kinds ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return ret),t) ->let next:=Yac hp bytes in ret=ValWord hp/\w2n hp+w2n bytes<=w2n next/\ YnN t h next out root sec live kinds/\ Y4b t h next root sec live kinds(fun a=>w2n hp<=w2n a).
Proof.
intros C Lim Narg Graph Run next.
destruct(Yd8 s t bytes ret C Narg Run)as(base&P&Grow&Max&Return&Mem&G).
pose proof(proj1 Graph)as Hp;unfold Yn in Hp;rewrite Hp in P;injection P as<-.
specialize(Grow Lim);fold next in Grow,G.
split;[exact Return|split;[exact Grow|split]].
- refine(Ydih s t h hp next out root sec live kinds _ _(fun _=>False)Graph _ ltac:(lia)_ Run _ _ _ _).
+unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
+rewrite G,FLOOKUP_UPDATE;reflexivity.
+intros a _;now rewrite Mem.
+intros a _ Void;exact Void.
+intros a _ Void;exact Void.
+intros a _ Void;exact Void.
- destruct(Ydii s h hp out root sec live kinds _ Graph(fun a H=>H))as(Nodes&Handle&Slices).
split;[exact Nodes|split;[exact Handle|]].
unfold Ydig in*;now rewrite Mem.
Qed.
End Qalk.
Module Qall.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qali Qalg QaQ QAr QGF.
Open Scope N_scope.
Import Ast.
Import QN QT QU.
Import words alignment.
Import QaLz Qalk Qad.
Lemma Ydik {F}(s t:state 64 F)h hp out root sec live kinds bytes ret:code s=Yi ->w2n hp<=w2n Yy ->aligned 3 hp ->Ya s(strlit "n")bytes ->YnN s h hp out root sec live kinds ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return ret),t) ->Y4b t h(Yac hp bytes)root sec live kinds(fun a=>w2n hp<w2n a+8).
Proof.
intros C Lim Al Narg Graph Run.
destruct(Yd8 s t bytes ret C Narg Run)as(base&P&Grow&Max&Return&Mem&G).
pose proof Graph as(_&_&Room&Low&Above&_&Blocks&_&_&_&_&Paths&_).
destruct(Ydia hp kinds live out Blocks Above)as(Nodes&_).
destruct(YcGO h root sec hp out Room Low)as(Handle&_).
split;[intros a A Bad;specialize(Nodes a A);lia|split].
- intros a A Bad;specialize(Handle a A);lia.
- intros a(n&key&len&In&Kind&K&L&Cell)Bad;rewrite Mem in K,L.
destruct(Paths n In Kind)as(k&l&Pk&Pl&V&_).
rewrite K in Pk;injection Pk as<-;rewrite L in Pl;injection Pl as<-.
destruct V as[->|Slice].
+destruct Cell as(i&Bound&_);change(i<0)in Bound;lia.
+pose proof(YcKf key len hp a Al(proj1 Slice)Cell);lia.
Qed.
End Qall.
Module QBx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Definition g1W:=map strlit["divmnu";"memzero";"memcpy";"st_be64";"st_be32";"u256_to_be32";"buffer_read";"keccak256";"alloc";"heap_mark";"heap_release";"charge_gas"].
Definition isW1 f:=memb f g1W.
Definition cn(e:exp 64):option N:=option_map(fun w=>w2n w)(cval e).
Definition wreq1(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=if bool_decide(f=strlit "memzero")then match args with[d;n]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end else if bool_decide(f=strlit "memcpy")then match args with[d;_;n]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end else if bool_decide(f=strlit "st_be64")then match args with[d;_]=>Some[(d,8)] |_=>None end else if bool_decide(f=strlit "st_be32")then match args with[d;_]=>Some[(d,4)] |_=>None end else if bool_decide(f=strlit "u256_to_be32")then match args with[_;d]=>Some[(d,32)] |_=>None end else if bool_decide(f=strlit "buffer_read")then match args with[_;_;_;n;d]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end else if bool_decide(f=strlit "keccak256")then match args with[_;_;d]=>Some[(d,32)] |_=>None end else if bool_decide(f=strlit "divmnu")then match args with[q;r;_;_;_;_]=>Some[(q,128);(r,64)] |_=>None end else if memb f(map strlit["alloc";"heap_mark";"heap_release";"charge_gas"])then Some[]else None.
  Definition Ydil:=Yh guestFn_pre_bls_g1_add.
Section G1.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached Ydil start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
      End G1.
End QBx.
Module Qr8.
Import Base Classical.
Import words.
Import finite_map alist.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QBx Qk2 QJ QN QT QeS QU QbX QcI QEr QAe QvF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YdG {F}(s:state 64 F)f args body ls rt parameters expected expected_rt i key expr:code s=Yi ->entry_call s f args body ls rt ->FLOOKUP Yi f=Some(parameters,(expected,expected_rt)) ->nth_error parameters i=Some(key,One) ->nth_error args i=Some expr ->exists w,body=expected/\eval s expr=Some(ValWord w) /\ Ya(set_locals ls(dec_clock s))key w.
Proof.
intros Code(vs&Values&Lookup&_)Declaration Param Operand.
unfold lookup_code in Lookup;rewrite Code,Declaration in Lookup.
lazymatch type of Lookup with(if ?check then _ else _)=_=>destruct check eqn:Shape in Lookup end;[injection Lookup as<- <- _|discriminate Lookup].
apply andb_true_iff in Shape as(Distinct&Types).
apply ALL_DISTINCT_NoDup_list in Distinct;apply bool_decide_spec in Types.
destruct(mmap_nth(eval s)args vs i expr Values Operand)as(value&At&Read).
pose proof(Ydhx _ _ _ _ _ Types Param At)as Kind.
destruct(YfI value(eq_sym Kind))as(w& ->).
exists w;split;[reflexivity|split;[exact Read|]].
unfold Ya;cbn[set_locals locals].
assert(Width:length(List.map fst parameters)=length vs)by(rewrite length_map;exact(YSd _ _ Types)).
assert(Name:nth_error(List.map fst parameters)i=Some key)by(rewrite nth_error_map,Param;reflexivity).
rewrite(Ydhv _ _ _ _ _ Distinct Width Name);exact At.
Qed.
Local Lemma Ydim {F}(s:state 64 F)e k:cn e=Some k ->eval s e=Some(ValWord(n2w k)).
Proof.
unfold cn;destruct(cval e)as[value|]eqn:Compute;cbn[option_map];[|discriminate].
intro Eq;injection Eq as<-.
rewrite n2w_w2n;exact(YdhW s e value Compute).
Qed.
Local Definition Ydin:=[(strlit "dst",One);(strlit "n",One)].
Local Definition Ydio:=[(strlit "dst",One);(strlit "src",One);(strlit "n",One)].
Local Example checked_clear_decl:FLOOKUP Yi(strlit "memzero")=Some(Ydin,(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example checked_copy_decl:FLOOKUP Yi(strlit "memcpy")=Some(Ydio,(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ydip {F}(s:state 64 F)args body ls rt H rs:code s=Yi ->entry_call s(strlit "memzero")args body ls rt ->wreq1(strlit "memzero")args=Some rs -> (forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->H+32<dimword 64 ->forall a,H<=w2n a ->YfJ body(set_locals ls(dec_clock s))a.
Proof.
intros Code Enter Dst Fits Narrow a Beyond.
destruct args as[|dst[|size[|unused more]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as<-|discriminate].
destruct(YdG s(strlit "memzero")[dst;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter checked_clear_decl eq_refl eq_refl)as(base& -> &Addr&Base).
destruct(YdG s(strlit "memzero")[dst;size]_ ls rt _ _ _ 1%nat(strlit "n")size Code Enter checked_clear_decl eq_refl eq_refl)as(count&_&Actual&Count).
pose proof(Ydim s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as<-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
exact(YcOs _ base n a Base Count ltac:(lia)ltac:(lia)).
Qed.
Theorem Ydiq {F}(s:state 64 F)args body ls rt H rs:code s=Yi ->entry_call s(strlit "memcpy")args body ls rt ->wreq1(strlit "memcpy")args=Some rs -> (forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->H+32<dimword 64 ->forall a,H<=w2n a ->YfJ body(set_locals ls(dec_clock s))a.
Proof.
intros Code Enter Dst Fits Narrow a Beyond.
destruct args as[|dst[|src[|size[|unused more]]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as<-|discriminate].
destruct(YdG s(strlit "memcpy")[dst;src;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter checked_copy_decl eq_refl eq_refl)as(base& -> &Addr&Base).
destruct(YdG s(strlit "memcpy")[dst;src;size]_ ls rt _ _ _ 2%nat(strlit "n")size Code Enter checked_copy_decl eq_refl eq_refl)as(count&_&Actual&Count).
pose proof(Ydim s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as<-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
exact(YbfE _ base n a Base Count ltac:(lia)ltac:(lia)).
Qed.
Local Definition Ydir:= [(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One); (strlit "size",One);(strlit "out",One)].
Local Example checked_buffer_read_decl:FLOOKUP Yi(strlit "buffer_read")=Some(Ydir,(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ydis {F}(s t:state 64 F)args body ls rt ret H rs:code s=Yi ->entry_call s(strlit "buffer_read")args body ls rt ->wreq1(strlit "buffer_read")args=Some rs -> (forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->H+32<dimword 64 ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,H<=w2n a ->memory t a=memory s a.
Proof.
intros Code Enter Dst Fits Narrow Run.
destruct args as[|buf[|len[|start[|size[|dst[|extra more]]]]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as<-|discriminate].
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;dst]body ls rt _ _ _ 4%nat(strlit "out")dst Code Enter checked_buffer_read_decl eq_refl eq_refl)as(base& -> &Addr&Base).
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;dst]_ ls rt _ _ _ 3%nat(strlit "size")size Code Enter checked_buffer_read_decl eq_refl eq_refl)as(count&_&Actual&Count).
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;dst]_ ls rt _ _ _ 1%nat(strlit "buf_len")len Code Enter checked_buffer_read_decl eq_refl eq_refl)as(length&_&_&Length).
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;dst]_ ls rt _ _ _ 2%nat(strlit "start")start Code Enter checked_buffer_read_decl eq_refl eq_refl)as(offset&_&_&Offset).
pose proof(Ydim s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as<-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
assert(Width:w2n(n2w n:word 64)=n).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|lia]. }
destruct(YbVt(set_locals ls(dec_clock s))t base(n2w n)length offset ret Code Base Count Length Offset ltac:(rewrite Width;lia)ltac:(rewrite Width;lia)Run)as(Globals&Outside).
split;[exact Globals|].
intros a Above;change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;rewrite Width;lia.
Qed.
End Qr8.
Module Qalm.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qali QaQ Q61 QAr Qaa Qae.
Open Scope N_scope.
Import Ast.
Import QT.
Import words.
Import Qalk Qalj Qali Qbe Q61.
Definition Y6q base size:footprint:=fun a=>base<w2n a+8/\w2n a<base+size.
Theorem Ydit {F}(s t:state 64 F)h hp out root sec live kinds base size dst len p r:YnN s h hp out root sec live kinds ->Y4b s h hp root sec live kinds(Y6q base size) ->base<=dst ->dst+len<=base+size ->globals t=globals s ->Yeh s t dst len ->evaluate(p,s)=(r,t) ->YnN t h hp out root sec live kinds/\ Y4b t h hp root sec live kinds(Y6q base size).
Proof.
intros Graph(Nodes&Handle&Slices)Lo Hi Gl Words Run.
assert(Write:Ywz(Y6q base size)(memory s)(memory t)).
{ intros a Safe;unfold Y6q in Safe;apply Words;lia. }
assert(Head:forall n,live n ->Yu4(kinds n) ->forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In K off O;apply Write;intro W;refine(Nodes _ _ W);exists n;split;[exact In|].
destruct Graph as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;cbn[Yc6]in Fit|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(Ydih s t h hp hp out root sec live kinds p r _ Graph _(N.le_refl _)_ Run Write Nodes Handle Slices).
+unfold Yn;rewrite Gl;exact(proj1 Graph).
+now rewrite Gl.
- split;[exact Nodes|split;[exact Handle|]].
intros a(n&key&l&In&K&P&L&A)W;refine(Slices a _ W).
rewrite(Head n In K 32(or_introl eq_refl))in P;rewrite(Head n In K 40(or_intror eq_refl))in L.
exists n,key,l;auto.
Qed.
End Qalm.
Module Qaln.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qali QaQ QAr Qae QFA QGF.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import Qalh QHE Qan Qr7 Qad QN QT QU.
Import Ast.
Lemma Ydiu {F}(s t:state 64 F)h hp out root sec live kinds bytes val len:code s=Yi ->w2n hp<=w2n Yy ->aligned 3 hp ->Ya s(strlit "n")bytes ->YnN s h hp out root sec live kinds ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return val),t) ->w2n len<=w2n bytes ->YB1(Yac hp bytes)h kinds live hp len.
Proof.
intros C Lim Al Narg Graph Run Size.
destruct(Yd8 s t bytes val C Narg Run)as(base&P&Grow&Max&R&Mem&G).
destruct Graph as(Hp&Hash&Room&Low&Above&_&Blocks&_).
unfold Yn in Hp;rewrite Hp in P;injection P as<-;specialize(Grow Lim).
pose proof(N.le_max_l(w2n YG)(w2n out+40))as Floor;fold(Yg2 out)in Floor.
assert(Ba:byte_align hp=hp)by(change(align 3 hp=hp);exact(proj1(bool_decide_spec _)Al)).
split.
- split;[assert(w2n Yy<=heapEnd)by(vm_compute;discriminate);lia|].
intros Pos;pose proof(YdPx _ Pos)as Nonempty;rewrite Ba;split.
+apply Y7L;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Floor;lia|change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia|exact Al].
+split;[lia|split].
*apply YdPz;[lia|]. assert(A:aligned 3(Yac hp bytes))by(apply aligned_align);apply aligned_w2n in A;exact A.
*intros n In;right;exact(proj1 Blocks n In).
- intros Pos;right;rewrite Ba;lia.
Qed.
End Qaln.
Module Qalo.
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
Import QU Qiv Qy9 QbC Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Definition Ydiv:exp 64:=Cmp Lower(Var Local(strlit "z"))(Const(n2w 32)).
Definition Ydiw:prog 64:=Seq(If(Cmp NotEqual(LoadByte(Op Add[Var Global(strlit "mpt_hash_scratch");Var Local(strlit "z")])) (Const(n2w 0)))panLang.Break Skip) (Assign Local(strlit "z")(Op Add[Var Local(strlit "z");Const(n2w 1)])).
Definition Ydix:=While Ydiv Ydiw.
Local Lemma Ydiy {F}(s t:state 64 F)r:evaluate(Ydiw,s)=(r,t) -> (r=Some panSem.Break/\ t=s) \/evaluate(Assign Local(strlit "z")(Op Add[Var Local(strlit "z");Const(n2w 1)]),s)=(r,t) \/ (r=Some Error/\ t=s).
Proof.
unfold Ydiw;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body].
lazymatch goal with|-context[eval s ?e]=>destruct(eval s e)as[[[w]| |]|]end;try solve[intros[= <- <-];right;right;split;reflexivity].
destruct(negb _).
- rewrite(evaluate_eqn panLang.Break);cbn[evaluate_body];intros[= <- <-];left;split;reflexivity.
- rewrite(evaluate_eqn Skip);cbn[evaluate_body];intro Run;right;left;exact Run.
Qed.
Theorem Ydiz {F}(s t:state 64 F)z:z<=32 ->Ya s(strlit "z")(n2w z) ->evaluate(Ydix,s)=(None,t) ->exists last,last<=32/\Ya t(strlit "z")(n2w last) /\Yx t=Yx s.
Proof.
remember(clock s)as fuel;revert s Heqfuel z.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->z Limit Z Run.
unfold Ydix at 1 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s Ydiv)as[[[w]| |]|]eqn:Guard;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;exists z;auto].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(lower_true s _ _ w Guard Nz)as(left&right&X&Y&Less).
change(eval s(Var Local(strlit "z"))=Some(ValWord(n2w z)))in Z.
rewrite Z in X;injection X as<-.
change(Some(ValWord(n2w 32))=Some(ValWord right))in Y;injection Y as<-.
rewrite !w2n_n2w,!N.mod_small in Less by(change(dimword 64)with 18446744073709551616;lia).
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
destruct(evaluate(Ydiw,dec_clock s))as[r u]eqn:Step in Run.
destruct(Ydiy _ _ _ Step)as[(-> & ->)|[Assign|(-> & ->)]].
- injection Run as<-;exists z;split;[exact Limit|exact(conj Z eq_refl)].
- destruct r as[res|];[destruct res;try discriminate Run|].
all:try solve[rewrite evaluate_eqn in Assign;cbn[evaluate_body]in Assign;destruct(eval _ _)in Assign;try discriminate Assign;destruct(is_valid_value _ _ _ _)in Assign;discriminate Assign].
destruct(Yc5 _ _ _ _ Assign)as(value&Value& ->).
change(Ya(dec_clock s)(strlit "z")(n2w z))in Z.
cbn[eval OPT_MMAP]in Value;rewrite Z in Value.
change(Some(ValWord((n2w z+(n2w 1+n2w 0))%w))=Some value)in Value.
rewrite(proj1 WORD_ADD_0),word_add_n2w in Value;injection Value as<-.
lazymatch type of Run with evaluate(_,?next)=_=>set(u:=next)in*end.
assert(Hnext:Ya u(strlit "z")(n2w(z+1))).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Time:clock u<clock s)by(unfold u;cbn[set_var set_locals dec_clock set_clock clock];lia).
exact(IH(clock u)Time u eq_refl(z+1)ltac:(lia)Hnext Run).
- discriminate Run.
Qed.
Lemma Ydj0 {F}(s t:state 64 F)ret:evaluate(Ydix,s)<>(Some(panSem.Return ret),t).
Proof.
unfold Ydix.
refine((@YaMb F(fun _=>False)Ydiv Ydiw _)s t ret).
intros src dst value Run.
destruct(Ydiy _ _ _ Run)as[(Impossible&_)|[Assign|(Impossible&_)]];try discriminate Impossible.
rewrite evaluate_eqn in Assign;cbn[evaluate_body]in Assign.
destruct(eval _ _)in Assign;try discriminate Assign.
destruct(is_valid_value _ _ _ _)in Assign;discriminate Assign.
Qed.
End Qalo.
Module Qalp.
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
Import Qhm QaB Qr8 QT QU Qbe QaC QbC QJ Qgh QN QRl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition Ydj1:=Op Add[loc "out";loc "off"].
Definition Ydj2 key:=Assign Local(strlit "off")(Op Add[loc "off";Var Local key]).
Lemma Ydj3 {F}(s:state 64 F)x y(a b:word 64):Ya s x a ->Ya s y b ->eval s(Op Add[Var Local x;Var Local y])=Some(ValWord(a+b)%w).
Proof.
intros X Y;cbn[eval OPT_MMAP];rewrite X,Y.
change(Some(ValWord(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma Ydj4 {F} key f args tail(s t:state 64 F)ret:evaluate(DecCall key One f args tail,s)=(Some(panSem.Return ret),t) ->exists body ls rt value mid last,entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) /\ evaluate(tail,set_var key value(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\ t=YcX s last key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate].
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
exists b,ls,rt,v,z,last;split;[exists vs;auto|auto].
Qed.
Local Definition Ydj5:=[(strlit "dst",One);(strlit "w",One)].
Local Definition Ydj6:=[(strlit "dst",One);(strlit "src",One);(strlit "n",One)].
Local Example account_field_code:FLOOKUP Yi(strlit "rlp_encode_word")=Some(Ydj5,(Yh guestFn_rlp_encode_word,One)) /\ FLOOKUP Yi(strlit "rlp_encode_bytes")=Some(Ydj6,(Yh guestFn_rlp_encode_bytes,One)).
Proof. vm_compute;split;reflexivity. Qed.
Definition Ydj7 {F}(s:state 64 F)f args(dst:word 64) (width:N):Prop:=forall body ls rt ret t,entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->exists n,1<=n<=width/\ret=ValWord(n2w n) /\YRd s t(w2n dst)n.
Lemma Ydj8 {F}(s:state 64 F)dst src:code s=Yi ->eval s Ydj1=Some(ValWord dst) ->w2n dst+9<=dimword 64 ->Ydj7 s(strlit "rlp_encode_word")[Ydj1;src]dst 9.
Proof.
intros Code Destination Fit body ls rt ret t Enter Run.
destruct(YdG s(strlit "rlp_encode_word")[Ydj1;src]body ls rt _ _ _ 0%nat(strlit "dst")Ydj1 Code Enter(proj1 account_field_code)eq_refl eq_refl)as(out& -> &Eval&Out).
rewrite Destination in Eval;injection Eval as<-.
destruct(YdG s(strlit "rlp_encode_word")[Ydj1;src]_ ls rt _ _ _ 1%nat(strlit "w")src Code Enter(proj1 account_field_code)eq_refl eq_refl)as(nonce&_&_&Nonce).
exact(YbEM(set_locals ls(dec_clock s))t dst nonce ret Code Out Nonce Fit Run).
Qed.
Lemma Ydj9 {F}(s:state 64 F)dst src len maxlen:code s=Yi ->eval s Ydj1=Some(ValWord dst) -> (forall n,eval s len=Some(ValWord n) ->w2n n<=maxlen) ->maxlen<=55 ->w2n dst+56<=dimword 64 ->Ydj7 s(strlit "rlp_encode_bytes")[Ydj1;src;len]dst(1+maxlen).
Proof.
intros Code Destination Length Max Fit body ls rt ret t Enter Run.
destruct(YdG s(strlit "rlp_encode_bytes")[Ydj1;src;len]body ls rt _ _ _ 0%nat(strlit "dst")Ydj1 Code Enter(proj2 account_field_code)eq_refl eq_refl)as(out& -> &Eval&Out).
rewrite Destination in Eval;injection Eval as<-.
destruct(YdG s(strlit "rlp_encode_bytes")[Ydj1;src;len]_ ls rt _ _ _ 2%nat(strlit "n")len Code Enter(proj2 account_field_code)eq_refl eq_refl)as(count&_&Count&Size).
pose proof(Length count Count)as Small.
destruct(YbEs(set_locals ls(dec_clock s))t dst count ret Code Out Size ltac:(lia)Fit Run)as(n&Width&Value&Globals&Writes).
exists n;split;[lia|exact(conj Value(conj Globals Writes))].
Qed.
Lemma YdjA {F}(s t:state 64 F)f args dst out off width key tail ret:code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "off")(n2w off) ->key<>strlit "out" ->key<>strlit "off" ->w2n dst=w2n out+off ->Ydj7 s f args dst width ->evaluate(DecCall key One f args(Seq(Ydj2 key)tail),s)=(Some(panSem.Return ret),t) ->exists u last n,1<=n<=width/\code u=Yi/\ Ya u(strlit "out")out/\Ya u(strlit "off")(n2w(off+n)) /\ (forall x,x<>strlit "off" ->x<>key ->FLOOKUP(locals u)x=FLOOKUP(locals s)x) /\ YRd s u(w2n out) (off+n) /\ evaluate(tail,u)=(Some(panSem.Return ret),last) /\ globals t=globals last/\memory t=memory last.
Proof.
intros Code Out Off KeyOut KeyOff Destination Effect Run.
destruct(Ydj4 _ _ _ _ _ _ _ Run)as(body&ls&rt&value&mid&last&Enter&Body&Rest& ->).
destruct(Effect body ls rt value mid Enter Body)as(n&Size& -> &Globals&Writes).
lazymatch type of Rest with evaluate(_,?ready)=_=>set(z:=ready)in*end.
destruct(YaG(Ydj2 key)tail z last ret eq_refl Rest)as(u&Advance&Tail).
destruct(Yc5 _ _ _ _ Advance)as(new&Value& ->).
assert(Old:Ya z(strlit "off")(n2w off)).
{ unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Width:Ya z key(n2w n)).
{ unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
change(eval z(Op Add[Var Local(strlit "off");Var Local key])=Some new)in Value.
rewrite(Ydj3 z _ _ _ _ Old Width),word_add_n2w in Value;injection Value as<-.
set(u:=set_var(strlit "off")(ValWord(n2w(off+n)))z)in*.
assert(Keep:forall x,x<>strlit "off" ->x<>key ->FLOOKUP(locals u)x=FLOOKUP(locals s)x).
{ intros x A B;unfold u,z;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
exists u,last,n;split;[exact Size|].
split;[unfold u,z;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Body);exact Code|].
split;[unfold Ya;rewrite Keep;[exact Out|discriminate|congruence]|].
split;[unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Keep|split;[|exact(conj Tail(conj eq_refl eq_refl))]].
split;[exact Globals|].
intros a Around;change(memory mid a=memory s a);apply Writes;rewrite Destination;lia.
Qed.
End Qalp.
Module Qalq.
Import Base Classical.
Import words.
Import lemmas.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qalp Qhm QU Qaa Qbe QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition YdjB:prog 64:=Seq(StoreByte(loc "out")(Const(n2w 248))) (Seq(StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)])) (panLang.Return(loc "off"))).
Definition account_bytes key src len tail:prog 64:=DecCall(strlit key)One(strlit "rlp_encode_bytes")[Ydj1;src;len] (Seq(Ydj2(strlit key))tail).
Definition YdjC:=account_bytes "wc" (loc "code_hash")(Const(n2w 32))YdjB.
Definition YdjD:=account_bytes "wsl" (loc "storage_root")(Const(n2w 32))YdjC.
Definition YdjE:=Op Sub[Const(n2w 32);loc "z"].
Definition YdjF:=account_bytes "wb" (Op Add[Var Global(strlit "mpt_hash_scratch");loc "z"])YdjE YdjD.
Local Lemma YdjG {F}(s t:state 64 F)out n m:n<=m ->YRd s t out n ->YRd s t out m.
Proof. intros Fits(G&W);split;[exact G|intros a Around;apply W;lia]. Qed.
Local Lemma YdjH {F}(s u last t:state 64 F)out used:used<=110 ->YRd s u out used ->YRd u last out 110 ->globals t=globals last ->memory t=memory last ->YRd s t out 110.
Proof.
intros Fits W Tail Globals Memory.
destruct(Yaf3 _ _ _ _ _(YdjG s u _ _ _ Fits W)Tail)as(G&M).
split;[congruence|intros a Around;rewrite Memory;exact(M a Around)].
Qed.
Local Lemma YdjI {F}(s t:state 64 F)out ret:Ya s(strlit "out")out ->w2n out+110<=dimword 64 ->evaluate(YdjB,s)=(Some(panSem.Return ret),t) ->YRd s t(w2n out)110.
Proof.
unfold YdjB;intros Out Fit Run.
refine(Yaey s t(strlit "out")0 out _ _ _ ret(w2n out)110 eq_refl Out ltac:(lia)ltac:(lia)_ Run).
intros u U Tail.
refine(Yaey u t(strlit "out")1 out _ _ _ ret(w2n out)110 eq_refl U ltac:(lia)ltac:(lia)_ Tail).
intros z _ End;exact(Yaez z t _ ret _ _ End).
Qed.
Local Lemma YdjJ {F}(s t:state 64 F)out off key src len tail ret:code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "off")(n2w off) ->strlit key<>strlit "out" ->strlit key<>strlit "off" ->w2n out+off+56<=dimword 64 -> (forall n,eval s len=Some(ValWord n) ->w2n n<=32) ->evaluate(account_bytes key src len tail,s)=(Some(panSem.Return ret),t) ->exists u last n,1<=n<=33/\code u=Yi/\ Ya u(strlit "out")out/\Ya u(strlit "off")(n2w(off+n)) /\ YRd s u(w2n out)(off+n) /\ evaluate(tail,u)=(Some(panSem.Return ret),last) /\ globals t=globals last/\memory t=memory last.
Proof.
intros Code Out Off KeyOut KeyOff Room Length Run.
set(dst:=(out+n2w off)%w).
assert(Place:w2n dst=w2n out+off)by(unfold dst;apply Yq;lia).
pose proof(Ydj3 s _ _ _ _ Out Off)as Dst.
change(eval s Ydj1=Some(ValWord dst))in Dst.
pose proof(Ydj9 s dst src len 32 Code Dst Length ltac:(lia)ltac:(lia))as Effect.
destruct(YdjA s t _ _ dst out off 33 _ tail ret Code Out Off KeyOut KeyOff Place Effect Run)as(u&last&n&Bound&Cu&Ou&Fu&_&Writes&Tail&G&M).
exists u,last,n;auto 10.
Qed.
Local Lemma YdjK {F}(s:state 64 F)n:eval s(Const(n2w 32))=Some(ValWord n) ->w2n n<=32.
Proof. intros[= <-];change(32<=32);lia. Qed.
Local Lemma YdjL {F}(s:state 64 F)z n:z<=32 ->Ya s(strlit "z")(n2w z) ->eval s YdjE=Some(ValWord n) ->w2n n<=32.
Proof.
intros Small Z Run;cbn[YdjE loc eval OPT_MMAP]in Run;rewrite Z in Run.
change(Some(ValWord((n2w 32-n2w z)%w))=Some(ValWord n))in Run.
pose proof(f_equal(fun v=>match v with Some(Val(Word p))=>p|_=>n2w 0 end)Run)as Equal.
change((n2w 32-n2w z)%w=n)in Equal.
rewrite<-(@n2w_sub 64 32 z Small)in Equal.
rewrite<-Equal.
assert(Fit:32-z<dimword 64)by(change(32-z<18446744073709551616);lia).
assert(Value:w2n(n2w(32-z):word 64)=32-z)by(rewrite w2n_n2w;apply N.mod_small;exact Fit).
rewrite Value;lia.
Qed.
Import QaA QvV Qc0 Qgh.
Local Lemma YdjM {F}(s t:state 64 F)off ret:Ya s(strlit "off")(n2w off) ->evaluate(YdjB,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w off).
Proof.
intros Off Run.
destruct(YdO(StoreByte(loc "out")(Const(n2w 248)))_ s t ret(fun a b v R=>Y40(StoreByte(loc "out")(Const(n2w 248)))eq_refl a b _ R)Run)as(u&First&Rest).
destruct(YdO(StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)]))_ u t ret(fun a b v R=>Y40(StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)]))eq_refl a b _ R)Rest)as(v&Second&End).
assert(V:eval v(loc "off")=Some(ValWord(n2w off))).
2:{ exact(proj1(YmR v t _(n2w off)ret V End)). }
change(Ya v(strlit "off")(n2w off));unfold Ya.
pose proof(YeO(strlit "off")((StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)])),u)eq_refl None v Second(or_introl eq_refl))as K2.
pose proof(YeO(strlit "off")((StoreByte(loc "out")(Const(n2w 248))),s)eq_refl None u First(or_introl eq_refl))as K1;exact(eq_trans K2(eq_trans K1 Off)).
Qed.
Theorem YdjN {F}(s t:state 64 F)out off z ret:code s=Yi ->w2n out+134<=dimword 64 ->off<=11 ->z<=32 ->Ya s(strlit "z")(n2w z) ->Ya s(strlit "out")out ->Ya s(strlit "off")(n2w off) ->evaluate(YdjF,s)=(Some(panSem.Return ret),t) ->YRd s t(w2n out)110/\exists n,1<=n<=110/\ret=ValWord(n2w n).
Proof.
intros Code Room Off Z Balance Out Cursor Run.
destruct(YdjJ s t out off "wb" _ _ YdjD ret Code Out Cursor ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun n=>YdjL s z n Z Balance)Run)as(b&tb&nb&NB&Cb&Ob&Fb&Wb&Rb&Gb&Mb).
destruct(YdjJ b tb out(off+nb) "wsl" _ _ YdjC ret Cb Ob Fb ltac:(discriminate)ltac:(discriminate)ltac:(lia)(YdjK b)Rb)as(r&tr&nr&NR&Cr&Or&Fr&Wr&Rr&Gr&Mr).
destruct(YdjJ r tr out(off+nb+nr) "wc" _ _ YdjB ret Cr Or Fr ltac:(discriminate)ltac:(discriminate)ltac:(lia)(YdjK r)Rr)as(c&tc&nc&NC&Cc&Oc&Fc&Wc&Rc&Gc&Mc).
split.
2:{ exists(off+nb+nr+nc);split;[lia|exact(YdjM c tc _ ret Fc Rc)]. }
refine(YdjH s b tb t(w2n out)(off+nb)ltac:(lia)Wb _ Gb Mb).
refine(YdjH b r tr tb(w2n out)(off+nb+nr)ltac:(lia)Wr _ Gr Mr).
refine(YdjH r c tc tr(w2n out)(off+nb+nr+nc)ltac:(lia)Wc _ Gc Mc).
exact(YdjI c tc out ret Oc ltac:(lia)Rc).
Qed.
End Qalq.
Module Qalr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qalo Qalp Qalq Qhm QaB Qr8 QT QU Qjy Qaa Qam Qc0 Qbe QJ QN Qa1 QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition YdjO:=strlit "mpt_hash_scratch".
Local Definition YdjP off:exp 64:=if off=?0 then Var Global YdjO else YfP YdjO off.
Local Definition YdjQ lane off:prog 64:=Call(Some(None,None))(strlit "st_be64")[YdjP off;RField lane(loc "balance")].
Local Definition YdjR:=[(3,0);(2,8);(1,16);(0,24)].
Local Definition YdjS fields tail:prog 64:=List.fold_right(fun '(lane,off)rest=>Seq(YdjQ lane off)rest)tail fields.
Local Definition YdjT:prog 64:=Dec(strlit "z")One(Const(n2w 0))(Seq Ydix YdjF).
Local Definition YdjU:prog 64:=Dec(strlit "off")One(Const(n2w 2)) (DecCall(strlit "w")One(strlit "rlp_encode_word")[Ydj1;loc "nonce"] (Seq(Ydj2(strlit "w"))(YdjS YdjR YdjT))).
Local Example account_encoder_checked:Yh guestFn_encode_account=YdjU.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YdjV {F}(s:state 64 F)hash off:FLOOKUP(globals s)YdjO=Some(ValWord hash) ->eval s(YdjP off)=Some(ValWord(hash+n2w off)%w).
Proof.
intro Hash;unfold YdjP;destruct(N.eqb_spec off 0)as[->|Nonzero].
- rewrite(proj1 WORD_ADD_0);exact Hash.
- exact(YdQ s YdjO hash off Hash).
Qed.
Local Example balance_st_be64_decl:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma YdjW {F}(s t:state 64 F)fields tail hash ret:Forall(fun field=>snd field+8<=32)fields ->code s=Yi ->FLOOKUP(globals s)YdjO=Some(ValWord hash) ->w2n hash+32<=dimword 64 ->evaluate(YdjS fields tail,s)=(Some(panSem.Return ret),t) ->exists u,code u=Yi/\locals u=locals s/\YRd s u(w2n hash)32/\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Layout;revert s;induction Layout as[|[lane off]fields Off Layout IH].
- intros s Code Hash Fit Run;exists s;repeat split;try assumption;intros;reflexivity.
- intros s Code Hash Fit Run;cbn[YdjS List.fold_right YdjQ]in Run;cbn[snd]in Off.
assert(Address:w2n(hash+n2w off)%w=w2n hash+off)by(apply Yq;lia).
destruct(Yaf2 _ _ s t _ _ _ ret(hash+n2w off)%w(w2n hash)32 balance_st_be64_decl Code(YdjV s hash off Hash) (fun a b value C H R=>st_be64_writes a b(hash+n2w off)%w value(w2n hash)32 C H ltac:(lia)ltac:(lia)ltac:(lia)R)Run)as(u&Local&CodeU&Prefix&Rest).
assert(HashU:FLOOKUP(globals u)YdjO=Some(ValWord hash))by(rewrite(proj1 Prefix);exact Hash).
destruct(IH u CodeU HashU Fit Rest)as(next&CodeN&LocalN&Suffix&End).
exists next;split;[exact CodeN|split;[congruence|split;[|exact End]]].
exact(Yaf3 _ _ _ _ _ Prefix Suffix).
Qed.
Local Lemma YdjX {F}(s t:state 64 F)out off ret:code s=Yi ->w2n out+134<=dimword 64 ->off<=11 ->Ya s(strlit "out")out ->Ya s(strlit "off")(n2w off) ->evaluate(YdjT,s)=(Some(panSem.Return ret),t) ->YRd s t(w2n out)110/\exists n,1<=n<=110/\ret=ValWord(n2w n).
Proof.
intros Code Room Off Out Cursor Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(value&last& [= <-] &Body& ->).
set(z:=set_var(strlit "z")(ValWord(n2w 0))s)in*.
destruct(YdO Ydix YdjF z last ret Ydj0 Body)as(u&Scan&Tail).
assert(Zero:Ya z(strlit "z")(n2w 0)).
{ unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Ydiz z u 0 ltac:(lia)Zero Scan)as(n&Small&Count&Data).
assert(OutU:Ya u(strlit "out")out).
{ unfold Ya;rewrite(YeO(strlit "out")(Ydix,z)eq_refl None u Scan(or_introl eq_refl)).
unfold z;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;exact Out. }
assert(OffU:Ya u(strlit "off")(n2w off)).
{ unfold Ya;rewrite(YeO(strlit "off")(Ydix,z)eq_refl None u Scan(or_introl eq_refl)).
unfold z;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;exact Cursor. }
assert(CodeU:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Scan);exact Code).
destruct(YdjN u last out off n ret CodeU Room Off Small Count OutU OffU Tail)as((G&W) &Width).
assert(Gu:globals u=globals s)by exact(f_equal snd Data).
split;[|exact Width].
split;[change(globals last=globals s);rewrite G,Gu;reflexivity|].
intros a Around;change(memory last a=memory s a);rewrite W by exact Around.
exact(f_equal(fun m=>m a)(f_equal fst Data)).
Qed.
Definition YdjY {F}(s t:state 64 F)(out scratch:word 64):=globals t=globals s/\ forall a, (w2n a+8<=w2n out \/w2n out+110<=w2n a) -> (w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory t a=memory s a.
Theorem YdjZ {F}(s t:state 64 F)out ret:code s=Yi ->Ya s(strlit "out")out ->w2n out+134<=dimword 64 -> (forall scratch,FLOOKUP(globals s)YdjO=Some(ValWord scratch) ->w2n scratch+32<=dimword 64) ->evaluate(Yh guestFn_encode_account,s)=(Some(panSem.Return ret),t) ->exists scratch,FLOOKUP(globals s)YdjO=Some(ValWord scratch) /\YdjY s t out scratch/\exists n,1<=n<=110/\ret=ValWord(n2w n).
Proof.
intros Code Out Room ScratchFits Run;rewrite account_encoder_checked in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(value&last& [= <-] &Body& ->).
set(z:=set_var(strlit "off")(ValWord(n2w 2))s)in*.
assert(Off:Ya z(strlit "off")(n2w 2)).
{ unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(OutZ:Ya z(strlit "out")out).
{ unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
set(dst:=(out+n2w 2)%w).
assert(Destination:w2n dst=w2n out+2)by(unfold dst;apply Yq;lia).
pose proof(Ydj3 z _ _ _ _ OutZ Off)as Address.
change(eval z Ydj1=Some(ValWord dst))in Address.
pose proof(Ydj8 z dst(loc "nonce")Code Address ltac:(lia))as Nonce.
destruct(YdjA z last _ _ dst out 2 9(strlit "w")_ ret Code OutZ Off ltac:(discriminate)ltac:(discriminate)Destination Nonce Body)as(a&fin&n&N&Ca&Oa&Fa&_& (Ga&Wa) &Words&Gl&Ml).
assert(First:evaluate(Seq(YdjQ 3 0)(YdjS(List.tl YdjR)YdjT),a)= (Some(panSem.Return ret),fin))by exact Words.
destruct(YaG(YdjQ 3 0)_ a fin ret eq_refl First)as(after&Call&_).
destruct(call_none _ _ _ _ Call)as(body&ls&rt&value&last_call&Enter&_&_).
destruct(YdG a(strlit "st_be64")_ body ls rt _ _ _ 0%nat(strlit "p")(Var Global YdjO)Ca Enter balance_st_be64_decl eq_refl eq_refl)as(scratch&_&Ha&_).
change(FLOOKUP(globals a)YdjO=Some(ValWord scratch))in Ha.
assert(Hash:FLOOKUP(globals s)YdjO=Some(ValWord scratch))by(rewrite Ga in Ha;exact Ha).
pose proof(ScratchFits scratch Hash)as Fit.
destruct(YdjW a fin YdjR YdjT scratch ret ltac:(repeat constructor;cbn;lia)Ca Ha Fit Words)as(b&Cb&Lb& (Gb&Wb) &Scan).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite Lb;exact Oa).
assert(Fb:Ya b(strlit "off")(n2w(2+n)))by(unfold Ya;rewrite Lb;exact Fa).
destruct(YdjX b fin out(2+n)ret Cb Room ltac:(lia)Ob Fb Scan)as((Gf&Wf) &Width).
exists scratch;split;[exact Hash|split;[|exact Width]].
split;[change(globals last=globals s);rewrite Gl,Gf,Gb,Ga;reflexivity|].
intros cell Output Scratch;change(memory last cell=memory s cell).
rewrite Ml,Wf by exact Output;rewrite Wb by exact Scratch;apply Wa;lia.
Qed.
Theorem Ydja {F}(s t:state 64 F)out ret:code s=Yi ->Ya s(strlit "out")out ->w2n out+134<=dimword 64 -> (forall scratch,FLOOKUP(globals s)YdjO=Some(ValWord scratch) ->w2n scratch+32<=dimword 64) ->evaluate(Yh guestFn_encode_account,s)=(Some(panSem.Return ret),t) ->exists scratch,FLOOKUP(globals s)YdjO=Some(ValWord scratch) /\YdjY s t out scratch.
Proof.
intros Code Out Room ScratchFits Run.
destruct(YdjZ s t out ret Code Out Room ScratchFits Run)as(scratch&H&Frame&_).
exists scratch;auto.
Qed.
End Qalr.
Module Qals.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QaWz QZH QaWw Qa0v QaWr QaWd Qaa QT Qa1D QU QaZ QgX Qar Qad QQ QyP QAr QaVZ QaQ.
Open Scope N_scope.
Local Opaque evaluate.
Import QgX QaWd Qaa QbC QAr QaVZ QaQ QU QaZ QaWr Qa0u Qa0G QaWw Qa0v QaX0.
Theorem Ydjb {F}(s t:state 64 F)key(node top:word 64):Ya s key node ->Ya s YbB top ->(top+n2w 56)%w<>(node+n2w 8)%w ->evaluate(YaFD key,s)=(None,t) ->memory t(node+n2w 16)%w=memory s(top+n2w 56)%w.
Proof.
intros Node Top Apart Run.
unfold YaFD in Run.
destruct(Ya5 _ _ _ _ Run)as(u&PutPtr&Rest).
destruct(Ya5 _ _ _ _ Rest)as(v&PutLen&Tail).
destruct(YaFE key 8 48 s u node top Node Top PutPtr)as(Lu&Gu&_&KeepU).
assert(Nu:Ya u key node)by(unfold Ya;rewrite Lu;exact Node).
assert(Tu:Ya u YbB top)by(unfold Ya;rewrite Lu;exact Top).
destruct(YaFE key 16 56 u v node top Nu Tu PutLen)as(_&Gv&Len&KeepV).
unfold YaFA,Ya74 in Tail.
destruct(Ya5 _ _ _ _ Tail)as(last&SetTop&SetResult).
destruct(Yc5 _ _ _ _ SetTop)as(next&_& ->).
destruct(Yc5 _ _ _ _ SetResult)as(result&_& ->).
change(memory v(node+n2w 16)%w=memory s(top+n2w 56)%w);rewrite Len,KeepU;[reflexivity|exact Apart].
Qed.
Local Lemma branch_fields_suffix:exists guard,Yco0=Seq(If guard(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w 9)])Skip) (YaFD Yzp).
Proof. eexists;reflexivity. Qed.
Theorem Ydjc {F}(s t:state 64 F)hp fp sp arr branch top lo hi kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "arr2")arr ->Yrp s arr 17 lo hi ->hi<dimword 64 ->Ya s Yzp branch ->Ya s YbB top ->live branch ->kinds branch=branch_block ->Ykp s hp lo hi kinds live ->evaluate(Ycnz,s)=(None,t) ->Ykp t hp lo hi kinds live/\ (forall prev,w2n sp<=w2n top ->memory s top=panSem.Word prev ->Ya t YbB prev) /\ (forall a,w2n a<w2n hp \/w2n sp<=w2n a ->a<>(branch+n2w 8)%w ->a<>(branch+n2w 16)%w ->a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->memory t a=memory s a) /\ (w2n sp<=w2n top ->w2n top+88<=dimword 64 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w).
Proof.
intros M Arena Order Arr Rows Hi Br Top Live Kind(Layout&Graph&Values)Run.
assert(Room:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Size;rewrite Kind in Size;exact Size. }
assert(Floor:w2n hp<=w2n fp).
{ destruct Order as(_&Low&High&_);change(w2n Yy)with scratchStart in Low;lia. }
assert(Span:YcjZ lo hi 160(theWord(memory s(branch+n2w 160)%w))(theWord(memory s(branch+n2w 168)%w))).
{ exact(Values branch 160 Live ltac:(rewrite Kind;reflexivity)). }
destruct(Yco1 s t hp fp sp arr branch lo hi M Arena Order Arr Rows Hi Br ltac:(lia)Span Run)as(written&last&Value&Node&Code&Finish&Mem&Leave&Locals&Keep).
assert(New:Ykp written hp lo hi kinds live).
{ split;[exact Layout|].
refine(Ycnc(memory s)(memory written)(w2n hp)kinds live branch lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live Kind Graph Values Value _).
intros a Fit P L;apply Keep;[left;lia|exact P|exact L]. }
destruct branch_fields_suffix as(guard&Suffix);rewrite Suffix in Finish.
destruct(Ya5 _ _ _ _ Finish)as(u&Valid&End).
pose proof(YIy _ _ written u Code Valid)as ->.
assert(T:Ya written YbB top)by exact(Locals YbB top ltac:(discriminate)ltac:(discriminate)Top).
destruct(Ycns written last Yzp hp branch top lo hi kinds live Node T Live New End)as(Forest&_&Fields).
split;[unfold Ykp;rewrite Mem;exact Forest|].
split;[|split].
- intros prev Low Link.
assert(Space:w2n branch+176<=w2n sp).
{ destruct Order as(_&Heap&Fp&Sp&_);lia. }
assert(LinkW:memory written top=panSem.Word prev).
{ rewrite Keep;[exact Link|now right| |].
all:intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt sp);lia);lia. }
apply Leave;[discriminate|discriminate|].
exact(proj1(YaHc Yzp written last top branch prev(w2n sp)Node T LinkW ltac:(lia)Low End)).
- intros a Position P L V N;rewrite Mem,Fields by assumption.
apply Keep;[destruct Position;[left;lia|now right]|exact V|exact N].
- intros Low High.
assert(Space:w2n branch+176<=w2n sp)by(destruct Order as(_&Heap&Fp&Sp&_);lia).
assert(A56:w2n(top+n2w 56)%w=w2n top+56)by(apply Yq;lia).
rewrite Mem,(Ydjb written last Yzp branch top Node T).
+rewrite Keep;[reflexivity|right;lia| |];intro E;apply(f_equal w2n)in E;rewrite A56,Yq in E by(pose proof(w2n_lt sp);lia);lia.
+intro E;apply(f_equal w2n)in E;rewrite A56,Yq in E by(pose proof(w2n_lt sp);lia);lia.
+exact End.
Qed.
End Qals.
Module Qalt.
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
Import QT QU Qbe Qaa QaZ QaIw QAr.
Import Parameters.
Import QAr QaM.
Import alignment.
Import Qlc.
Import ProtectedGlobal.
Import QaSw QAT QdH QaM Qsr QyY QaQ QAr.
Import finite_map alist.
Import QT QU QJ QaZ QaQ QyY Qaa QoR QgM QaX QAT QbX QaT.
Import SourceSemantics.
Import Qsr QaSw QAr QaQ.
Import panSem.
Import asm.
Import Qsr QaWd QAr QaQ QyY QT QiF Qa7 QU QaM QJ QaZ Qaa.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7 QyY Qg2 Qsr QaSw QAr QaQ.
Import Base.
Import QaSw QtU Qa7 Qab QaWy QaX3 Qa72 QdH QaZ Qg2 QaQ QT QU QAr.
Import Qaa QaWj QaX5 QaWd Qalf Q53 QaX2 QyY Qsr.
Open Scope N_scope.
Local Opaque evaluate.
  Fixpoint record_extras(m:YxU)(top:word64)(frames:list witness_frame)(hi:N):Prop:=match frames with[]=>True|_::rest=>(exists w,m(top+n2w 56)%w=panSem.Word w/\w2n w<=hi) /\ record_extras m(theWord(m top))rest hi end.
Fixpoint record_brs(m:YxU)(top:word64)(frames:list witness_frame):list word64:=match frames with[]=>[] |f::rest=>match f with ExtensionFrame=>[] |BranchFrame _=>[theWord(m(top+n2w 16)%w)]end++record_brs m(theWord(m top))rest end.
Fixpoint chain_cells_keep(m m':YxU)(top:word64)(frames:list witness_frame):Prop:=match frames with[]=>True|_::rest=>m' top=m top/\m'(top+n2w 16)%w=m(top+n2w 16)%w/\m'(top+n2w 56)%w=m(top+n2w 56)%w/\ chain_cells_keep m m'(theWord(m top))rest end.
Lemma chain_cells_records m m' top frames hi:chain_cells_keep m m' top frames ->record_extras m top frames hi ->record_extras m' top frames hi/\record_brs m' top frames=record_brs m top frames.
Proof.
revert top;induction frames as[|f rest IH];intros top K R;[split;[exact Logic.I|reflexivity]|].
destruct K as(K0&K16&K56&Kr);destruct R as(W&Rr).
destruct(IH _ Kr Rr)as(Rr' &Br).
split;[split;[rewrite K56;exact W|rewrite K0;exact Rr']|].
cbn[record_brs];rewrite K0,Br;destruct f;[reflexivity|rewrite K16;reflexivity].
Qed.
  Lemma chain_cells_from_frame m m' lo top frames:witness_chain m lo scratchEnd top frames -> (forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->m' a=m a) ->chain_cells_keep m m' top frames.
Proof.
destruct frames as[|f rest];intros Ch Keep;[exact Logic.I|].
destruct Ch as(_&Lo&Hi&_&prev&Link&Tail).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)by(intros o p O P D E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Ne0:forall p,0<p<88 ->top<>(top+n2w p)%w)by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
split;[apply Keep;[lia|apply Ne0;lia|apply Ne0;lia|apply Ne0;lia]|].
split;[apply Keep;[rewrite Off;lia|apply Ne;lia|apply Ne;lia|apply Ne;lia]|].
split;[apply Keep;[rewrite Off;lia|apply Ne;lia|apply Ne;lia|apply Ne;lia]|].
assert(Deep:forall a,w2n top+88<=w2n a ->m' a=m a).
{ intros a A;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia. }
rewrite Link;cbn[theWord].
clear Keep Link;revert prev Tail Deep;generalize(w2n top+88)as low;intros low prev Tail Deep;revert prev low Tail Deep;induction rest as[|g more IH];intros prev low Tail Deep;[exact Logic.I|].
destruct Tail as(_&Lo' &Hi' &_&prev' &Link' &Tail').
assert(Off':forall o,o<88 ->w2n(prev+n2w o)%w=w2n prev+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi';change(dimword 64)with 18446744073709551616;lia).
split;[apply Deep;lia|split;[apply Deep;rewrite Off';lia|split;[apply Deep;rewrite Off';lia|]]].
rewrite Link';cbn[theWord];apply(IH prev' (w2n prev+88)Tail');intros a A;apply Deep;lia.
Qed.
Definition asm_extras {F}(s:state 64 F)top frames mode live kinds hi:=decoded_extras s live kinds/\record_extras(memory s)top frames hi/\NoDup(record_brs(memory s)top frames) /\ (mode=0 ->forall r,Ya s(strlit "result")r ->r=n2w 0 \/~List.In r(record_brs(memory s)top frames)).
  Lemma block_words_differ(hp n b:word 64)live kinds o p:YjO(w2n hp)live kinds ->live n ->live b ->n<>b ->o+8<=Yc6(kinds n) ->p+8<=Yc6(kinds b) ->(n+n2w o)%w<>(b+n2w p)%w.
Proof.
intros(Fit&Apart)In Ib Ne O P E;pose proof(Fit n In);pose proof(Fit b Ib);pose proof(w2n_lt hp).
apply(f_equal w2n)in E;rewrite !Yq in E by lia.
destruct(Apart n b In Ib Ne);lia.
Qed.
  Theorem branch_step_extras {F}(s t:state 64 F)(hp sp top branch child saved:word 64)slot rest live kinds hi:YjO(w2n hp)live kinds ->(forall n,live n ->n<>n2w 0) ->live branch ->kinds branch=branch_block ->w2n hp<=w2n sp ->hi<=heapEnd ->slot<16 ->witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->memory s(top+n2w 16)%w=panSem.Word branch ->memory s top=panSem.Word saved ->asm_extras s top(BranchFrame slot::rest)0 live kinds hi ->Ya s(strlit "result")child -> (forall a,w2n a<w2n hp \/w2n sp<=w2n a -> (forall off,Yco7 off ->a<>(branch+n2w off)%w) ->a<>slot_address branch slot ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->memory t a=memory s a) ->memory t(slot_address branch slot)=panSem.Word child -> (slot=15 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w) -> (slot<15 ->memory t(branch+n2w 16)%w=memory s(branch+n2w 16)%w) ->decoded_extras t live kinds/\chain_cells_keep(memory s)(memory t)top(BranchFrame slot::rest) /\ theWord(memory t(top+n2w 16)%w)=branch/\memory t top=panSem.Word saved.
Proof.
intros Blocks NZ Live Kind HS HiE Index Chain Br Link((Cache&Edges) &Rec&Dup&Res)Child Keep SlotW L15 L14.
pose proof Chain as(_&Low&High&_).
pose proof(proj1 Blocks branch Live)as BFit;rewrite Kind in BFit;cbn[Yc6]in BFit.
pose proof(w2n_lt hp)as HpL.
assert(Bo:forall o,o<176 ->w2n(branch+n2w o)%w=w2n branch+o)by(intros o O;apply Yq;lia).
assert(Sl:forall j,j<16 ->w2n(slot_address branch j)=w2n branch+32+j*8)by(intros j J;unfold slot_address;rewrite Bo by lia;lia).
assert(To:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:forall a,w2n a<w2n hp ->a<>(top+n2w 32)%w/\a<>(top+n2w 40)%w)by(intros a A;split;intro E;apply(f_equal w2n)in E;rewrite To in E by lia;lia).
assert(Other:forall n o,live n ->n<>branch ->o+8<=Yc6(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Ne Fit;pose proof(proj1 Blocks n In)as NF.
assert(A:w2n(n+n2w o)%w=w2n n+o)by(apply Yq;lia).
destruct(Heap(n+n2w o)%w ltac:(lia))as(H32&H40).
apply Keep;[left;lia| |exact(block_words_differ hp n branch live kinds o(32+slot*8)Blocks In Live Ne Fit ltac:(rewrite Kind;cbn[Yc6];lia))|exact H32|exact H40].
intros off Off;apply(block_words_differ hp n branch live kinds o off Blocks In Live Ne Fit).
rewrite Kind;cbn[Yc6];destruct Off as[->|[->|[->| ->]]];lia. }
assert(SlotKeep:forall j,j<16 ->j<>slot ->memory t(slot_address branch j)=memory s(slot_address branch j)).
{ intros j J D;destruct(Heap(slot_address branch j)ltac:(rewrite Sl by lia;lia))as(H32&H40).
apply Keep;[left;rewrite Sl by lia;lia| |intro E;apply(f_equal w2n)in E;rewrite !Sl in E by lia;lia|exact H32|exact H40].
intros off Off E;apply(f_equal w2n)in E;unfold slot_address in E;rewrite !Bo in E by(destruct Off as[->|[->|[->| ->]]];lia).
destruct Off as[->|[->|[->| ->]]];lia. }
assert(Scr:forall a,w2n sp<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a).
{ intros a A N32 N40 _;apply Keep;[right;exact A| |intro E;subst a;rewrite Sl in A by lia;lia|exact N32|exact N40].
intros off Off E;subst a;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top(BranchFrame slot::rest)Chain Scr)as Cells.
split;[|split;[exact Cells|split;[destruct Cells as(_&K16&_);rewrite K16,Br;reflexivity|destruct Cells as(K0&_);rewrite K0;exact Link]]].
assert(BrIn:List.In branch(record_brs(memory s)top(BranchFrame slot::rest)))by(cbn[record_brs];rewrite Br;left;reflexivity).
assert(ChildNe:child<>branch).
{ destruct(Res eq_refl child Child)as[->|Out];[intro E;exact(NZ branch Live(eq_sym E))|intro E;subst;exact(Out BrIn)]. }
split.
- intros n In;destruct(Cache n In)as(Al&Dom&Len);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=branch))as[->|Ne].
+destruct(N.eq_dec slot 15)as[->|S15].
*rewrite(L15 eq_refl);destruct Rec as((w&W&Wb) &_);rewrite W;cbn[theWord];lia.
*rewrite(L14 ltac:(lia));exact Len.
+rewrite Other by(first[exact In|exact Ne|pose proof(YkQ(kinds n));lia]);exact Len.
- intros n In;pose proof(Edges n In)as E;destruct(decide(n=branch))as[->|Ne].
+rewrite Kind in E|-*;intros j J;destruct(N.eq_dec j slot)as[->|D].
*unfold Ylm;rewrite SlotW;cbn[theWord];exact ChildNe.
*unfold Ylm;rewrite SlotKeep by assumption;exact(E j J).
+destruct(kinds n)eqn:K;try exact E.
*rewrite Other by(first[exact In|exact Ne|rewrite K;cbn[Yc6];lia]);exact E.
*intros j J;unfold Ylm,slot_address;rewrite Other by(first[exact In|exact Ne|rewrite K;cbn[Yc6];lia]);exact(E j J).
Qed.
End Qalt.
Module Qalu.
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
Import QT QU QaC QN QdH QaP Qa1 Qab.
Import byte alignment.
Import QbC QvV QaEn Qbe Qep QaZ Qdo QaA QAT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ydjd {F} d off p:nibble_pairs d off p ->forall(s t:state 64 F)b k x,Ya s(strlit "out")(b+n2w k)%w ->Ya s(strlit "i")(n2w x) ->k+2*(x+d)<=dimword 64 ->YzC s b(k+2*x+off) ->evaluate(p,s)=(None,t) ->YzC t b(k+2*(x+d)).
Proof.
induction 1 as[|off key src p Dk Ik Limit Pair IH];intros s t b k x D X Room Prefix Run.
- destruct(Yc5 _ _ _ _ Run)as(w&_& ->);replace(k+2*(x+d))with(k+2*x+2*d)by lia;exact Prefix.
- destruct(Yd3 _ _ _ _ _ _ Run)as(v&z&Read&Steps& ->).
destruct(YbpC s src v Read)as(w& -> &Small).
set(entry:=set_var key(ValWord w)s)in Steps.
assert(Keys:Ya entry key w/\Ya entry(strlit "out")(b+n2w k)%w/\Ya entry(strlit "i")(n2w x)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K&O&I);destruct(Ya5 _ _ _ _ Steps)as(u&A&Tail).
destruct(Ya5 _ _ _ _ Tail)as(y&B&End).
destruct(YbpB entry key w true K Small)as(hi&Hi&HSmall).
assert(Ad1:eval entry(YaGE off)=Some(ValWord(b+n2w(k+2*x+off))%w))by(rewrite(YaGF entry(b+n2w k)%w x off O I),<-WORD_ADD_ASSOC,word_add_n2w;replace(k+(2*x+off))with(k+2*x+off)by lia;reflexivity).
pose proof(YbpD entry u b(k+2*x+off)_ _ hi Prefix ltac:(lia)Ad1 Hi HSmall A)as P1.
pose proof(Yb9Z _ _ _ _ A)as L1;pose proof(Yb9Z _ _ _ _ B)as L2.
assert(Keys:Ya u key w/\Ya u(strlit "out")(b+n2w k)%w/\Ya u(strlit "i")(n2w x))by(unfold Ya;rewrite L1;auto).
destruct Keys as(Ku&Ou&Iu);destruct(YbpB u key w false Ku Small)as(lo&Lo&LSmall).
replace(k+2*x+off+1)with(k+2*x+(off+1))in P1 by lia.
assert(Ad2:eval u(YaGE(off+1))=Some(ValWord(b+n2w(k+2*x+(off+1)))%w))by(rewrite(YaGF u(b+n2w k)%w x(off+1)Ou Iu),<-WORD_ADD_ASSOC,word_add_n2w;replace(k+(2*x+(off+1)))with(k+2*x+(off+1))by lia;reflexivity).
pose proof(YbpD u y b(k+2*x+(off+1))_ _ lo P1 ltac:(lia)Ad2 Lo LSmall B)as P2.
replace(k+2*x+(off+1)+1)with(k+2*x+(off+2))in P2 by lia.
apply(IH y z b k x);[unfold Ya;rewrite L2;exact Ou|unfold Ya;rewrite L2;exact Iu|exact Room|exact P2|exact End].
Qed.
Lemma Ydje {F} full d p size b k:nibble_pairs d 0 p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->k+2*size<=dimword 64 ->forall x(s t:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size ->Ya s(strlit "out")(b+n2w k)%w ->YzC s b(k+2*x) ->evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->exists y,y<=size<y+d/\cursor t(strlit "i")(strlit "n")y size/\Ya t(strlit "out")(b+n2w k)%w/\YzC t b(k+2*y).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap x;remember(size-x)as rem;revert x Heqrem.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x ->s t Bound Cur D Prefix E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Y2T _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done];[|injection E as<-;exists x;auto].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(Y40 p Ordinary _ _ _ B);destruct r;contradiction||discriminate E. }
destruct Cur as(I&Narg).
assert(P:YzC u b(k+2*(x+d)))by(apply(Ydjd d 0 p Shape(dec_clock s)u b k x D I ltac:(lia));[rewrite N.add_0_r;exact Prefix|exact B]).
pose proof(YhI _ _ _ Step(dec_clock s)_ I)as I';rewrite B,word_add_n2w in I'.
pose proof(YhI _ _ _ Out(dec_clock s)_ D)as D';rewrite B,(proj1 WORD_ADD_0)in D'.
pose proof(YhI _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B,(proj1 WORD_ADD_0)in N'.
exact(IH(size-(x+d))ltac:(lia)(x+d)eq_refl u t Go(conj I' N')D' P E).
Qed.
Theorem Ydjf {F} (s t:state 64 F)b k n ret:Ya s(strlit "out")(b+n2w k)%w ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->k+2*w2n n<=dimword 64 ->YzC s b k ->evaluate(Yh guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->YzC t b(k+2*w2n n).
Proof.
intros D Narg Fits Cap Pre E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&final& [= <-] &Run& ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s)in Run.
destruct(YdO _ _ _ _ _(fun a b w=>YaG9 _ YaG6 a b w eq_refl)Run)as(u&Wide&Tail).
destruct(YdO _ _ _ _ _(fun a b w=>YaG9 _ YaGG a b w eq_refl)Tail)as(z&Narrow&Ret).
assert(DS:Ya start(strlit "out")(b+n2w k)%w)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor start(strlit "i")(strlit "n")0(w2n n))by(unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct(Ydje true 4 YaG6(w2n n)b k(proj1 YbpE)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits Cap 0 start u ltac:(lia)Cur DS ltac:(rewrite N.mul_0_r,N.add_0_r;exact Pre)Wide)as(x&Bound&C&Du&Data).
destruct(Ydje false 1 YaGG(w2n n)b k(proj2 YbpE)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(auto)ltac:(lia)Cap x u z(proj1 Bound)C Du Data Narrow)as(y&Stop&_&_&Full).
assert(Eq:y=w2n n)by lia;subst y;pose proof(Yqg _ _ _ Ret)as ->;exact Full.
Qed.
End Qalu.
Module Qalv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qar Qg2 Qa1 Qax QU.
Open Scope N_scope.
Import QaA Q53 Qa12 Qalu QAT QVU QaEn.
Local Opaque Yi evaluate.
Import QtU Qa0Z QZH Qaa.
Import Qa0x Qad Qf0 Qsg QaZ.
Import asm.
Import lemmas.
Import SourceSemantics.
Import alignment.
Import QvV QbC Qbe Qiw QdS QgI.
Import Parameters.
Lemma Ydjg {F} g src(s t:state 64 F)dst:Ya s(strlit "out")dst ->Ya s(strlit "k") (n2w 0) -> (exists w,eval s src=Some(ValWord w) /\w2n w<16) ->evaluate(YaGk g src,s)=(None,t) ->exists k:N,k<=1/\ Ya t(strlit "k") (n2w k) /\ YzC t dst k.
Proof.
intros D K(v&V&Sv)E;unfold YaGk in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _).
- destruct(Ya5 _ _ _ _ E)as(u&W&SetK).
destruct(Yc5 _ _ _ _ SetK)as(one& [= <-] & ->).
assert(Dv:eval s(Var Local(strlit "out"))=Some(ValWord dst))by exact D.
destruct(Ybp5 s u(Var Local(strlit "out"))src dst v Dv V Sv W)as(New&_).
exists 1;split;[lia|split;[unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|]].
intros j J;assert(j=0)as ->by lia;rewrite(proj1 WORD_ADD_0);exact New.
- rewrite evaluate_eqn in E;injection E as<-;exists 0;split;[lia|split;[exact K|intros j J;lia]].
Qed.
Theorem Ydjh {F} (s t:state 64 F)hp fp sp p n val:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(Yh guestFn_compact_to_nibbles,s)=(Some(panSem.Return val),t) ->YaGn s t hp fp sp n val/\ (forall len leaf,val=panSem.RStruct[ValWord hp;ValWord len;ValWord leaf] ->YzC t hp(w2n len)).
Proof.
intros M Ptr O P Narg E;unfold Yh in E;cbn[guestFn_compact_to_nibbles body]in E.
apply after_mpt_guard in E;[|exact(proj1 M)].
Ltac decl E name V:=let u:=fresh "decl_state" in let B:=fresh "B" in destruct(returned_decl _ _ _ _ _ _ _ E)as(name&u&V&B& ->);clear E;rename B into E.
decl E byte0 Byte;destruct(YbpC _ _ _ Byte)as(c0w& -> &C0s);decl E first_nibble First;decl E leaf Leaf.
destruct(Yyk _ _ _ _ Leaf)as(flag& ->).
decl E odd Odd;match type of E with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Words:Ya start(strlit "p")p/\ Ya start(strlit "n")n/\ Ya start(strlit "is_leaf")flag).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Words as(Ps&Ns&Fl).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&b&ls&rt&base&allocated&z&Size&L&Run&Init& ->).
cbn[extra.OPT_MMAP eval]in Size;rewrite Ns in Size;injection Size as<-.
assert(C:code start=Yi)by exact(proj1 M);rewrite C in L.
destruct(YAE(n2w 2*n)%w b ls rt(dec_clock start)allocated hp fp sp base C Ptr O L Run)as(-> &Room&Pt&Ot&Mem).
decl Init k0 K0;injection K0 as<-.
match type of Init with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Keys:Ya entry(strlit "out")hp/\ Ya entry(strlit "k") (n2w 0) /\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n/\ Ya entry(strlit "is_leaf")flag).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Keys as(D&K&Pe&Ne&Fe).
destruct(YdO _ _ _ _ _(YaGl _ _)Init)as(u&Write&Tail).
assert(Kc:Ya entry(strlit "c0")c0w).
{ unfold entry,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(YbpB entry(strlit "c0")c0w false Kc C0s)as(nv&Ev&Sv).
destruct(compact_first_byte _ _ entry u hp D K Write)as(k&Max&Ku&Loc&G&High).
destruct(Ydjg _ _ entry u hp D K(ex_intro _ nv(conj Ev Sv))Write)as(k' &Max' &Ku' &Pre).
assert(k'=k)as ->.
{ unfold Ya in Ku,Ku';rewrite Ku in Ku';injection Ku' as Ke;change(dimword 64)with 18446744073709551616 in Ke;rewrite !N.mod_small in Ke by lia;lia. }
assert(Kept:forall key w,key<>strlit "k" ->Ya entry key w ->Ya u key w)by(intros key w Dif V;unfold Ya;rewrite Loc by exact Dif;exact V).
pose proof(Kept(strlit "p")p ltac:(discriminate)Pe)as Pu.
pose proof(Kept(strlit "n")n ltac:(discriminate)Ne)as Nu.
pose proof(Kept(strlit "out")hp ltac:(discriminate)D)as Du.
pose proof(Kept(strlit "is_leaf")flag ltac:(discriminate)Fe)as Fu.
destruct(YrT _ _ _ u _ _ Tail)as(vs&pc&ls2&sh&result0&done0&Args&Look&Convert&Ret).
cbn[extra.OPT_MMAP eval]in Args;rewrite Pu,Nu,Du,Ku in Args;injection Args as<-.
repeat rewrite(proj1 WORD_ADD_0)in Look.
assert(Mu:mapped u)by(eapply YI;[exact Write|exact(YI _ _ _ _ Run M)]).
rewrite(proj1 Mu)in Look.
pose proof(YaGD(ValWord(p+n2w 1)%w)n(ValWord(hp+n2w k)%w)pc ls2 sh(dec_clock u)done0 result0 Mu Look Convert)as(NZ&Fits&Width).
rewrite Width in Room.
assert(Sub:w2n(n-n2w 1)%w=w2n n-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);reflexivity).
assert(Plus:w2n(hp+n2w k)%w=w2n hp+k)by(apply Yq;pose proof(w2n_lt(Yac hp(n2w 2*n)%w));clear -NZ Room H Max;lia).
destruct(YaGm _ _ _ _ _ _(dec_clock u)done0 result0 Look ltac:(rewrite Sub;lia)ltac:(rewrite Plus,Sub;pose proof(w2n_lt(Yac hp(n2w 2*n)%w));clear -NZ Room H Max;lia)Convert)as(Gt&Mt).
assert(NibT:YzC done0 hp(k+2*w2n(n-n2w 1)%w)).
{ assert(Dk:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
pose proof Look as L2;unfold lookup_code in L2;rewrite Dk in L2;destruct(_&&_)%bool;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of Convert with evaluate(_,?st)=_=>apply(Ydjf st done0 hp k(n-n2w 1)%w result0)end;[| |rewrite Sub;lia|rewrite Sub;pose proof(w2n_lt(Yac hp(n2w 2*n)%w));clear -NZ Room H Max;lia|exact Pre|exact Convert];unfold Ya;cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval extra.OPT_MMAP set_locals locals]in Ret;rewrite Du,Ku,Nu,Fu in Ret.
cbn[option.OPTION_BIND]in Ret;repeat rewrite(proj1 WORD_ADD_0)in Ret.
match type of Ret with context[if ?cond then _ else _]=>destruct cond end;[injection Ret as<- <-|discriminate].
assert(LenW:w2n(n2w k+n2w 2*(n-n2w 1))%w=k+2*w2n(n-n2w 1)%w).
{ unfold word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616 in*.
change(2 mod 18446744073709551616)with 2;rewrite Sub,!N.mod_small by lia;lia. }
split.
2:{ intros len leaf Eq;injection Eq as<- <-;rewrite(proj1 WORD_ADD_0),LenW;exact NibT. }
unfold YaGn;exists(n2w k+n2w 2*(n-n2w 1))%w,flag;split;[rewrite(proj1 WORD_ADD_0);reflexivity|split].
- unfold word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616 in*.
change(2 mod 18446744073709551616)with 2;rewrite Sub,!N.mod_small by lia;lia.
- split;[exact Room|split;[|split;[exact Ot|]]].
+change(YaH done0(Yac hp(n2w 2*n)%w)fp sp);unfold YaH;rewrite Gt;change(YaH u(Yac hp(n2w 2*n)%w)fp sp);unfold YaH;rewrite G;exact Pt.
+intros a Above;change(memory done0 a=memory s a).
assert(Ceil:w2n(Yac hp(n2w 2*n)%w)<=w2n sp)by(destruct Ot as(_&A&B&Lw&_);lia).
rewrite Mt by(right;rewrite Plus,Sub;clear -Room NZ Max Above Ceil;lia).
change(memory u a=memory s a);rewrite High by(right;clear -Room NZ Above Ceil;lia).
change(memory allocated a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qalv.
Module Qalw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad Qax Qa0w Qsg QtU Qa12 Qa13 Qa14 Qa72.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qar Qg2 Qax QU Q53 QtU Qa0Z QZH Qaa Qa0w Qa0x Qad Qf0 Qsg QaN.
Import asm.
Import lemmas.
Import SourceSemantics.
Import alignment.
Import Qbe QgI.
Import Parameters.
Import Qa12 Qalv QAT QlV QFA.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi.
Corollary Ydji {F} p n pc ls sh(s t:state 64 F)hp fp sp val:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->lookup_code Yi(strlit "compact_to_nibbles") [ValWord p;ValWord n]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) ->YaGn s t hp fp sp n val/\ (forall len leaf,val=panSem.RStruct[ValWord hp;ValWord len;ValWord leaf] ->YzC t hp(w2n len)).
Proof.
assert(D:FLOOKUP Yi(strlit "compact_to_nibbles")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_compact_to_nibbles,Comb[One;One;One])))by(vm_compute;reflexivity).
intros M P O L E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
eapply Ydjh in E;[exact E|exact M|exact P|exact O| |];match goal with|- Ya _ ?key ?word=>change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord word))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Ydjj {F} (s t:state 64 F)hp fp sp arr p n out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->exists entry final hp' path len flag,mapped entry/\ YaH entry hp' fp sp/\ YbD hp' fp sp/\ w2n hp<=w2n hp' /\ YO0 s entry hp/\ Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n/\ FLOOKUP(locals entry) (strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord len;ValWord flag]) /\ globals t=globals final/\ memory t=memory final/\ evaluate(YaGs,entry)=(Some(panSem.Return out),final) /\ path=hp/\ w2n hp+w2n len<=w2n hp' /\ YzC entry path(w2n len) /\ be entry=be s.
Proof.
intros M Ptr O A P Narg E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&pi0&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
pose proof(YaFY _ _ _ _(set_locals ls(dec_clock s))_ _ L(proj1 M)Run)as(tag&key&size&total& ->).
assert(Fr:QtU.framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(Y0d _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
apply after_mpt_guard in Tail;[|exact(proj1 Mz)].
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(args&block&ls2&rt2&cn0&done0&final&Values&Look&Call&Finish& ->).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values;rewrite FLOOKUP_UPDATE in Values;injection Values as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1 Mz)in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(Yb7c _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call)as Old;destruct(Ydji _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call)as((len&flag& -> &Fit&Room&Pt&Ot&High2) &Nib)end.
match type of Finish with evaluate(_,?st)=_=>exists st end.
exists final,(Yac hp(n2w 2*size)%w),hp,len,flag.
split;[exact(YI _ _ _ _ Call Mz)|split;[exact Pt|split;[exact Ot|split;[clear -Room;lia|split]]]].
- intros a Bound;change(memory done0 a=memory s a);rewrite Old by exact Bound;apply(proj2(proj2 Low));destruct O as(_&H&Fp&_);lia.
- split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[reflexivity|split;[lia|split;[exact(Nib len flag eq_refl)|]]]]]]]]]].
8:{ destruct(evaluate_invariants _ _ _ _ Call)as(_&_&B1&_);destruct(evaluate_invariants _ _ _ _ Run)as(_&_&B2&_).
cbn[set_var set_locals be]in B1,B2|-*;rewrite B1;exact B2. }
all:try reflexivity;try exact Finish;unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;assumption||reflexivity.
Qed.
  Lemma Ydjk {F}(s t:state 64 F)(key:word 64)n(bound:word 64):memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n bound ->memory t a=memory s a) ->w2n key+n<=w2n bound ->aligned 3 bound ->n<dimword 64 ->w2n key+n<dimword 64 ->YzC s key n ->YzC t key n.
Proof.
intros D Be Old Fit Al Nd Kd Pre j J;destruct(Pre j J)as(w&L&Sm);exists w;split;[|exact Sm].
unfold Yio,mem_load_byte in*;rewrite D,Be.
assert(A:w2n(byte_align(key+n2w j)%w)+8<=w2n bound).
{ rewrite YdPw.
assert(P:w2n(key+n2w j)%w=w2n key+j)by(apply Yq;lia).
rewrite P;apply aligned_iff in Al;change(w2n bound mod 8=0)in Al.
assert(Bd:w2n bound=w2n bound/8*8)by(pose proof(N.div_mod(w2n bound)8 ltac:(discriminate));lia).
assert(Q:(w2n key+j)/8<w2n bound/8)by(apply N.div_lt_upper_bound;[discriminate|lia]).
lia. }
rewrite Old by exact A;exact L.
Qed.
End Qalw.
Module Qalx.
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
Import Qam QN QT QU QQ Qbe Qax Qaa QaZ QaIw QaN QAr Qar.
Import Parameters.
Import Qar QAr QaM.
Import alignment.
Import Qar Qlc.
Import ProtectedGlobal.
Import QAT QdH QaM QaQ QAr.
Import finite_map alist.
Import QN QT QU QJ QaZ QaQ Qaa QoR Qar QaN QaK QgM QaX QAT QaO Qax Qam QQ QbX QaT.
Import SourceSemantics.
Import QAr QaQ.
Import panSem.
Import asm.
Import Qar QaWd QAr QaQ QT Qam QaK QaO QiF Qax QN Qa7 QU QaM QJ QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import Qax ProtectedGlobal.
Import Q7j QWx Qa7 QaO QaK QgI QyP Qf0 Qar QtU QbX QbY Qbe Qr7 QaN Qg2 QAr QaQ.
Import Base.
Import QaWT QtU Qsg QaWU QHh Q5A Qa16 Qa7 Qam QyP QaK QaO QN Qab QaWy QaX3 Qax QaN Qa72 Q53 QdH QaZ Qg2 QaQ Qar QT QU QQ QAr.
Import Qaa QaWV QaWj QaX5 QaWd.
Open Scope N_scope.
Local Opaque evaluate.
Import Qalf QaLy Qax QtU.
Local Opaque Yi.
Local Example leaf_item_binding:YaGy=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item") (YcmW(strlit "arr")1)Ycma.
Proof. reflexivity. Qed.
Local Transparent Yi.
Local Example leaf_constructor_lookup:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)], (Yh guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem Ydjl {F}(s t:state 64 F)hp fp sp arr path path_len flag p n lo hi out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "arr")arr ->Yrp s arr 2 lo hi ->hi<dimword 64 ->FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(YaGy,s)=(Some(panSem.Return out),t) ->exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\ memory t(hp+n2w 48)%w=panSem.Word ptr/\memory t(hp+n2w 56)%w=panSem.Word len/\ lo<=w2n ptr/\w2n ptr+w2n len<=hi/\memory t hp=panSem.Word(n2w 1) /\memory t(hp+n2w 16)%w=panSem.Word n/\ memory t(hp+n2w 32)%w=panSem.Word path/\memory t(hp+n2w 40)%w=panSem.Word path_len/\ (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\memaddrs t=memaddrs s/\be t=be s.
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(YaH2 s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)as(Returned&_&_).
rewrite leaf_item_binding in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&body&ls&rt&val&parsed&last&Args&Look&Parse&Tail& ->).
destruct(YcmY s parsed(strlit "arr")arr 1 2 lo hi args body ls rt val Map Arr Rows ltac:(lia)Limit Args Look Parse)as(tag&ptr&len&total& -> &Lo&Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:QtU.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(Y0d _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)as(Mapped&Ordered&Pointers&BelowF&_).
unfold Ycma in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(values&leaf&le&sh&result&made&last' &Values&Lookup&Construct&Finish& ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as<-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY|+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len) |+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:Ya make(strlit "nib")path/\Ya make(strlit "nlen")path_len/\ Ya make(strlit "vptr")ptr/\Ya make(strlit "vlen")len).
{ unfold Ya;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A&B&X&Y).
pose proof(YcmZ make made hp path path_len ptr len result C(proj1 Pointers)A B X Y Construct)as(_&Ptr&Len).
pose proof(YcIp make made hp path path_len ptr len result C(proj1 Pointers)A B X Y Construct)as Tag.
assert(Sc:YAw(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(YcKb make made hp path path_len ptr len result C(proj1 Pointers) (proj1(proj2 Ordered))A B X Y Construct)as(K32&K40).
destruct(Y5G make made hp result C(proj1 Pointers) (proj1(proj2 Ordered))Sc Construct)as(-> &_&_&_&Outside).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:Ya leaf_entry(strlit "lf")hp)by(unfold leaf_entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:Ya leaf_entry(strlit "p")p/\Ya leaf_entry(strlit "n")n)by(unfold leaf_entry,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval&Nval).
destruct(Yc4 _ _ _ _ _ _ Finish)as(u&First&Next).
destruct(Yc4 _ _ _ _ _ _ Next)as(v&Second&Return).
destruct(Ybr _ _ _ _ First)as(Lu&_).
assert(Lf:Ya u(strlit "lf")hp)by(unfold Ya;now rewrite Lu).
assert(Nf:Ya u(strlit "n")n)by(unfold Ya;now rewrite Lu).
destruct(YbT leaf_entry u _(Var Local(strlit "p"))_ _(Ybj leaf_entry _ _(n2w 8)Leaf)Pval First)as(_&_&Keep1).
destruct(YbT u v _(Var Local(strlit "n"))_ _(Ybj u _ _(n2w 16)Lf)Nf Second)as(_&Stored2&Keep2).
pose proof(f_equal(@memory _ _) (YbW5 _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off[->| ->];rewrite Keep2,Keep1;try reflexivity;intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|split;[|split;[|split;[|split;[|split;[|split]]]]]]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite<-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- change(memory last'(hp+n2w 16)%w=panSem.Word n);rewrite Mem;exact Stored2.
- change(memory last'(hp+n2w 32)%w=panSem.Word path);rewrite Mem,Keep2,Keep1;[exact K32| |];intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- change(memory last'(hp+n2w 40)%w=panSem.Word path_len);rewrite Mem,Keep2,Keep1;[exact K40| |];intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- intros a Low;change(memory last' a=memory s a);rewrite Mem.
pose proof(w2n_lt hp)as HL;pose proof Ord as(_&Hl&Fp&_);change scratchStart with 2952790016 in Hl,Fp.
assert(N8:a<>(hp+n2w 8)%w)by(intro E;subst a;rewrite Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(N16:a<>(hp+n2w 16)%w)by(intro E;subst a;rewrite Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep2 by exact N16;rewrite Keep1 by exact N8.
change(memory made a=memory s a);rewrite Outside by(left;lia).
change(memory parsed a=memory s a);apply(proj2(proj2 BelowF));lia.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Be&_);exact Be.
Qed.
End Qalx.
Module Qaly.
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
Import QN QT QU QQ Qbe Qaa Qad QaIw QaN QAr Qar.
Import Parameters.
Import Qar QAr QaM.
Import alignment.
Import Qar Qlc.
Import ProtectedGlobal.
Import QIh Q84 Q61 QZs QAT QdH QaM QaQ QAr.
Import finite_map alist.
Import QN QT QU QJ QIh Qad QaQ Qaa QoR Qar QaN QgM QaX QAT QQ QbX QaT.
Import SourceSemantics.
Import Qa1.
Import QZs QAr QaQ.
Import panSem.
Import asm.
Import Qar QaWd QAr QaQ QT QiF Qad QN Qa7 Qa1 QU QaM QJ Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI QyP Qf0 Qar QtU QbX QbY Qbe Qr7 QaN Qg2 Qa1 QAr QaQ QZs.
Import Base.
Import Qa0a Qsg QtU QaWY Qa13 Qa1B Qa7 QyP QN Qab QaWy QaX3 QaN Qa72 Q53 QdH Qg2 Qa1 QaQ Qar Qad QT QU QQ QAr.
Import Qaa QaWj QaX5 QaWd QFA.
Open Scope N_scope.
Local Opaque evaluate.
Import QaWY Qalf Qalw QZs Q61 QIh Q84 QAT QFA QaQ.
Import alignment.
  Lemma Ydjm {F}(s t:state 64 F)(hp next:word 64)live kinds more ks:Yxa s(w2n hp)live kinds ->YjO(w2n hp)live kinds ->aligned 3 hp ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->forall n,live n ->Yu4(ks n) ->exists key len,memory t(n+n2w 32)%w=Word key/\memory t(n+n2w 40)%w=Word len/\ (len=n2w 0 \/YzV t key len(w2n next)) /\YiR(YNd key(w2n len))(YxJ more ks).
Proof.
intros Sep Blocks Al Grow D Be Old Fresh Same n In Pb.
rewrite Same in Pb by exact In.
destruct(Sep n In Pb)as(key&len&P&L&Sl&Dj).
pose proof(proj1 Blocks n In)as Fit;pose proof(w2n_lt hp)as HL.
assert(Pb40:40+8<=Yc6(kinds n))by(destruct Pb as[E|E];rewrite E;cbn[Yc6];lia).
exists key,len;split;[rewrite Old;[exact P|rewrite Yq by lia;lia]|split;[rewrite Old;[exact L|rewrite Yq by lia;lia]|split]].
- destruct Sl as[Z|(Kf&Pre)];[now left|right].
split;[lia|].
apply(Ydjk s t key(w2n len)hp D Be Old Kf Al);[pose proof(w2n_lt len);lia|lia|exact Pre].
- intros x Cx(m&Im&Lo&Hi).
destruct(Fresh m Im)as[Om|Nm].
+apply(Dj x Cx);exists m;split;[exact Om|rewrite<-(Same m Om);lia].
+destruct Cx as(i&I& ->).
destruct Sl as[Z|(Kf&_)];[subst len;change(w2n(n2w 0:word 64))with 0 in I;lia|].
rewrite YdPw in Lo.
assert(Pk:w2n(key+n2w i)%w=w2n key+i)by(apply Yq;pose proof(w2n_lt len);lia).
rewrite Pk in Lo;pose proof(N.mul_div_le(w2n key+i)8 ltac:(discriminate));lia.
Qed.
  Lemma Ydjn(key len base:word 64)live kinds more ks(hp:word 64):w2n hp<=w2n key ->w2n key+w2n len<=w2n base ->YjO(w2n hp)live kinds ->aligned 3 hp -> (forall n,more n ->live n \/n=base) ->(forall n,live n ->ks n=kinds n) ->YiR(YNd key(w2n len))(YxJ more ks).
Proof.
intros Lo Hi Blocks Al More Same x(i&I& ->)(m&Im&L&U).
rewrite YdPw in L,U.
assert(P:w2n(key+n2w i)%w=w2n key+i)by(apply Yq;pose proof(w2n_lt base);lia).
rewrite P in L,U;pose proof(N.mul_div_le(w2n key+i)8 ltac:(discriminate)).
assert(Q:w2n key+i<8+(w2n key+i)/8*8)by(pose proof(N.mod_lt(w2n key+i)8 ltac:(discriminate));pose proof(N.div_mod(w2n key+i)8 ltac:(discriminate));lia).
destruct(More m Im)as[Om| ->].
- pose proof(proj1 Blocks m Om);rewrite(Same m Om)in U.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
assert(Bd:w2n hp=w2n hp/8*8)by(pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia).
assert(Dv:w2n hp/8<=(w2n key+i)/8)by(apply N.div_le_mono;[discriminate|lia]).
lia.
- lia.
Qed.
Local Lemma trie_blocks_raise hp upper kinds live:hp<=upper ->YjO hp live kinds ->YjO upper live kinds.
Proof.
intros Grow[Fit Sep];split;[intros n In;exact(N.le_trans _ _ _(Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends(hp base:word 64)kinds live kind:YjO(w2n hp)live kinds ->w2n hp<=w2n base ->forall node,live node ->(live node \/node=base) /\Ygy kinds base kind node=kinds node.
Proof.
intros(Fit&_)Grow n In;split;[left;exact In|].
unfold Ygy;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn[Yc6]in Fit;lia.
Qed.
Local Example witness_list_binding_shape:list_site=Ycmk.
Proof. reflexivity. Qed.
Local Example list_slices_lookup:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma list_slice_call_args(data rem:word 64):lookup_code Yi(strlit "rlp_list_to_slices")[ValWord data;ValWord rem]=Some(Yh guestFn_rlp_list_to_slices, (FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord rem),Comb[One;One])).
Proof.
unfold lookup_code;rewrite list_slices_lookup.
match goal with|- (if ?test then _ else _)=_=>assert(Check:test=true)by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);rewrite Check;reflexivity end.
Qed.
Theorem Ydjo {F}(s t:state 64 F)hp fp sp ptr rem lo hi out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) -> (out=YaHT/\YaH t hp fp sp) \/exists(count:word 64)(entry final:state 64 F),let next:=Yac hp(n2w(w2n count*16))in mapped entry/\YaH entry next fp sp/\YbD next fp sp/\ w2n hp+w2n count*16<=w2n next/\ Ya entry(strlit "arr")hp/\Yrp entry hp(w2n count)lo hi/\ Ya entry(strlit "p")ptr/\Ya entry(strlit "n")rem/\be entry=be s/\ memory t=memory final/\globals t=globals final/\ ((count=n2w 2/\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/ (count=n2w 17/\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord P N Low Fit Cap Run.
unfold Yh in Run;cbn[guestFn__decode_step body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it&last&_&It& ->).
destruct(returned_decl _ _ _ _ _ _ _ It)as(err&finish&_&Err& ->).
lazymatch type of Err with evaluate(_,?u)=_=>set(start:=u)in*end.
destruct(YaG0 _ _ _ _ start finish _(proj1 Map)Err)as(args&body&ls&rt&value&parsed&Args&Look&Parse&Tail).
change(extra.OPT_MMAP(eval start)[Var Local(strlit "p");Var Local(strlit "n")]=Some args)in Args.
unfold start in Args;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args.
rewrite !FLOOKUP_UPDATE,P,N in Args;injection Args as<-.
set(parsed_entry:=set_locals ls(dec_clock start))in Parse.
assert(Fr:QtU.framed s parsed_entry hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(YaHR _ _ _ _ Look s parsed_entry parsed hp fp sp value Fr Parse)as(Mapped&Order& (Pointers& (_&BeP&_) &_)).
destruct(YaAq ptr rem value(YaAp ptr rem body ls rt(dec_clock start)parsed value Map Look Parse)ltac:(pose proof(w2n_lt hp);lia))as(tag&data&len& -> &Lo&Hi).
set(before:=set_var(strlit "it")(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem]) (set_locals(locals start)parsed))in Tail.
destruct(YaHU _ _ before finish out(proj1 Mapped)Tail)as[(Returned& ->)|List];[left;exact(conj Returned Pointers)|right].
assert(Item:FLOOKUP(locals before)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem]))by(unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ycml before finish hp fp sp tag data len rem lo hi out Mapped Pointers Order Item ltac:(lia)ltac:(lia)Cap List)as(count&entry&final&M& (Size&Ap&Op& (_&BeE&_) &_) &Arr&Rows&Keep&Gl&Mem&Choice).
assert(Pe:Ya entry(strlit "p")ptr)by(unfold Ya;rewrite Keep by discriminate;unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ne:Ya entry(strlit "n")rem)by(unfold Ya;rewrite Keep by discriminate;unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
exists count,entry,final.
assert(BeS:be entry=be s)by(rewrite BeE;unfold before;cbn[set_var set_locals be];rewrite BeP;reflexivity).
exact(conj M(conj Ap(conj Op(conj Size(conj Arr(conj Rows(conj Pe(conj Ne(conj BeS(conj Mem(conj Gl Choice))))))))))).
Qed.
End Qaly.
Module Qalz.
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
Import Q5o Q53 QgX Qar Qad QaWd QaWw QZH Qaa Q6m QT QU QQ QAr Qr9 QaQ QaZ QaC Qbg Qa72 Qdd.
Import Parameters.
Import Q5o Qa1D QaWc QaWu QaWb Q53 QgX Qar Qad QaWd QAr Qr9 Qaa QQ QU QaWx QaWy Qals Qalf Qalt QaSw.
Open Scope N_scope.
Local Opaque evaluate.
Theorem ext_resume_cells {F}(s t:state 64 F)hp fp sp top child lo hi kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s(strlit "result")child ->YfX live child ->Ykp s hp lo hi kinds live ->evaluate(YaFv,s)=(None,t) ->let ks:=Ygy kinds hp extension_block in let more:=fun n=>live n \/n=hp in Ykp t(Yac hp(n2w 56))lo hi ks more/\ YO0 s t hp/\ (w2n sp<=w2n top ->w2n top+88<=dimword 64 ->memory t(hp+n2w 16)%w=memory s(top+n2w 56)%w) /\ memory t(hp+n2w 48)%w=panSem.Word child.
Proof.
intros M Arena Order Top Child Live Forest Run ks more.
destruct(Ya5 _ _ _ _ Run)as(u&Guard&Rest).
pose proof(YIy _ _ s u(proj1 M)Guard)as ->.
destruct(Yd3 _ _ _ _ _ _ Rest)as(ck&z&_&Tail& ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(Ya5 _ _ _ _ Tail)as(v&Check&Build).
pose proof(YIy _ _ start v(proj1 M)Check)as ->.
destruct(Yhn _ _ _ _ _ _ _ Build)as(args&pc&ls&rt&value&alloc&y&A&L&Call&Finish& ->).
assert(R:Ya start(strlit "result")child).
{ unfold start;exact(Yat s(strlit "ck")ck(strlit "result")child ltac:(discriminate)Child). }
change(extra.OPT_MMAP(eval start) [panLang.Load One(increment YbB(n2w 64));panLang.Load One(increment YbB(n2w 72));Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment YbB(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment YbB(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(YgT _ _ _ P)as(nib& ->).
destruct(YgT _ _ _ Q)as(len& ->).
cbn[eval option.OPTION_BIND]in A;rewrite R in A;injection A as<-.
change(lookup_code(code s) (strlit "node_new_ext")[ValWord nib;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 M),YaFs in L.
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
destruct(Ycnt callee alloc hp fp sp nib len child value lo hi kinds live M Arena Order Nib Len Ch Live Forest Call)as((-> &Room&Lim&_&Keep) &Allocated).
destruct(YcIq callee alloc hp nib len child(ValWord hp)(proj1 M)(proj1 Arena)Nib Len Ch Call)as(_&Link).
set(entry:=set_var(strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:Ya entry(strlit "ex")hp)by apply YaS.
assert(T:Ya entry YbB top).
{ unfold entry,start,Ya,YbB;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(Ycns entry y(strlit "ex") (Yac hp(n2w 56))hp top lo hi ks more Ex T(or_intror eq_refl)Allocated Finish)as(End&_&Bound).
assert(HSp:w2n(Yac hp(n2w 56))<=w2n sp)by(destruct Order as(_&_&C&D&_);change(w2n Yy)with scratchStart in Lim;lia).
split;[exact End|split;[|split]].
2:{ intros Low High.
assert(T56:w2n(top+n2w 56)%w=w2n top+56)by(apply Yq;lia).
pose proof(w2n_lt(Yac hp(n2w 56))).
change(memory y(hp+n2w 16)%w=memory s(top+n2w 56)%w).
rewrite(Ydjb entry y(strlit "ex")hp top Ex T).
- change(memory alloc(top+n2w 56)%w=memory s(top+n2w 56)%w);rewrite Keep;[reflexivity|right;rewrite T56;lia].
- intro E;apply(f_equal w2n)in E;rewrite T56,Yq in E by lia;lia.
- exact Finish. }
2:{ change(memory y(hp+n2w 48)%w=panSem.Word child);rewrite Bound;[exact Link| |];intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt(Yac hp(n2w 56)));lia);lia. }
intros a Older;change(memory y a=memory s a).
assert(Away:forall i,0<i<=16 ->a<>(hp+n2w i)%w).
{ intros i Pos Eq;subst a;rewrite Yq in Older by(pose proof(w2n_lt(Yac hp(n2w 56)));lia);lia. }
assert(OldAddr:w2n a<w2n hp)by lia.
rewrite Bound by(apply Away;lia);exact(Keep a(or_introl OldAddr)).
Qed.
Lemma record_brs_live {F}(s:state 64 F)hp lo hi kinds live top frames:active_witness_records s hp lo hi kinds live top frames ->forall b,List.In b(record_brs(memory s)top frames) ->live b.
Proof.
revert top;induction frames as[|f rest IH];intros top Act b I;[contradiction|].
destruct Act as(arr&prev&_&_&Br&Link&Tail).
cbn[record_brs]in I;rewrite Link in I;cbn[theWord]in I;apply in_app_or in I as[I|I].
- destruct f;[contradiction|].
destruct Br as(br&L&_&B);rewrite B in I;cbn[theWord]in I;destruct I as[<-|[]];exact L.
- exact(IH prev Tail b I).
Qed.
Theorem ext_state_extras {F}(s t:state 64 F) (hp fp sp top child db arr end_db:word 64)n lo hi rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s YeL(n2w 0) ->Ya s(strlit "result")child ->YfX live child ->witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->Ykp s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(ExtensionFrame::rest) ->separated_record_arrays(memory s)top(ExtensionFrame::rest)kinds live ->YCL s db arr n lo hi end_db ->YEj 0(w2n end_db)kinds live ->w2n end_db<=w2n hp ->asm_extras s top(ExtensionFrame::rest)0 live kinds hi ->hi<=heapEnd ->evaluate(YaFv,s)=(None,t) ->let next:=Yac hp(n2w 56)in let ks:=Ygy kinds hp extension_block in let more:=fun node=>live node \/node=hp in exists parent,w2n hp<=w2n next/\YaH t next fp sp/\YbD next fp sp/\ Ya t YbB parent/\Ya t YeL(n2w 0) /\ Ya t(strlit "result")hp/\ witness_chain(memory t)(w2n sp)scratchEnd parent rest/\ Ykp t next lo hi ks more/\ active_witness_records t next lo hi ks more parent rest/\ separated_record_arrays(memory t)parent rest ks more/\ YCL t db arr n lo hi end_db/\ YEj 0(w2n end_db)ks more/\asm_extras t parent rest 0 more ks hi.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix DbEnd Asm HiE Run next ks more.
pose proof Chain as ChainC;pose proof Record as RecordC;pose proof Order as(HBase&_&_&_&_&HAl&_).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(ext_resume_cells s t hp fp sp top child lo hi kinds live M Arena Order Top Child Live Forest Run)as(New&Kept&Len16&Link48).
destruct(YaFw s t hp fp sp top scratchEnd rest 0 M Arena Order Top Mode Ceiling Chain Run)as(parent&P&Result&Md&Ptr&Ord&Grow&Ch&_).
destruct Chain as(_&Low&High&_&saved&Link&Tail).
destruct(YaHd s t hp fp sp top saved M Arena Order Top Link Low Run)as(Saved&Above).
assert(Same:parent=saved).
{ unfold Ya in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
subst saved.
destruct Record as(d&prev&_&_&_&Link' &Older).
rewrite Link in Link';injection Link' as Eq;subst prev.
destruct Sep as(_&prev&_&Link' &_&Ranges).
rewrite Link in Link';injection Link' as Eq;subst prev.
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,Ygy;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[Yc6]in Fit;lia. }
assert(NewNodes:Ycmx(w2n hp)live more).
{ intros node[In| ->];[now left|right;lia]. }
assert(Scratch:forall a,active_witness_record_cell(memory s)parent rest a ->memory t a=memory s a).
{ intros a A;apply Above.
pose proof(Ycmv parent rest(memory s)(w2n top+88)scratchEnd a Tail Ceiling A);lia. }
assert(Database:YCL t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(Ycno s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;apply Kept;lia. }
assert(Rise:w2n hp<=w2n next)by(unfold next;lia).
exists parent;split;[exact Rise|split;[exact Ptr|split;[exact Ord|]]].
split;[exact P|split;[exact Md|split;[exact Result|split;[exact Ch|split;[exact New|]]]]].
split.
- apply(Ycmt s t hp next lo hi kinds live ks more parent rest Older); [exact Rise|intros node In;exact(conj(or_introl In)(OldKinds node In))|exact Kept|exact Scratch].
- split.
+exact(Ycn0 s t hp lo hi kinds live ks more parent rest Older Ranges NewNodes OldKinds Scratch).
+split;[exact Database|].
split;[exact(Ycmy 0(w2n end_db)(w2n hp)kinds live ks more Prefix DbEnd NewNodes OldKinds)|].
destruct Asm as(XS&RecS&DupS&_).
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top(ExtensionFrame::rest)ChainC(fun a A _ _ _=>Above a A))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT&BrsEq).
assert(LinkT:memory t top=panSem.Word parent)by(destruct Cells as(K0&_);rewrite K0;exact Link).
pose proof(record_brs_live s hp lo hi kinds live top(ExtensionFrame::rest)RecordC)as BrsLive.
destruct RecS as((w&W&Wb) &_).
assert(BE:record_brs(memory t)parent rest=record_brs(memory s)parent rest)by(pose proof BrsEq as X;cbn[record_brs app]in X;rewrite LinkT,Link in X;exact X).
split;[|split;[destruct RecT as(_&RT);rewrite LinkT in RT;exact RT|split]].
*apply(decoded_extras_extend t live kinds hp extension_block(decoded_extras_old s t hp live kinds(proj1 Forest)XS Kept)).
-- intro L;pose proof(proj1(proj1 Forest)hp L);pose proof(YkQ(kinds hp));lia.
-- exact HAl.
-- apply fresh_cache_domain;[exact HBase|destruct Ord as(_&OC&_);unfold next in*;lia|exact HAl].
-- rewrite(Len16 Low ltac:(lia)),W;cbn[theWord];lia.
-- rewrite Link48;cbn[theWord];intro EC;subst child;destruct Live as[Z|L]; [change(w2n(n2w 0:word 64))with 0 in HBase;rewrite Z in HBase;change sourceBase with 2701131776 in HBase;cbn in HBase;lia|pose proof(proj1(proj1 Forest)hp L);pose proof(YkQ(kinds hp));lia].
*cbn[record_brs app]in DupS;rewrite Link in DupS;cbn[theWord]in DupS;rewrite BE;exact DupS.
*intros _ r R;right;unfold Ya in R,Result;rewrite Result in R;injection R as<-.
intro I;rewrite BE in I.
assert(L:live hp)by(apply(BrsLive hp);cbn[record_brs app];rewrite Link;exact I).
pose proof(proj1(proj1 Forest)hp L);pose proof(YkQ(kinds hp));lia.
Qed.
End Qalz.
Module Qam0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qa0n Ql0 Qa0w QZH QgX Qar Q53 QaX1 QaWd QaWS QaQ QAr Qr9 QQ QyP QaO QaK Qaa Qam QbC QaZ QU Qbg QaC QyY QeL QaWc QaWa.
Open Scope N_scope.
Local Opaque evaluate.
Import QaX2 Qals.
Local Lemma advancing_branch_occupancy {F}(s t:state 64 F)top guard:Ya s YbB top ->evaluate(If guard(Store(increment YbB(n2w 40)) (Op Add[panLang.Load One(increment YbB(n2w 40));Const(n2w 1)]))Skip,s)=(None,t) ->locals t=locals s/\globals t=globals s/\ (forall a,a<>(top+n2w 40)%w ->memory t a=memory s a).
Proof.
intros Top Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[test]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(Yvb _ _ _ _ Run)as(value&Value).
destruct(YB5 _ _ _ _ Value)as(x&y&_&_& ->).
destruct(YbT _ _ _ _ _ _(Ybj s _ _(n2w 40)Top)Value Run)as(_&_&Keep).
destruct(Ybr _ _ _ _ Run)as(L&G);exact(conj L(conj G Keep)).
- rewrite(evaluate_eqn Skip)in Run;injection Run as<-;auto.
Qed.
Theorem Ydjp {F}(s t:state 64 F) (hp fp sp branch top arr:word 64)slot lo hi kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s Yzp branch ->Ya s(strlit "i")(n2w slot) ->slot<16 ->memory s(top+n2w 24)%w=panSem.Word arr ->Yrp s arr 17 lo hi ->hi<dimword 64 ->live branch ->kinds branch=branch_block ->w2n sp<=w2n top ->w2n top+88<=dimword 64 ->Ykp s hp lo hi kinds live ->evaluate(YaCc,s)=(None,t) ->Ykp t hp lo hi kinds live/\ (forall prev,memory s top=panSem.Word prev ->Ya t YbB(if slot<? 15 then top else prev)) /\ (forall a,w2n a<w2n hp \/w2n sp<=w2n a -> (forall off,Yco7 off ->a<>(branch+n2w off)%w) ->a<>(top+n2w 32)%w ->memory t a=memory s a) /\ (slot=15 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w) /\ (slot<15 ->forall a,a<>(top+n2w 32)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Top Br Idx Index Arr Rows Hi Live Kind Above Room Forest Run.
destruct(Ya5 _ _ _ _ Run)as(u&Inc&Test).
destruct(Yc5 _ _ _ _ Inc)as(index&Step& ->).
pose proof(Ybj s _ _(n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in Step;injection Step as<-.
set(start:=set_var(strlit "i")(ValWord(n2w(slot+1)))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(I:Ya start(strlit "i")(n2w(slot+1)))by apply YaS.
assert(T:Ya start YbB top)by(exact(Yat s(strlit "i")(ValWord(n2w(slot+1)))YbB top ltac:(discriminate)Top)).
assert(B:Ya start Yzp branch)by(exact(Yat s(strlit "i")(ValWord(n2w(slot+1)))Yzp branch ltac:(discriminate)Br)).
rewrite I in Test;cbn[ValWord word_cmp]in Test.
destruct(N.lt_ge_cases slot 15)as[Small|Last].
- assert(Comparison:word_lt(n2w(slot+1):word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false/\ (slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Comparison in Test.
destruct(Ya5 _ _ _ _ Test)as(v&PutSlot&Finish).
pose proof(Ybj start _ _(n2w 32)T)as Addr;unfold increment,YbB in Addr.
destruct(YbT start v _(Var Local(strlit "i"))_ _ Addr I PutSlot)as(_&_&Keep).
destruct(Ybr _ _ _ _ PutSlot)as(L&_).
destruct(Ya5 _ _ _ _ Finish)as(z&StepSlot&StepMode).
destruct(Yc5 _ _ _ _ StepSlot)as(new_slot&_& ->).
destruct(Yc5 _ _ _ _ StepMode)as(new_mode&_& ->).
assert(Old:forall a,w2n a+8<=w2n hp ->memory v a=memory s a).
{ intros a Fit;apply Keep;intros ->;rewrite Yq in Fit by lia.
destruct Order as(_&Heap&Fp&Sp&_);lia. }
destruct Forest as(Layout&Graph&Values).
split.
+split;[exact Layout|].
exact(conj(Ycn1 _ _ hp _ _ Layout Graph Old) (YcmR _ _ hp lo hi _ _ Layout Values Old)).
+split;[|split;[|split;[intro;lia|intros _ a D;exact(Keep a D)]]].
*intros prev _;rewrite(proj2(N.ltb_lt _ _)Small).
unfold Ya,YbB in*;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,L;exact T.
*intros a _ _ D;exact(Keep a D).
- assert(slot=15)by lia;subst slot.
change(15+1)with 16 in Test.
change(evaluate(YaFZ,start)=(None,t))in Test.
destruct(Yd3 _ _ _ _ _ _ Test)as(src&v&Read&Rest& ->).
rewrite(YUa start top 24 arr src T Arr Read)in Rest.
set(entry:=set_var(strlit "arr2")(ValWord arr)start)in Rest.
assert(A:Ya entry(strlit "arr2")arr)by apply YaS.
assert(T':Ya entry YbB top)by(exact(Yat start(strlit "arr2")(ValWord arr)YbB top ltac:(discriminate)T)).
assert(B':Ya entry Yzp branch)by(exact(Yat start(strlit "arr2")(ValWord arr)Yzp branch ltac:(discriminate)B)).
destruct(Ydjc entry v hp fp sp arr branch top lo hi kinds live M Arena Order A Rows Hi B' T' Live Kind Forest Rest)as(End&Parent&Keep&Len).
split;[exact End|].
split;[|split;[|split;[|intro;lia]]].
+intros prev Link;change(Ya(YcX start v(strlit "arr2"))YbB prev).
apply YcJ;[discriminate|exact(Parent prev Above Link)].
+intros a Area Off _;apply Keep;[exact Area|apply Off;now left|apply Off;now right;left|apply Off;now right;right;left|apply Off;now right;right;right].
+intros _;change(memory v(branch+n2w 16)%w=memory s(top+n2w 56)%w);exact(Len Above Room).
Qed.
Theorem Ydjq {F}(s t:state 64 F) (hp fp sp branch top child arr:word 64)slot lo hi kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s(strlit "result")child ->memory s(top+n2w 16)%w=panSem.Word branch ->YKw(memory s)top(BranchFrame slot) ->Ycmo s top arr 17 lo hi ->w2n arr+272<=w2n hp ->YEj(w2n arr)(w2n arr+272)kinds live ->hi<dimword 64 ->live branch ->kinds branch=branch_block ->YfX live child ->w2n sp<=w2n top ->w2n top+88<=dimword 64 ->Ykp s hp lo hi kinds live ->evaluate(YaFL,s)=(None,t) ->Ykp t hp lo hi kinds live/\ (forall prev,memory s top=panSem.Word prev ->Ya t YbB(if slot<? 15 then top else prev)) /\ (forall a,w2n a<w2n hp \/w2n sp<=w2n a -> (forall off,Yco7 off ->a<>(branch+n2w off)%w) ->a<>slot_address branch slot ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->memory t a=memory s a) /\ memory t(slot_address branch slot)=panSem.Word child/\ (slot=15 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w) /\ (slot<15 ->memory t(branch+n2w 16)%w=memory s(branch+n2w 16)%w).
Proof.
intros M Arena Order Top Child Br(Index&Tag&Cursor) (Arr&Rows)Extent SeparatedRanges Hi Live Kind Valid Low Upper(Layout&Graph&Values)Run.
assert(Floor:w2n hp<=w2n sp).
{ destruct Order as(_&Heap&Fp&Sp&_);lia. }
destruct(Yd3 _ _ _ _ _ _ Run)as(b&u&BRead&Body& ->).
rewrite(YUa s top 16 branch b Top Br BRead)in Body.
set(outer:=set_var(strlit "br")(ValWord branch)s)in Body.
assert(T:Ya outer YbB top)by(exact(Yat s(strlit "br")(ValWord branch)YbB top ltac:(discriminate)Top)).
destruct(Yd3 _ _ _ _ _ _ Body)as(i&v&Read&Updates& ->).
rewrite(YUa outer top 32(n2w slot)i T Cursor Read)in Updates.
set(entry:=set_var(strlit "i")(ValWord(n2w slot))outer)in Updates.
assert(Ready:Ya entry YbB top/\Ya entry(strlit "i")(n2w slot) /\ Ya entry Yzp branch/\Ya entry(strlit "result")child).
{ unfold entry,outer,Ya,YbB,Yzp;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Ready as(Te&I&B&Ch).
destruct(Ya5 _ _ _ _ Updates)as(linked&PutChild&Rest).
destruct(Ya5 _ _ _ _ Rest)as(ready&Occ&Advance).
destruct(Yco6 entry linked(w2n hp)kinds live branch child slot lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Graph Values Live Kind Index Valid B I Ch PutChild)as(Linked&VLinked).
destruct(YbT entry linked child_address(Var Local(strlit "result"))_ child(YaFH entry branch slot B I)Ch PutChild)as(_&Stored&KeepChild).
destruct(Ybr _ _ _ _ PutChild)as(L&G).
assert(Tl:Ya linked YbB top)by(unfold Ya;rewrite L;exact Te).
destruct(advancing_branch_occupancy linked ready top _ Tl Occ)as(Lr&Gr&KeepOcc).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room.
change(w2n branch+176<=w2n hp)in Room.
unfold slot_address;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BranchFits:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room;exact Room. }
assert(KeepHeap:forall a,w2n a+8<=w2n hp ->memory ready a=memory linked a).
{ intros a Fit;apply KeepOcc;intros ->;rewrite Yq in Fit by lia;lia. }
assert(Forest:Ykp ready hp lo hi kinds live).
{ split;[exact Layout|].
exact(conj(Ycn1 _ _ hp _ _ Layout Linked KeepHeap) (YcmR _ _ hp lo hi _ _ Layout VLinked KeepHeap)). }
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
exact(Ycmz(w2n arr)(w2n arr+272)(w2n hp)kinds live branch a(32+slot*8)Layout ltac:(pose proof(w2n_lt hp);lia)Live ltac:(rewrite Kind;cbn[Yc6];lia)SeparatedRanges From To). }
assert(ReadyRows:Yrp ready arr 17 lo hi).
{ intros j J;destruct(Rows j J)as(ptr&len&Data&Span).
exists ptr,len;split;[|exact Span].
unfold descriptor in*;rewrite !KeepRow;[exact Data| | | |].
- rewrite(proj2(YAm arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj2(YAm arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(YAm arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(YAm arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Map:mapped ready)by(exact(YI _ _ _ _ Occ(YI _ _ _ _ PutChild M))).
assert(Ptrs:YaH ready hp fp sp)by(unfold YaH;rewrite Gr,G;exact Arena).
assert(Locs:forall k w,Ya entry k w ->Ya ready k w).
{ intros k w W;unfold Ya;rewrite Lr,L;exact W. }
destruct(Ydjp ready v hp fp sp branch top arr slot lo hi kinds live Map Ptrs Order(Locs _ _ Te)(Locs _ _ B)(Locs _ _ I)Index Saved ReadyRows Hi Live Kind Low Upper Forest Advance)as(End&Parent&Last&LenA&SameA).
split;[exact End|].
split;[|split;[|split;[|split]]].
- intros prev Link.
assert(Link':memory ready top=panSem.Word prev).
{ rewrite KeepOcc,KeepChild.
- exact Link.
- change(top<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot in E;lia.
- intro E;apply(f_equal w2n)in E;rewrite Yq in E by lia;lia. }
apply YcJ;[discriminate|apply YcJ;[discriminate|exact(Parent prev Link')]].
- intros a In Off Slot Cursor' Occ'.
change(memory v a=memory s a).
rewrite Last by assumption;rewrite KeepOcc by exact Occ';apply KeepChild;exact Slot.
- change(memory v(slot_address branch slot)=panSem.Word child).
rewrite Last.
+rewrite KeepOcc;[exact Stored|intro E;apply(f_equal w2n)in E;rewrite ExactSlot,Yq in E by lia;lia].
+left;rewrite ExactSlot;lia.
+intros off Off E;apply(f_equal w2n)in E;rewrite ExactSlot,Yq in E by(pose proof(w2n_lt hp);destruct Off as[->|[->|[->| ->]]];lia).
destruct Off as[->|[->|[->| ->]]];lia.
+intro E;apply(f_equal w2n)in E;rewrite ExactSlot,Yq in E by lia;lia.
- intros S15;change(memory v(branch+n2w 16)%w=memory s(top+n2w 56)%w);rewrite(LenA S15).
rewrite KeepOcc,KeepChild;[reflexivity| |].
+change((top+n2w 56)%w<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot,Yq in E by lia;lia.
+intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
- intros Small;change(memory v(branch+n2w 16)%w=memory s(branch+n2w 16)%w).
assert(B16:w2n(branch+n2w 16)%w=w2n branch+16)by(apply Yq;pose proof(w2n_lt hp);lia).
rewrite(SameA Small).
+rewrite KeepOcc,KeepChild;[reflexivity| |].
*change((branch+n2w 16)%w<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot,B16 in E;lia.
*intro E;apply(f_equal w2n)in E;rewrite B16,Yq in E by lia;lia.
+intro E;apply(f_equal w2n)in E;rewrite B16,Yq in E by lia;lia.
Qed.
End Qam0.
Module Qam1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaX2 Qa0y Ql0 QaWt QaWc QaWu QaWb Q53 QgX Qar QaWd QAr Qr9 Qaa QQ QyY QU.
Open Scope N_scope.
Import Qam0 Qalt.
Theorem branch_state_extras {F}(s t:state 64 F) (hp fp sp top child db arr end_db:word 64)n lo hi slot rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s YeL(n2w 0) ->Ya s(strlit "result")child ->YfX live child ->witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->Ykp s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->separated_record_arrays(memory s)top(BranchFrame slot::rest)kinds live ->YCL s db arr n lo hi end_db ->YEj 0(w2n end_db)kinds live ->hi<=w2n hp ->w2n end_db<=w2n hp ->asm_extras s top(BranchFrame slot::rest)0 live kinds hi ->(forall n,live n ->n<>n2w 0) ->hi<=heapEnd ->evaluate(YaFL,s)=(None,t) ->exists parent frames mode,Ya t YbB parent/\Ya t YeL(n2w mode) /\ YaH t hp fp sp/\ witness_chain(memory t)(w2n sp)scratchEnd parent frames/\ Ykp t hp lo hi kinds live/\ active_witness_records t hp lo hi kinds live parent frames/\ separated_record_arrays(memory t)parent frames kinds live/\ YCL t db arr n lo hi end_db/\ ((mode=0/\exists node,Ya t(strlit "result")node/\YfX live node) \/ (mode=2/\exists j,frames=BranchFrame j::rest/\Ya t(strlit "slot")(n2w j))) /\ asm_extras t parent frames mode live kinds hi.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix Hi DatabaseEnd Asm NZ HiE Run.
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
destruct(Ydjq s t hp fp sp branch top child ds slot lo hi kinds live M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(pose proof(w2n_lt hp);lia)Branch Kind Live Low ltac:(lia)Forest Run)as(New&Parent&Keep&SlotW&L15&L14).
destruct(branch_step_extras s t hp sp top branch child saved slot rest live kinds hi(proj1 Forest)NZ Branch Kind HP HiE(proj1 Fields)Chain Br Link Asm Child Keep SlotW L15 L14)as(XT&Cells&BrT&LinkT).
pose proof Asm as(_&RecS&DupS&_).
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT&BrsEq).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ unfold slot_address;rewrite Yq by(pose proof(w2n_lt hp);destruct Fields;lia);lia. }
assert(OffsetRoom:forall off,Yco7 off ->off+8<=Yc6(kinds branch)).
{ intros off H;unfold Yco7 in H;rewrite Kind;cbn[Yc6].
destruct H as[->|[->|[->| ->]]];lia. }
assert(Writes:forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->Ycnh kinds live a).
{ intros a Fit Changed.
destruct(decide(a=slot_address branch slot))as[EqSlot|Other].
- exists branch,(32+slot*8);split;[exact Branch|split;[|exact EqSlot]].
destruct Fields as(Index&_);rewrite Kind;cbn[Yc6];lia.
- destruct(classical_dec(exists off,Yco7 off/\a=(branch+n2w off)%w))as[(off&Off&Equal)|Outside].
+exists branch,off;exact(conj Branch(conj(OffsetRoom off Off)Equal)).
+exfalso;apply Changed,Keep;[left;lia| |exact Other| |].
*intros off Off Eq;apply Outside;exists off;auto.
*intros ->;rewrite Yq in Fit by lia;lia.
*intros ->;rewrite Yq in Fit by lia;lia. }
assert(Scratch:forall a,active_witness_record_cell(memory s)top(BranchFrame slot::rest)a ->memory t a=memory s a).
{ intros a A.
destruct(Ycmv top(BranchFrame slot::rest) (memory s)(w2n sp)scratchEnd a Chain Ceiling A)as(Above&_).
apply Keep;[now right| | | |].
- intros off Off ->;rewrite Yq in Above by(pose proof(OffsetRoom off Off);rewrite Kind in*;cbn[Yc6]in*;lia).
pose proof(OffsetRoom off Off)as Room;rewrite Kind in Room;cbn[Yc6]in Room;lia.
- intros ->;rewrite ExactSlot in Above;destruct Fields as(I&_);lia.
- exact(Ycmw _ _ _ _ _ _ _ 32 Chain Ceiling A(or_introl eq_refl)).
- exact(Ycmw _ _ _ _ _ _ _ 40 Chain Ceiling A(or_intror(or_introl eq_refl))). }
destruct(Ycnj s t hp lo hi kinds live top(BranchFrame slot::rest)Record Sep(proj1 Forest)Writes Scratch)as(After&Separated).
assert(Database:YCL t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(Ycno s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node&off&In&Space&Eq).
exact(False_rect _(Ycmz 0(w2n end_db)(w2n hp)kinds live node a off(proj1 Forest)ltac:(pose proof(w2n_lt hp);lia)In Space Prefix ltac:(lia)Fit Eq)). }
destruct(YaFk s t hp fp sp scratchEnd branch top child slot rest 0 M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)as(parent&frames&mode&P&Md&End&Current&_&Cases).
pose proof(Parent saved Link)as Saved.
assert(ParentEq:parent=(if slot<? 15 then top else saved)).
{ unfold Ya in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
exists parent,frames,mode;split;[exact P|split;[exact Md|split;[exact End|split;[exact Current|split;[exact New|]]]]].
destruct Cases as[(Small&Slot& -> & ->)|(Last&Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in ParentEq;subst parent.
split;[exact(Ycmu _ _ _ _ _ _ _ _ slot(slot+1)After)|].
split;[exact Separated|split;[exact Database|split;[right;split;[reflexivity|exists(slot+1);auto]|]]].
split;[exact XT|split;[exact RecT|split;[|intro E;discriminate E]]].
change(NoDup(record_brs(memory t)top(BranchFrame slot::rest)));rewrite BrsEq;exact DupS.
- assert(LtFalse:(slot<? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in ParentEq;subst parent.
destruct After as(_&older&_&_&_&Stored&Tail).
assert(Link':memory t top=panSem.Word saved)by(rewrite Scratch;[exact Link|now left]).
rewrite Link' in Stored;injection Stored as Eq;subst older.
destruct Separated as(_&older&_&Stored&_&TailRanges).
rewrite Link' in Stored;injection Stored as Eq;subst older.
split;[exact Tail|split;[exact TailRanges|split;[exact Database|split;[left;split;[reflexivity|]|]]]].
+exists branch;split;[exact Result|now right].
+rewrite<-BrsEq in DupS;cbn[record_brs app]in DupS;rewrite BrT,LinkT in DupS;cbn[theWord]in DupS.
apply NoDup_cons_iff in DupS as(Out&DupT).
destruct RecT as(_&RT);rewrite LinkT in RT;cbn[theWord]in RT.
split;[exact XT|split;[exact RT|split;[exact DupT|]]].
intros _ r R;right;unfold Ya in R,Result;rewrite Result in R;injection R as<-;exact Out.
Qed.
End Qam1.
Module Qam2.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qa0z Q5o Ql0 QaWs QaWt QaWu QaWc QaWb Q53 Q7F QgX Qar Qad QaWd QAr Qr9 QaC Qbg QaZ QU QQ.
Import finite_map.
Import panSem.
Import QaWy QaX3 QgX Qar Qad Q7F QaWd QaWt QaWc QaWu QaWb QAr Qr9 QaWq QaC QU QaN QQ QaWv Qalf Qalt Qam1 Qalz QaSw Q53 QFs Qa0z QaWs Qaa QyY Qsr QafN.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition resume_dispatch:prog 64:=match YaFl with Dec _ _ _(Seq _ p)=>p|_=>Skip end.
Local Lemma resume_dispatch_shape:resume_dispatch=If(Cmp asm.Equal(panLang.Load One(increment YbB(n2w 8))) (Const(n2w 1)))YaFv YaFL.
Proof. reflexivity. Qed.
Theorem hash_entry_extras {F}(s t:state 64 F) (hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s YeL(n2w 0) ->Ya s(strlit "result")child ->YfX live child ->witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->Ykp s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(frame::rest) ->separated_record_arrays(memory s)top(frame::rest)kinds live ->YCL s db arr n lo hi end_db ->YEj 0(w2n end_db)kinds live ->evaluate(snd YhK,s)=(None,t) ->exists entry last,evaluate(Ycnq frame,entry)=(None,last) /\t=YcX s last(strlit "hash") /\ mapped entry/\YaH entry hp fp sp/\ witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest) /\ Ykp entry hp lo hi kinds live/\ active_witness_records entry hp lo hi kinds live top(frame::rest) /\ separated_record_arrays(memory entry)top(frame::rest)kinds live/\ YCL entry db arr n lo hi end_db/\ (forall key w,key<>strlit "hash" ->Ya s key w ->Ya entry key w) /\ (forall a,memory entry a<>memory s a ->exists node,live node/\a=(node+n2w 24)%w) /\ Ywx s entry(w2n sp).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Records Separated Db Disjoint Run.
rewrite(YaFn s top Mode Top(proj1 Chain))in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(hash&last&_&Body& ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya5 _ _ _ _ Body)as(entry&Store&Dispatch).
assert(S:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w Ne W;unfold start;apply Yat;[congruence|exact W]. }
destruct(Ycng start entry hp child lo hi kinds live Forest Live(S(strlit "result")child ltac:(discriminate)Child)Store)as(New&G&L&Writes).
assert(HeadBound:w2n child+32<=w2n sp).
{ destruct Order as(Base&Heap&Fp&Sp&_).
change(2701131776<=w2n hp)in Base.
pose proof(Ycnl kinds live hp child ltac:(lia)(proj1 Forest)Live);lia. }
destruct(YaFo start entry child sp(S(strlit "result")child ltac:(discriminate)Child)HeadBound Store)as(_&_&Above).
assert(Locs:forall key w,key<>strlit "hash" ->Ya s key w ->Ya entry key w).
{ intros key w Ne W;unfold Ya;rewrite L;exact(S key w Ne W). }
assert(T:Ya entry YbB top)by exact(Locs YbB top ltac:(discriminate)Top).
assert(Limit:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Ch:witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest)).
{ apply(YGZ _(memory s)_(w2n sp));try assumption;try lia.
intros a(Low&_);apply Above,Low. }
assert(NewWrites:forall a,memory entry a<>memory s a ->Ycnh kinds live a).
{ intros a Changed;destruct(Writes a Changed)as(node&In&At).
exists node,24;split;[exact In|split;[|exact At]].
destruct(kinds node);cbn[Yc6];lia. }
destruct(Ycnj s entry hp lo hi kinds live top(frame::rest)Records Separated(proj1 Forest)(fun a _=>NewWrites a))as(NewRecords&NewSeparated).
{ intros a A;apply Above.
pose proof(Ycmv top(frame::rest)(memory s)(w2n sp)scratchEnd a Chain Limit A);lia. }
assert(FinalDb:YCL entry db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dom&_&Endian&_).
exact(Ycnp s entry db arr n lo hi end_db(w2n hp)kinds live Db(proj1 Forest)ltac:(pose proof(w2n_lt hp);lia)Disjoint Dom Endian NewWrites). }
assert(Arm:evaluate(Ycnq frame,entry)=(None,last)).
{ change(evaluate(resume_dispatch,entry)=(None,last))in Dispatch.
rewrite resume_dispatch_shape in Dispatch.
destruct Ch as(_&_&_&Fields&_).
destruct frame;[eapply YaFx|eapply YaFp]; [exact T|exact Fields|exact Dispatch|exact T|exact(proj1(proj2 Fields))|exact Dispatch]. }
exists entry,last;split;[exact Arm|split;[reflexivity|]].
split;[exact(YI _ _ _ _ Store M)|split;[unfold YaH;rewrite G;exact Arena|]].
exact(conj Ch(conj New(conj NewRecords(conj NewSeparated(conj FinalDb(conj Locs(conj Writes Above))))))).
Qed.
Lemma extras_hash_writes {F}(s e:state 64 F)(hp:word 64)live kinds:YjO(w2n hp)live kinds ->decoded_extras s live kinds -> (forall a,memory e a<>memory s a ->exists node,live node/\a=(node+n2w 24)%w) ->decoded_extras e live kinds.
Proof.
intros Blocks(Cache&Edges)W;pose proof(w2n_lt hp)as HpL.
assert(Keep:forall n o,live n ->o+8<=Yc6(kinds n) ->o<>24 ->memory e(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit O;destruct(decide(memory e(n+n2w o)%w=memory s(n+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
destruct(W _ Ch)as(m&Im&Eq);destruct(decide(n=m))as[->|Ne].
- pose proof(proj1 Blocks m Im);pose proof(YkQ(kinds m));apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- exact(block_words_differ hp n m live kinds o 24 Blocks In Im Ne Fit ltac:(pose proof(YkQ(kinds m));lia)Eq). }
split.
- intros n In;destruct(Cache n In)as(Al&Dom&Len);split;[exact Al|split;[exact Dom|]].
rewrite Keep by(first[exact In|pose proof(YkQ(kinds n));lia|lia]);exact Len.
- intros n In;pose proof(Edges n In)as E;destruct(kinds n)eqn:K;try exact E.
+rewrite Keep by(first[exact In|rewrite K;cbn[Yc6];lia|lia]);exact E.
+intros j J;unfold Ylm,slot_address;rewrite Keep by(first[exact In|rewrite K;cbn[Yc6];lia|lia]);exact(E j J).
Qed.
Lemma asm_transfer {F}(s t:state 64 F)top frames mode live kinds hi:asm_extras s top frames mode live kinds hi ->memory t=memory s ->(mode=0 ->forall r,Ya t(strlit "result")r ->Ya s(strlit "result")r) ->asm_extras t top frames mode live kinds hi.
Proof.
intros(X&R&D&Res)Mem H;unfold asm_extras,decoded_extras,witness_edges,Ylm in*;rewrite Mem.
split;[exact X|split;[exact R|split;[exact D|]]].
intros Z r Rt;exact(Res Z r(H Z r Rt)).
Qed.
Theorem resume_iteration_extras {F}(s t:state 64 F) (hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s YeL(n2w 0) ->Ya s(strlit "result")child ->YfX live child ->Ya s(strlit "db")db ->Ya s go_key(n2w 1) ->witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->Ykp s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(frame::rest) ->separated_record_arrays(memory s)top(frame::rest)kinds live ->YCL s db arr n lo hi end_db ->YEj 0(w2n end_db)kinds live ->hi<=w2n hp ->w2n end_db<=w2n hp ->asm_extras s top(frame::rest)0 live kinds hi ->(forall n,live n ->n<>n2w 0) ->hi<=heapEnd ->evaluate(snd YhK,s)=(None,t) ->exists next parent frames mode ks more,w2n hp<=w2n next/\YaH t next fp sp/\YbD next fp sp/\ Ya t YbB parent/\Ya t YeL(n2w mode) /\ Ya t(strlit "db")db/\Ya t go_key(n2w 1) /\ witness_chain(memory t)(w2n sp)scratchEnd parent frames/\ Ykp t next lo hi ks more/\ active_witness_records t next lo hi ks more parent frames/\ separated_record_arrays(memory t)parent frames ks more/\ YCL t db arr n lo hi end_db/\ YEj 0(w2n end_db)ks more/\ ((mode=0/\exists node,Ya t(strlit "result")node/\YfX more node) \/ (mode=2/\exists f tail,frames=f::tail/\Ya t(strlit "slot")(n2w(YcnU f)))) /\ asm_extras t parent frames mode more ks hi.
Proof.
intros M Arena Order Top Mode Child Live Db Go Chain Forest Records Separated Owned Prefix Hi End Asm NZ HiE Run.
pose proof Chain as ChainC.
destruct(hash_entry_extras s t hp fp sp top child db arr end_db n lo hi frame rest kinds live M Arena Order Top Mode Child Live Chain Forest Records Separated Owned Prefix Run)as(entry&last&Arm&Exit&Map&Ptrs&Ch&Trees&Records' &Sep&Owned' &Locals&WritesE&AboveE).
assert(AsmE:asm_extras entry top(frame::rest)0 live kinds hi).
{ destruct Asm as(XS&RecS&DupS&ResS).
pose proof(chain_cells_from_frame(memory s)(memory entry)(w2n sp)top(frame::rest)ChainC(fun a A _ _ _=>AboveE a A))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecE&BrsE).
split;[exact(extras_hash_writes s entry hp live kinds(proj1 Forest)XS WritesE)|split;[exact RecE|split;[rewrite BrsE;exact DupS|]]].
intros _ r R;pose proof(Locals(strlit "result")child ltac:(discriminate)Child)as CE.
unfold Ya in R,CE;rewrite CE in R;injection R as<-;rewrite BrsE;exact(ResS eq_refl child Child). }
assert(Final:forall name w,name<>strlit "hash" ->Ya last name w ->Ya t name w).
{ intros name w Ne W;rewrite Exit;apply YcJ;[congruence|exact W]. }
assert(RecordLeave:forall heap ks more parent frames,active_witness_records last heap lo hi ks more parent frames ->active_witness_records t heap lo hi ks more parent frames).
{ intros heap ks more parent frames Recorded.
apply(Ycmt last t heap heap lo hi ks more ks more parent frames Recorded); [reflexivity|intros node In;auto|intros a _;rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(DatabaseLeave:YCL last db arr n lo hi end_db ->YCL t db arr n lo hi end_db).
{ intros H;apply(Ycno last t db arr n lo hi end_db H); [rewrite Exit;reflexivity|rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
rewrite(YaFn s top Mode Top(proj1 Chain))in Run.
assert(Db':Ya t(strlit "db")db).
{ unfold Ya;rewrite(QaN.Ybg(strlit "db")YaFl eq_refl s t None Run Logic.I).
exact Db. }
assert(Go':Ya t go_key(n2w 1)).
{ unfold Ya;rewrite(QaN.Ybg go_key YaFl eq_refl s t None Run Logic.I).
exact Go. }
assert(T:Ya entry YbB top)by exact(Locals YbB top ltac:(discriminate)Top).
assert(Md:Ya entry YeL(n2w 0))by exact(Locals YeL(n2w 0)ltac:(discriminate)Mode).
assert(R:Ya entry(strlit "result")child)by exact(Locals(strlit "result")child ltac:(discriminate)Child).
destruct frame as[|slot].
- destruct(ext_state_extras entry last hp fp sp top child db arr end_db n lo hi rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix End AsmE HiE Arm)as(parent&Rise&A&O&P&Mode' &Result&C&New&Active&S&Database&Disjoint&XL).
exists(Yac hp(n2w 56)),parent,rest,0,(Ygy kinds hp extension_block),(fun node=>live node \/node=hp).
split;[exact Rise|split;[rewrite Exit;exact A|split;[exact O|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Disjoint|]]].
split;[left;split;[reflexivity|exists hp;split;[apply Final;[discriminate|exact Result]|right;right;reflexivity]]|].
apply(asm_transfer last t parent rest 0 _ _ hi XL);[rewrite Exit;reflexivity|].
intros _ r Rt;pose proof(Final(strlit "result")hp ltac:(discriminate)Result)as Ht;unfold Ya in Rt,Ht;rewrite Ht in Rt;injection Rt as<-;exact Result.
- destruct(branch_state_extras entry last hp fp sp top child db arr end_db n lo hi slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix Hi End AsmE NZ HiE Arm)as(parent&frames&mode&P&Mode' &A&C&New&Active&S&Database&Cases&XB).
exists hp,parent,frames,mode,kinds,live.
split;[reflexivity|split;[rewrite Exit;exact A|split;[exact Order|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Prefix|]]].
destruct Cases as[(-> &node&Node&In)|(-> &j&Frames&Slot)].
+split;[left;split;[reflexivity|exists node;split;[apply Final;[discriminate|exact Node]|exact In]]|].
apply(asm_transfer last t parent frames 0 _ _ hi XB);[rewrite Exit;reflexivity|].
intros _ r Rt;pose proof(Final(strlit "result")node ltac:(discriminate)Node)as Ht;unfold Ya in Rt,Ht;rewrite Ht in Rt;injection Rt as<-;exact Node.
+split;[right;split;[reflexivity|exists(BranchFrame j),rest;split;[exact Frames|apply Final;[discriminate|exact Slot]]]|].
apply(asm_transfer last t parent frames 2 _ _ hi XB);[rewrite Exit;reflexivity|intro E;discriminate E].
Qed.
End Qam2.
Module Qam3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q53 Qaa QWU Q61 Q84 QAr.
Open Scope N_scope.
  Lemma Ydjr(key len:word 64)lo a:lo mod 8=0 ->lo<=w2n key ->w2n key+w2n len<dimword 64 ->YNd key(w2n len)a ->lo<=w2n a.
Proof.
intros Al Lo Fit(i&I& ->).
unfold byte_align;rewrite w2n_align;change(lo<=w2n(key+n2w i)%w/8*8).
rewrite Yq by lia.
pose proof(N.div_mod lo 8 ltac:(discriminate)).
assert(lo/8<=(w2n key+i)/8)by(apply N.Div0.div_le_mono;lia).
nia.
Qed.
Lemma Ydjs {F}(s t:state 64 F)(hp:word 64)lo(live:word 64->Prop)(kinds ks:word 64->trie_block_kind):Yx5 s lo live kinds ->YjO(w2n hp)live kinds ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall n,live n ->ks n=kinds n) ->forall n,live n ->Yu4(ks n) ->forall key len,memory t(n+n2w 32)%w=Word key ->memory t(n+n2w 40)%w=Word len ->forall a,YNd key(w2n len)a ->lo<=w2n a.
Proof.
intros Above Blocks Old Same n In Pb key len K L.
rewrite Same in Pb by exact In.
pose proof(proj1 Blocks n In)as Fit;pose proof(w2n_lt hp)as HpL.
assert(Big:56<=Yc6(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
assert(O32:w2n(n+n2w 32)%w=w2n n+32)by(apply Yq;lia).
assert(O40:w2n(n+n2w 40)%w=w2n n+40)by(apply Yq;lia).
rewrite Old in K by lia;rewrite Old in L by lia.
exact(Above n In Pb key len K L).
Qed.
Fixpoint record_above {F}(s:state 64 F)(top:word 64)(frames:list witness_frame)(lo:N):Prop:=match frames with[]=>True|f::rest=> (f=ExtensionFrame ->forall key len,memory s(top+n2w 64)%w=panSem.Word key ->memory s(top+n2w 72)%w=panSem.Word len ->forall a,YNd key(w2n len)a ->lo<=w2n a) /\ record_above s(theWord(memory s top))rest lo end.
Lemma Ydjt {F}(s t:state 64 F)lo top frames bound:witness_chain(memory s)lo scratchEnd top frames ->record_above s top frames bound -> (forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->record_above t top frames bound.
Proof.
revert top lo;induction frames as[|f rest IH];intros top lo Ch RA Keep;[exact Logic.I|].
destruct Ch as(_&Lo&Hi&_&prev&Link&Tail);destruct RA as(Head&RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_above];split.
- intros E key len K L;rewrite KO in K,L by lia;exact(Head E key len K L).
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.
Lemma Ydju {F}(s:state 64 F)b1 b2(live:word 64->Prop)kinds:b1<=b2 ->Yx5 s b2 live kinds ->Yx5 s b1 live kinds.
Proof. intros Le Ab n In Pb key len K L a A;pose proof(Ab n In Pb key len K L a A);lia. Qed.
End Qam3.
Module Qam4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q5o Q53 QgX Qar Qad QaWd QaWw QZH Qaa QT QU QQ QAr Qr9 QaQ QyY QaZ QaC Qbg Qa72.
Import Parameters.
Import Q5o Qa1D QaWc QaWb Qaa QQ QyY QU QaWx QaWy Qalf Qalt QaSw Qaly QZs QIh Q84 Qalw QEV Qa78 Qalz QFA QlV QAT QaX2 Qa0y Ql0 Qam1 Qam0 Qam3 QWU Q61.
Open Scope N_scope.
Local Opaque evaluate.
  Fixpoint record_paths {F}(s:state 64 F)(top:word 64)(frames:list witness_frame)(floor:N)(live:word 64->Prop)kinds:Prop:=match frames with[]=>True|f::rest=> (f=ExtensionFrame ->exists key len,memory s(top+n2w 64)%w=panSem.Word key/\memory s(top+n2w 72)%w=panSem.Word len/\ (len=n2w 0 \/YzV s key len floor) /\YiR(YNd key(w2n len))(YxJ live kinds)) /\ record_paths s(theWord(memory s top))rest floor live kinds end.
Lemma Ydjv {F}(s t:state 64 F)(hp next key len:word 64)live kinds more ks:aligned 3 hp ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) -> (len=n2w 0 \/YzV s key len(w2n hp)) ->YiR(YNd key(w2n len))(YxJ live kinds) -> (len=n2w 0 \/YzV t key len(w2n next)) /\YiR(YNd key(w2n len))(YxJ more ks).
Proof.
intros Al Grow D Be Old Fresh Same Sl Dj;pose proof(w2n_lt hp)as HL;split.
- destruct Sl as[Z|(Kf&Pre)];[now left|right].
split;[lia|].
apply(Ydjk s t key(w2n len)hp D Be Old Kf Al);[pose proof(w2n_lt len);lia|lia|exact Pre].
- intros x Cx(m&Im&Lo&Hi).
destruct(Fresh m Im)as[Om|Nm].
+apply(Dj x Cx);exists m;split;[exact Om|rewrite<-(Same m Om);lia].
+destruct Cx as(i&I& ->).
destruct Sl as[Z|(Kf&_)];[subst len;change(w2n(n2w 0:word 64))with 0 in I;lia|].
rewrite YdPw in Lo.
assert(Pk:w2n(key+n2w i)%w=w2n key+i)by(apply Yq;pose proof(w2n_lt len);lia).
rewrite Pk in Lo;pose proof(N.mul_div_le(w2n key+i)8 ltac:(discriminate));lia.
Qed.
Lemma Ydjw {F}(s t:state 64 F)(hp next:word 64)lo top frames live kinds more ks:witness_chain(memory s)lo scratchEnd top frames ->record_paths s top frames(w2n hp)live kinds ->aligned 3 hp ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) -> (forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->record_paths t top frames(w2n next)more ks.
Proof.
intros Ch RP Al Grow D Be Old Fresh Same Keep.
revert top lo Ch RP Keep;induction frames as[|f rest IH];intros top lo Ch RP Keep;[exact Logic.I|].
destruct Ch as(_&Lo&Hi&_&prev&Link&Tail);destruct RP as(Head&RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_paths];split.
- intros E;destruct(Head E)as(key&len&P&L&Sl&Dj).
destruct(Ydjv s t hp next key len live kinds more ks Al Grow D Be Old Fresh Same Sl Dj)as(Sl' &Dj').
exists key,len;split;[rewrite KO;[exact P|lia..]|split;[rewrite KO;[exact L|lia..]|split;[exact Sl'|exact Dj']]].
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.
  Theorem Ydjx {F}(s t:state 64 F)hp fp sp top child lo hi kinds live key len:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s(strlit "result")child ->YfX live child ->Ykp s hp lo hi kinds live ->memory s(top+n2w 64)%w=panSem.Word key ->memory s(top+n2w 72)%w=panSem.Word len ->evaluate(YaFv,s)=(None,t) ->memory t(hp+n2w 32)%w=panSem.Word key/\memory t(hp+n2w 40)%w=panSem.Word len.
Proof.
intros M Arena Order Top Child Live Forest K64 K72 Run.
destruct(Ya5 _ _ _ _ Run)as(u&Guard&Rest).
pose proof(YIy _ _ s u(proj1 M)Guard)as ->.
destruct(Yd3 _ _ _ _ _ _ Rest)as(ck&z&_&Tail& ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(Ya5 _ _ _ _ Tail)as(v&Check&Build).
pose proof(YIy _ _ start v(proj1 M)Check)as ->.
destruct(Yhn _ _ _ _ _ _ _ Build)as(args&pc&ls&rt&value&alloc&y&A&L&Call&Finish& ->).
assert(R:Ya start(strlit "result")child).
{ unfold start;exact(Yat s(strlit "ck")ck(strlit "result")child ltac:(discriminate)Child). }
assert(TS:Ya start YbB top).
{ unfold start;exact(Yat s(strlit "ck")ck YbB top ltac:(discriminate)Top). }
change(extra.OPT_MMAP(eval start) [panLang.Load One(increment YbB(n2w 64));panLang.Load One(increment YbB(n2w 72));Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment YbB(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment YbB(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(Y0j start(increment YbB(n2w 64))(top+n2w 64)%w _(Ybj start YbB top(n2w 64)TS)P)as(nib& -> &Pn).
destruct(Y0j start(increment YbB(n2w 72))(top+n2w 72)%w _(Ybj start YbB top(n2w 72)TS)Q)as(nl& -> &Qn).
change(memory s(top+n2w 64)%w=panSem.Word nib)in Pn;change(memory s(top+n2w 72)%w=panSem.Word nl)in Qn.
rewrite K64 in Pn;injection Pn as<-;rewrite K72 in Qn;injection Qn as<-.
cbn[eval option.OPTION_BIND]in A;rewrite R in A;injection A as<-.
change(lookup_code(code s) (strlit "node_new_ext")[ValWord key;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 M),YaFs in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(callee:=set_locals _(dec_clock start))in Call.
assert(Nib:Ya callee(strlit "nib")key).
{ change(FLOOKUP(FEMPTY|+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len) |+ (strlit "child",ValWord child))(strlit "nib")=Some(ValWord key)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:Ya callee(strlit "nlen")len).
{ change(FLOOKUP(FEMPTY|+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len) |+ (strlit "child",ValWord child))(strlit "nlen")=Some(ValWord len)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Ch:Ya callee(strlit "child")child).
{ change(FLOOKUP(FEMPTY|+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len) |+ (strlit "child",ValWord child))(strlit "child")=Some(ValWord child)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Ycnt callee alloc hp fp sp key len child value lo hi kinds live M Arena Order Nib Len Ch Live Forest Call)as((-> &Room&Lim&_&Keep) &Allocated).
destruct(Yb7t callee alloc key len child(ValWord hp)(proj1 M)Nib Len Ch Call)as(q&Eq&_&F32&F40&_).
injection Eq as<-.
set(entry:=set_var(strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:Ya entry(strlit "ex")hp)by apply YaS.
assert(T:Ya entry YbB top).
{ unfold entry,start,Ya,YbB;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(Ycns entry y(strlit "ex") (Yac hp(n2w 56))hp top lo hi(Ygy kinds hp extension_block)(fun n=>live n \/n=hp)Ex T(or_intror eq_refl)Allocated Finish)as(_&_&Bound).
pose proof(w2n_lt(Yac hp(n2w 56))).
change(memory y(hp+n2w 32)%w=panSem.Word key/\memory y(hp+n2w 40)%w=panSem.Word len).
split;rewrite Bound;first[exact F32|exact F40|intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia].
Qed.
  Theorem Ydjy {F}(s t:state 64 F)(hp fp sp top child:word 64)lo hi rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s(strlit "result")child ->YfX live child ->witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->Ykp s hp lo hi kinds live ->Yxa s(w2n hp)live kinds ->record_paths s top(ExtensionFrame::rest)(w2n hp)live kinds ->evaluate(YaFv,s)=(None,t) ->let next:=Yac hp(n2w 56)in let ks:=Ygy kinds hp extension_block in let more:=fun node=>live node \/node=hp in Yxa t(w2n next)more ks/\record_paths t(theWord(memory s top))rest(w2n next)more ks/\ (forall L,Yx5 s L live kinds ->record_above s top(ExtensionFrame::rest)L ->Yx5 t L more ks/\record_above t(theWord(memory s top))rest L).
Proof.
intros M Arena Order Top Child Live Chain Forest Paths Recs Run next ks more.
pose proof Order as(HBase&_&_&_&_&HAl&_).
destruct(ext_resume_cells s t hp fp sp top child lo hi kinds live M Arena Order Top Child Live Forest Run)as(New&Kept&_&_).
pose proof Chain as(_&Low&High&_&saved&Link&Tail).
destruct(YaHd s t hp fp sp top saved M Arena Order Top Link Low Run)as(_&Above).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
destruct Recs as(Head&RecRest);destruct(Head eq_refl)as(key&len&K64&K72&Sl&Dj).
destruct(Ydjx s t hp fp sp top child lo hi kinds live key len M Arena Order Top Child Live Forest K64 K72 Run)as(N32&N40).
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,Ygy;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[Yc6]in Fit;lia. }
assert(Rise:w2n hp<=w2n next)by(pose proof(proj1(proj1 New)hp(or_intror eq_refl));unfold next;lia).
assert(Fresh:forall n,more n ->live n \/w2n hp<=w2n n)by(intros n[In| ->];[now left|right;lia]).
split;[|split].
- intros n[In| ->]Pb.
+exact(Ydjm s t hp next live kinds more ks Paths(proj1 Forest)HAl Rise Dom Endian Kept Fresh OldKinds n In Pb).
+destruct(Ydjv s t hp next key len live kinds more ks HAl Rise Dom Endian Kept Fresh OldKinds Sl Dj)as(Sl' &Dj').
exists key,len;split;[exact N32|split;[exact N40|split;[exact Sl'|exact Dj']]].
- rewrite Link;cbn[theWord];rewrite Link in RecRest;cbn[theWord]in RecRest.
apply(Ydjw s t hp next(w2n top+88)saved rest live kinds more ks Tail RecRest HAl Rise Dom Endian Kept Fresh OldKinds).
intros a A _ _ _;apply Above;lia.
- intros L Ab RA;destruct RA as(RH&RR);split.
+intros n[In| ->]Pb kx lx Kx Lx ax Ax.
*exact(Ydjs s t hp L live kinds ks Ab(proj1 Forest)Kept OldKinds n In Pb kx lx Kx Lx ax Ax).
*rewrite N32 in Kx;injection Kx as<-;rewrite N40 in Lx;injection Lx as<-;exact(RH eq_refl key len K64 K72 ax Ax).
+rewrite Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
exact(Ydjt s t(w2n top+88)saved rest L Tail RR(fun a A _ _ _=>ltac:(apply Above;lia))).
Qed.
  Lemma Ydjz {F}(s t:state 64 F)(key len:word 64)floor live kinds:floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s -> (forall a,memory t a<>memory s a ->YxJ live kinds a \/floor<=w2n a) -> (len=n2w 0 \/YzV s key len floor) ->YiR(YNd key(w2n len))(YxJ live kinds) ->len=n2w 0 \/YzV t key len floor.
Proof.
intros Cap D Be W[Z|(Fit&Bytes)]Dj;[now left|right].
set(writes:=fun a=>memory t a<>memory s a).
assert(Within:Ywz writes(memory s)(memory t)).
{ intros a Na;destruct(decide(memory t a=memory s a))as[E|E];[exact E|exfalso;exact(Na E)]. }
assert(Sep:YiR(YNd key(w2n len))writes).
{ intros a C Wa;destruct(W a Wa)as[L|Hi];[exact(Dj a C L)|pose proof(YcFw key len floor a Fit Cap C);lia]. }
pose proof(Y7K(YcFu(memaddrs s)(be s)key(w2n len))writes(memory s)(memory t)Within Sep Bytes)as Framed.
split;[exact Fit|].
intros i In;destruct(Framed i In)as(w&Word&Small);exists w;split;[unfold Yio;rewrite D,Be;exact Word|exact Small].
Qed.
Lemma Ydk0 {F}(s t:state 64 F)floor live kinds:floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s -> (forall a,memory t a<>memory s a ->YxJ live kinds a \/floor<=w2n a) -> (forall n,live n ->Yu4(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w/\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w) ->Yxa s floor live kinds ->Yxa t floor live kinds.
Proof.
intros Cap D Be W H Sep n In Pb;destruct(Sep n In Pb)as(key&len&P&L&Sl&Dj);destruct(H n In Pb)as(H32&H40).
exists key,len;rewrite H32,H40;split;[exact P|split;[exact L|split;[exact(Ydjz s t key len floor live kinds Cap D Be W Sl Dj)|exact Dj]]].
Qed.
Lemma Ydk1 {F}(s t:state 64 F)lo top frames floor live kinds:witness_chain(memory s)lo scratchEnd top frames ->floor<dimword 64 ->record_paths s top frames floor live kinds ->memaddrs t=memaddrs s ->be t=be s -> (forall a,memory t a<>memory s a ->YxJ live kinds a \/floor<=w2n a) -> (forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->record_paths t top frames floor live kinds.
Proof.
intros Ch Cap RP D Be W Keep.
revert top lo Ch RP Keep;induction frames as[|f rest IH];intros top lo Ch RP Keep;[exact Logic.I|].
destruct Ch as(_&Lo&Hi&_&prev&Link&Tail);destruct RP as(Head&RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_paths];split.
- intros E;destruct(Head E)as(key&len&P&L&Sl&Dj).
exists key,len;split;[rewrite KO;[exact P|lia..]|split;[rewrite KO;[exact L|lia..]|split;[exact(Ydjz s t key len floor live kinds Cap D Be W Sl Dj)|exact Dj]]].
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.
  Lemma Ydk2 {F}(s e:state 64 F)(hp:word 64)live kinds:YjO(w2n hp)live kinds -> (forall a,memory e a<>memory s a ->exists node,live node/\a=(node+n2w 24)%w) -> (forall a,memory e a<>memory s a ->YxJ live kinds a \/w2n hp<=w2n a) /\ (forall n,live n ->Yu4(kinds n) ->memory e(n+n2w 32)%w=memory s(n+n2w 32)%w/\memory e(n+n2w 40)%w=memory s(n+n2w 40)%w).
Proof.
intros Blocks W;pose proof(w2n_lt hp)as HpL;split.
- intros a Ch;destruct(W a Ch)as(m&Im& ->);left;exists m;split;[exact Im|].
pose proof(proj1 Blocks m Im);pose proof(YkQ(kinds m));rewrite Yq by lia;lia.
- assert(Keep:forall n o,live n ->o+8<=Yc6(kinds n) ->o<>24 ->memory e(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit O;destruct(decide(memory e(n+n2w o)%w=memory s(n+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
destruct(W _ Ch)as(m&Im&Eq);destruct(decide(n=m))as[->|Ne].
+pose proof(proj1 Blocks m Im);pose proof(YkQ(kinds m));apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
+exact(block_words_differ hp n m live kinds o 24 Blocks In Im Ne Fit ltac:(pose proof(YkQ(kinds m));lia)Eq). }
intros n In Pb;assert(R:48<=Yc6(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Keep;first[exact In|lia].
Qed.
Local Lemma Ydk3 m lo lo' hi top fs fs':witness_chain m lo hi top fs ->witness_chain m lo' hi top fs' ->fs=fs'.
Proof.
revert top lo lo' fs';induction fs as[|f rest IH];intros top lo lo' fs' A B;destruct fs' as[|g more].
- reflexivity.
- destruct B as(NZ&_);cbn in A;contradiction.
- destruct A as(NZ&_);cbn in B;contradiction.
- destruct A as(_&_&_&Ff&prev&L&Ta);destruct B as(_&_&_&Fg&prev' &L' &Tb).
rewrite L in L';injection L' as<-.
assert(f=g)as ->.
{ destruct f as[|i],g as[|j];cbn in Ff,Fg.
- reflexivity.
- destruct Fg as(_&T2&_);rewrite Ff in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(_&T2&_);rewrite Fg in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(Ii&_&Ci);destruct Fg as(Ij&_&Cj);rewrite Ci in Cj;injection Cj as Cj.
change(dimword 64)with 18446744073709551616 in Cj.
rewrite !N.mod_small in Cj by lia;subst;reflexivity. }
f_equal;exact(IH prev _ _ more Ta Tb).
Qed.
  Theorem Ydk4 {F}(s t:state 64 F)(hp fp sp top child:word 64)lo hi slot rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s YeL(n2w 0) ->Ya s(strlit "result")child ->YfX live child ->witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->Ykp s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->separated_record_arrays(memory s)top(BranchFrame slot::rest)kinds live ->hi<=w2n hp ->Yxa s(w2n hp)live kinds ->record_paths s top(BranchFrame slot::rest)(w2n hp)live kinds ->evaluate(YaFL,s)=(None,t) ->Yxa t(w2n hp)live kinds/\ (forall L,Yx5 s L live kinds ->Yx5 t L live kinds) /\ (forall parent frames,Ya t YbB parent ->witness_chain(memory t)(w2n sp)scratchEnd parent frames ->record_paths t parent frames(w2n hp)live kinds/\ forall L,record_above s top(BranchFrame slot::rest)L ->record_above t parent frames L).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Hi Paths RecP Run.
pose proof Record as(ds&saved&Extent&Desc& (branch&Branch&Kind&Br) &Link&Older).
pose proof Desc as(Ds&_).
pose proof Sep as(ds' &saved' &D&L&Ranges&OlderRanges).
rewrite Ds in D;injection D as Eq;subst ds'.
rewrite Link in L;injection L as Eq;subst saved'.
pose proof Chain as(_&Low&High&Fields&_).
pose proof Fields as(Index&_).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(HP:w2n hp<=w2n sp)by(destruct Order as(_&Heap&Fp&Sp&_);lia).
pose proof(w2n_lt hp)as HpL.
destruct(Ydjq s t hp fp sp branch top child ds slot lo hi kinds live M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(lia)Branch Kind Live Low ltac:(lia)Forest Run)as(_&Parent&Keep&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
pose proof(proj1(proj1 Forest)branch Branch)as BFit;rewrite Kind in BFit;cbn[Yc6]in BFit.
assert(Bo:forall o,o<176 ->w2n(branch+n2w o)%w=w2n branch+o)by(intros o O;apply Yq;lia).
assert(To:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply Yq;change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia).
assert(Sl:w2n(slot_address branch slot)=w2n branch+32+slot*8)by(unfold slot_address;rewrite Bo by lia;lia).
assert(Ex:forall a,memory t a<>memory s a ->YxJ live kinds a \/w2n hp<=w2n a).
{ intros a Ch;destruct(N.lt_ge_cases(w2n a)(w2n hp))as[Lt|Ge];[|now right].
destruct(decide(a=slot_address branch slot))as[->|Ns].
- left;exists branch;split;[exact Branch|rewrite Kind,Sl;cbn[Yc6];lia].
- destruct(classical_dec(exists off,Yco7 off/\a=(branch+n2w off)%w))as[(off&Off& ->)|Out].
+left;exists branch;split;[exact Branch|].
rewrite Kind;cbn[Yc6];rewrite Bo by(destruct Off as[->|[->|[->| ->]]];lia).
destruct Off as[->|[->|[->| ->]]];lia.
+exfalso;apply Ch,Keep;[left;exact Lt|intros off Off E;apply Out;exists off;auto|exact Ns| |];intros ->;rewrite To in Lt by lia;lia. }
assert(Other:forall n o,live n ->n<>branch ->o+8<=Yc6(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Ne Fit;pose proof(proj1(proj1 Forest)n In)as NF.
assert(A:w2n(n+n2w o)%w=w2n n+o)by(apply Yq;lia).
apply Keep;[left;lia| |exact(block_words_differ hp n branch live kinds o(32+slot*8)(proj1 Forest)In Branch Ne Fit ltac:(rewrite Kind;cbn[Yc6];lia))| |].
- intros off Off;apply(block_words_differ hp n branch live kinds o off(proj1 Forest)In Branch Ne Fit).
rewrite Kind;cbn[Yc6];destruct Off as[->|[->|[->| ->]]];lia.
- intro E;apply(f_equal w2n)in E;rewrite A,To in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite A,To in E by lia;lia. }
assert(Hd:forall n,live n ->Yu4(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w/\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w).
{ intros n In Pb;assert(Ne:n<>branch)by(intros ->;rewrite Kind in Pb;destruct Pb as[E|E];discriminate E).
assert(R:48<=Yc6(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Other;first[exact In|exact Ne|lia]. }
split;[exact(Ydk0 s t(w2n hp)live kinds HpL Dom Endian Ex Hd Paths)|].
split;[intros L Ab n In Pb kx lx Kx Lx ax Ax;rewrite(proj1(Hd n In Pb))in Kx;rewrite(proj2(Hd n In Pb))in Lx;exact(Ab n In Pb kx lx Kx Lx ax Ax)|].
assert(KeepR:forall a,w2n sp<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a).
{ intros a A N32 N40 _;apply Keep;[right;exact A| |intros ->;rewrite Sl in A;lia|exact N32|exact N40].
intros off Off ->;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
assert(RT:record_paths t top(BranchFrame slot::rest)(w2n hp)live kinds).
{ apply(Ydk1 s t(w2n sp)top(BranchFrame slot::rest)(w2n hp)live kinds Chain HpL RecP Dom Endian Ex).
intros a A N32 N40 _;apply Keep;[right;exact A| |intros ->;rewrite Sl in A;lia|exact N32|exact N40].
intros off Off ->;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
destruct RT as(_&RT).
assert(LinkT:memory t top=panSem.Word saved).
{ rewrite Keep;[exact Link|right;exact Low| |intros E;apply(f_equal w2n)in E;rewrite Sl in E;lia| |]; [intros off Off E;apply(f_equal w2n)in E;rewrite Bo in E by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia|intro E;apply(f_equal w2n)in E;rewrite To in E by lia;lia..]. }
rewrite LinkT in RT;cbn[theWord]in RT.
assert(RAT:forall L,record_above s top(BranchFrame slot::rest)L ->record_above t saved rest L).
{ intros L RA;destruct(Ydjt s t(w2n sp)top _ L Chain RA KeepR)as(_&R2);rewrite LinkT in R2;exact R2. }
destruct(YaFk s t hp fp sp scratchEnd branch top child slot rest 0 M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)as(parent0&frames0&mode&P&_&_&Current&_&Cases).
pose proof(Parent saved Link)as Saved.
intros parent frames Pt Ct.
assert(PE:parent=parent0)by(unfold Ya in Pt,P;rewrite P in Pt;injection Pt as E;exact(eq_sym E)).
subst parent;rewrite(Ydk3 _ _ _ _ _ _ _ Ct Current).
assert(PS:parent0=(if slot<? 15 then top else saved)).
{ unfold Ya in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
destruct Cases as[(Small&_& -> & ->)|(Last&_& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in PS;subst parent0.
split;[cbn[record_paths];split;[intro E;discriminate E|rewrite LinkT;exact RT]|].
intros L RA;cbn[record_above];split;[intro E;discriminate E|rewrite LinkT;exact(RAT L RA)].
- assert(LtFalse:(slot<? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in PS;subst parent0;exact(conj RT RAT).
Qed.
End Qam4.
Module Qam5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QaQ QyY Qaa.
Import Parameters.
Import QoR QI2 QOv Qmh QgM.
Import QaX QAT QbX QGF.
Import QaB QaL9 Qalg Qalh Qalt QaSw QaT0 QAr QOv QI2 Qmh QyY Qsr QaUK Qae Qgh.
  Lemma Ydk5(hp n:word 64)live kinds(os:list N)(m m':YxU):YjO(w2n hp)live kinds ->live n ->(forall o,List.In o os ->o+8<=Yc6(kinds n)) -> (forall a,m' a<>m a ->exists o,List.In o os/\a=(n+n2w o)%w) ->forall k o,live k ->o+8<=Yc6(kinds k) ->(k<>n \/~List.In o os) ->m'(k+n2w o)%w=m(k+n2w o)%w.
Proof.
intros Blocks In Os W k o Ik Fit Out.
destruct(decide(m'(k+n2w o)%w=m(k+n2w o)%w))as[E|Ch];[exact E|exfalso].
destruct(W _ Ch)as(o' &I' &Eq).
pose proof(Os o' I')as F';pose proof(w2n_lt hp);pose proof(proj1 Blocks n In);pose proof(proj1 Blocks k Ik).
destruct(decide(k=n))as[->|Ne].
- apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia.
destruct Out as[Ne|No];[exact(Ne eq_refl)|apply No;replace o with o' by lia;exact I'].
- exact(block_words_differ hp k n live kinds o o' Blocks Ik In Ne Fit F' Eq).
Qed.
  Lemma Ydk6 kinds live a:Y4A kinds live a ->exists k o,live k/\a=(k+n2w o)%w/\o+8<=Yc6(kinds k) /\(o=0 \/(kinds k=extension_block/\o=48) \/(kinds k=branch_block/\32<=o)).
Proof.
intros(k&Ik&Edge);exists k.
destruct Edge as[->|Edge].
- exists 0;rewrite(proj1 WORD_ADD_0 k);split;[exact Ik|split;[reflexivity|split;[pose proof(YkQ(kinds k));lia|now left]]].
- destruct(kinds k)eqn:K;try contradiction.
+exists 48;subst a;split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[Yc6];lia|right;left;auto]]].
+destruct Edge as(i&Ii& ->);exists(32+i*8);split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[Yc6];lia|right;right;split;[reflexivity|lia]]]].
Qed.
  Theorem Ydk7 h hp kinds live n(m m':YxU):YjO(w2n hp)live kinds ->live n ->holds(YQk h hp kinds live)m -> (forall a,m' a=if decide(List.In a[(n+n2w 8)%w;(n+n2w 16)%w;(n+n2w 24)%w])then panSem.Word(n2w 0)else m a) ->holds(YQk h hp kinds live)m'.
Proof.
intros Blocks In((G&V&C&E&B) &A)Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[8;16;24] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide _)as[I|_];[|contradiction].
destruct I as[<-|[<-|[<-|[]]]];[exists 8|exists 16|exists 24];(split;[cbn;tauto|reflexivity]). }
assert(Os:forall o,List.In o[8;16;24] ->o+8<=Yc6(kinds n))by(intros o Io;pose proof(YkQ(kinds n));destruct Io as[<-|[<-|[<-|[]]]];lia).
pose proof(Ydk5 hp n live kinds[8;16;24]m m' Blocks In Os W)as Field.
assert(Kf:forall k o,live k ->o+8<=Yc6(kinds k) ->(o=0 \/32<=o) ->m'(k+n2w o)%w=m(k+n2w o)%w).
{ intros k o Ik Fit O;apply Field;[exact Ik|exact Fit|right;intros[<-|[<-|[<-|[]]]];lia]. }
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(Ydk6 kinds live a Cell)as(k&o&Ik& -> &Fit&O).
apply Kf;[exact Ik|exact Fit|destruct O as[->|[(_& ->)|(_&O)]];lia].
- apply(holds_local _ m m');[|exact V].
intros a Cell;destruct(YcfG _ _ _ Cell)as(k&off&Ik& -> &Fit&O).
apply Kf;[exact Ik|exact Fit|destruct O as[(_&O)|(_&O)];lia].
- intros k Ik;destruct(C k Ik)as(Al&D&Len);split;[exact Al|split;[exact D|]].
destruct(decide(k=n))as[->|Ne].
+rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];change(w2n(n2w 0:word 64))with 0;lia|].
exfalso;apply No;right;left;reflexivity.
+rewrite Field;[exact Len|exact Ik|pose proof(YkQ(kinds k));lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+rewrite Kf;[exact Ek|exact Ik|try rewrite K;cbn[Yc6];lia|lia].
+intros i I;unfold Ylm,slot_address;rewrite Kf;[exact(Ek i I)|exact Ik|try rewrite K;cbn[Yc6];lia|lia].
- intros k off Ik Key;pose proof(Ycgz _ _ Key)as R.
assert(O:48<=off)by(destruct(kinds k);cbn in Key;try discriminate;injection Key as<-;lia).
rewrite !Kf by(first[exact Ik|lia]);exact(A k off Ik Key).
Qed.
  Theorem Ydk8 h hp kinds live n ptr len(m m':YxU):YjO(w2n hp)live kinds ->live n ->kinds n=leaf_block ->holds(YQk h hp kinds live)m ->YB1 hp h kinds live ptr len -> (forall a,m' a=if decide(a=(n+n2w 56)%w)then panSem.Word len else if decide(a=(n+n2w 48)%w)then panSem.Word ptr else m a) ->holds(YQk h hp kinds live)m'.
Proof.
intros Blocks In Kn((G&V&C&E&B) &A)(Rg&Apart)Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[48;56] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide(a=(n+n2w 56)%w))as[->|_];[exists 56;split;[cbn;tauto|reflexivity]|].
destruct(decide(a=(n+n2w 48)%w))as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[48;56] ->o+8<=Yc6(kinds n))by(intros o Io;rewrite Kn;cbn[Yc6];destruct Io as[<-|[<-|[]]];lia).
pose proof(Ydk5 hp n live kinds[48;56]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn in NF;pose proof(w2n_lt hp)as HpL.
assert(N48:m'(n+n2w 48)%w=panSem.Word ptr).
{ rewrite Mem;destruct(decide _)as[E56|_];[apply(f_equal w2n)in E56;rewrite !Yq in E56 by lia;lia|].
destruct(decide _)as[_|No];[reflexivity|contradiction]. }
assert(N56:m'(n+n2w(48+8))%w=panSem.Word len)by(rewrite Mem;destruct(decide _)as[_|No];[reflexivity|exfalso;apply No;reflexivity]).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(Ydk6 kinds live a Cell)as(k&o&Ik& -> &Fit&O).
apply Field;[exact Ik|exact Fit|].
destruct(decide(k=n))as[->|Ne];[right|now left].
destruct O as[->|[(K&_)|(K&_)]];[cbn;lia|rewrite Kn in K;discriminate K|rewrite Kn in K;discriminate K].
- intros k off Ik Key;destruct(V k off Ik Key)as(D1&D2&Old);split;[exact D1|split;[exact D2|]].
destruct(decide(k=n))as[->|Ne].
+rewrite Kn in Key;cbn in Key;injection Key as<-;rewrite N48,N56;exact Rg.
+pose proof(Ycgz _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact Old.
- intros k Ik;destruct(C k Ik)as(Al&D&Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(YkQ(kinds k));lia|].
destruct(decide(k=n))as[->|Ne];[right;cbn;lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[Yc6];lia|now left].
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
intros i I;unfold Ylm,slot_address;rewrite Field;[exact(Ek i I)|exact Ik|try rewrite K;cbn[Yc6];lia|now left].
- intros k off Ik Key;destruct(decide(k=n))as[->|Ne].
+rewrite Kn in Key;cbn in Key;injection Key as<-;rewrite N48,N56;cbn[theWord];exact Apart.
+pose proof(Ycgz _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact(A k off Ik Key).
Qed.
  Definition Ydk9 {F}(s:state 64 F)h ptr len hp out sec live kinds:=Yn s hp/\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp/\ Yg2 out<=w2n h/\(forall n,live n ->Yg2 out<=w2n n) /\ (forall n,live n ->w2n n+Yc6(kinds n)<=w2n h \/w2n h+16<=w2n n) /\ YjO(w2n hp)live kinds/\(forall n,live n ->w2n YG+16<=w2n n) /\ holds(YQk h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=panSem.Word sec/\YB1 hp h kinds live ptr len.
Lemma YdkA {F}(s t:state 64 F)h ptr len hp out sec live kinds:Ydk9 s h ptr len hp out sec live kinds ->globals t=globals s ->holds(YQk h hp kinds live)(memory t) ->memory t(h+n2w 8)%w=memory s(h+n2w 8)%w ->Ydk9 t h ptr len hp out sec live kinds.
Proof.
intros(P&O&R&K&Kn&Ap&B&Fl&_&Sec&V)G Mem H8.
unfold Ydk9,Yn in*;rewrite G,H8.
exact(conj P(conj O(conj R(conj K(conj Kn(conj Ap(conj B(conj Fl(conj Mem(conj Sec V)))))))))).
Qed.
  Lemma YdkB(h hp n:word 64)kinds live o:YjO(w2n hp)live kinds ->live n ->(w2n n+Yc6(kinds n)<=w2n h \/w2n h+16<=w2n n) ->w2n h+16<=w2n hp ->o+8<=Yc6(kinds n) ->(h+n2w 8)%w<>(n+n2w o)%w.
Proof.
intros Blocks In Ap Room Fit E;pose proof(proj1 Blocks n In);pose proof(w2n_lt hp).
apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
Qed.
  Theorem YdkC {F}(s t:state 64 F)h ptr len hp out sec live kinds n:code s=Yi ->Ydk9 s h ptr len hp out sec live kinds ->live n ->Ya s(strlit "node")n ->evaluate(Y0c,s)=(None,t) ->Ydk9 t h ptr len hp out sec live kinds.
Proof.
intros C St In N Run;pose proof St as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
destruct(Ybiw s t n C N Run)as(G&W).
apply(YdkA s t h ptr len hp out sec live kinds St G).
- exact(Ydk7 h hp kinds live n(memory s)(memory t)Blocks In Mem W).
- rewrite W;destruct(decide _)as[I|_];[exfalso|reflexivity].
pose proof(YkQ(kinds n)).
destruct I as[E|[E|[E|[]]]]; [refine(YdkB h hp n kinds live 8 Blocks In(Ap n In)Room _(eq_sym E))|refine(YdkB h hp n kinds live 16 Blocks In(Ap n In)Room _(eq_sym E))|refine(YdkB h hp n kinds live 24 Blocks In(Ap n In)Room _(eq_sym E))];lia.
Qed.
  Theorem YdkD {F}(s t:state 64 F)h ptr len hp out sec live kinds n ret:Ydk9 s h ptr len hp out sec live kinds ->live n ->kinds n=leaf_block ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YcIw,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\Ydk9 t h ptr len hp out sec live kinds/\Ydid t h n.
Proof.
intros St In K N P L E;pose proof St as(Ptr&Hash&Room&Low&Above&Ap&Blocks&Fl&Mem&Sec&V).
unfold YcIw in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q s t ret eq_refl E)as(u&W1&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q u t ret eq_refl Rest)as(v&W2&End)end.
destruct(header_store s u(strlit "node")n 48(Var Local(strlit "vptr"))ptr N P W1)as(Loc1&G1&S1).
assert(Nu:Ya u(strlit "node")n)by(unfold Ya;rewrite Loc1;exact N).
assert(Lu:Ya u(strlit "vlen")len)by(unfold Ya;rewrite Loc1;exact L).
destruct(header_store u v(strlit "node")n 56(Var Local(strlit "vlen"))len Nu Lu W2)as(Loc2&G2&S2).
assert(Nv:Ya v(strlit "node")n)by(unfold Ya;rewrite Loc2;exact Nu).
destruct(YmR v _(Var Local(strlit "node"))n ret Nv End)as(-> & ->).
assert(Mv:holds(YQk h hp kinds live)(memory v)).
{ apply(Ydk8 h hp kinds live n ptr len(memory s)(memory v)Blocks In K Mem V).
intros a;rewrite S2,S1;reflexivity. }
assert(H8:memory v(h+n2w 8)%w=memory s(h+n2w 8)%w).
{ pose proof(proj1 Blocks n In)as NF;rewrite K in NF;cbn[Yc6]in NF.
rewrite S2,S1;destruct(decide _)as[E56|_];[exfalso;exact(YdkB h hp n kinds live 56 Blocks In(Ap n In)Room ltac:(rewrite K;cbn[Yc6];lia)E56)|].
destruct(decide _)as[E48|_];[exfalso;exact(YdkB h hp n kinds live 48 Blocks In(Ap n In)Room ltac:(rewrite K;cbn[Yc6];lia)E48)|reflexivity]. }
assert(Sv:Ydk9 v h ptr len hp out sec live kinds)by exact(YdkA s v h ptr len hp out sec live kinds St(eq_trans G2 G1)Mv H8).
split;[reflexivity|split;[exact Sv|]].
pose proof Sv as(Ptr' &Hash' &_&_&_&_&_&_&Mem' &Sec' &_).
exists hp,out,sec,live,kinds;exact(conj Ptr'(conj Hash'(conj Room(conj Low(conj Above(conj Ap(conj Blocks(conj Fl(conj Mem'(conj Sec'(or_intror In))))))))))).
Qed.
End Qam5.
Module Qam6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY Qaa.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX.
Import Qalg Qalh QaSw QaT0 QAr QyY Qsr QaUK Qam5 QgL.
  Lemma YdkE(hp hp' h:word 64)kinds ks live more p l:YB1 hp h kinds live p l ->w2n hp<=w2n hp' ->(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->YB1 hp' h ks more p l.
Proof.
intros((Ln&Rg) &Ap)G Fresh Same;split;[split;[exact Ln|]|exact Ap].
intros Pos;destruct(Rg Pos)as(D&Sp&En&Dj);split;[exact D|split;[exact Sp|split;[lia|]]].
intros n Mn;destruct(Fresh n Mn)as[In|Up];[rewrite(Same n In);exact(Dj n In)|left;lia].
Qed.
Lemma YdkF h hp kinds live m n off:holds(YQk h hp kinds live)m ->live n ->YU3(kinds n)=Some off ->YB1 hp h kinds live(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w)).
Proof.
intros((_&V&_) &A)In Key;destruct(V n off In Key)as(_&_&Rg);split;[exact Rg|exact(A n off In Key)].
Qed.
Lemma YdkG kinds live a:Y4A kinds live a ->exists k o,live k/\a=(k+n2w o)%w/\o+8<=Yc6(kinds k) /\ (o=0 \/(kinds k=extension_block/\o=48) \/(kinds k=branch_block/\exists i,i<16/\o=32+i*8)).
Proof.
intros(k&Ik&Edge);exists k.
destruct Edge as[->|Edge].
- exists 0;rewrite(proj1 WORD_ADD_0 k);split;[exact Ik|split;[reflexivity|split;[pose proof(YkQ(kinds k));lia|now left]]].
- destruct(kinds k)eqn:K;try contradiction.
+exists 48;subst a;split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[Yc6];lia|right;left;auto]]].
+destruct Edge as(i&Ii& ->);exists(32+i*8);split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[Yc6];lia|right;right;split;[reflexivity|exists i;auto]]]].
Qed.
  Theorem YdkH h hp kinds live n ptr len(m m':YxU):YjO(w2n hp)live kinds ->live n ->kinds n=branch_block ->holds(YQk h hp kinds live)m ->YB1 hp h kinds live ptr len -> (forall a,m' a=if decide(a=(n+n2w 168)%w)then panSem.Word len else if decide(a=(n+n2w 160)%w)then panSem.Word ptr else m a) ->holds(YQk h hp kinds live)m'.
Proof.
intros Blocks In Kn((G&V&C&E&B) &A)(Rg&Apart)Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[160;168] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide(a=(n+n2w 168)%w))as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|].
destruct(decide(a=(n+n2w 160)%w))as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[160;168] ->o+8<=Yc6(kinds n))by(intros o Io;rewrite Kn;cbn[Yc6];destruct Io as[<-|[<-|[]]];lia).
pose proof(Ydk5 hp n live kinds[160;168]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[Yc6]in NF;pose proof(w2n_lt hp)as HpL.
assert(N160:m'(n+n2w 160)%w=panSem.Word ptr).
{ rewrite Mem;destruct(decide _)as[E1|_];[apply(f_equal w2n)in E1;rewrite !Yq in E1 by lia;lia|].
destruct(decide _)as[_|No];[reflexivity|contradiction]. }
assert(N168:m'(n+n2w(160+8))%w=panSem.Word len)by(rewrite Mem;destruct(decide _)as[_|No];[reflexivity|exfalso;apply No;reflexivity]).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(YdkG kinds live a Cell)as(k&o&Ik& -> &Fit&O).
apply Field;[exact Ik|exact Fit|].
destruct(decide(k=n))as[->|Ne];[right|now left].
destruct O as[->|[(K&_)|(K&i&Ii& ->)]];[cbn;lia|rewrite Kn in K;discriminate K|intros[E1|[E1|[]]];lia].
- intros k off Ik Key;destruct(V k off Ik Key)as(D1&D2&Old);split;[exact D1|split;[exact D2|]].
destruct(decide(k=n))as[->|Ne].
+rewrite Kn in Key;cbn in Key;injection Key as<-;rewrite N160,N168;exact Rg.
+pose proof(Ycgz _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact Old.
- intros k Ik;destruct(C k Ik)as(Al&D&Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(YkQ(kinds k));lia|].
destruct(decide(k=n))as[->|Ne];[right;intros[E1|[E1|[]]];lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[Yc6];lia|now left].
+intros i I;unfold Ylm,slot_address;rewrite Field;[exact(Ek i I)|exact Ik|try rewrite K;cbn[Yc6];lia|].
destruct(decide(k=n))as[->|Ne];[right;intros[E1|[E1|[]]];lia|now left].
- intros k off Ik Key;destruct(decide(k=n))as[->|Ne].
+rewrite Kn in Key;cbn in Key;injection Key as<-;rewrite N160,N168;cbn[theWord];exact Apart.
+pose proof(Ycgz _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact(A k off Ik Key).
Qed.
  Theorem YdkI h hp kinds live n i c(m m':YxU):YjO(w2n hp)live kinds ->live n ->kinds n=branch_block ->i<16 ->YfX live c ->c<>n ->holds(YQk h hp kinds live)m -> (forall a,m' a=if decide(a=slot_address n i)then panSem.Word c else m a) ->holds(YQk h hp kinds live)m'.
Proof.
intros Blocks In Kn I Child Ne((G&V&C&E&B) &A)Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[32+i*8] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[32+i*8] ->o+8<=Yc6(kinds n))by(intros o Io;rewrite Kn;cbn[Yc6];destruct Io as[<-|[]];lia).
pose proof(Ydk5 hp n live kinds[32+i*8]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[Yc6]in NF;pose proof(w2n_lt hp)as HpL.
assert(Out:forall o,o<>32+i*8 ->~List.In o[32+i*8])by(intros o O[E'|[]];lia).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- intros k Ik;destruct(G k Ik)as(Tag&Ed).
assert(T0:m' k=m k).
{ pose proof(Field k 0 Ik ltac:(pose proof(YkQ(kinds k));lia))as X.
rewrite(proj1 WORD_ADD_0 k)in X;apply X;destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left]. }
rewrite T0;split;[exact Tag|].
destruct(kinds k)eqn:K;cbn[YET]in Ed|-*;try exact Ed.
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ed|exact Ik|try rewrite K;cbn[Yc6];lia|now left].
+intros j J;destruct(decide(k=n))as[->|Nk].
*destruct(decide(j=i))as[->|Nj].
-- unfold Ylm;rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];exact Child|exfalso;apply No;reflexivity].
-- unfold Ylm,slot_address;rewrite Field;[exact(Ed j J)|exact In|rewrite Kn;cbn[Yc6];lia|right;apply Out;lia].
*unfold Ylm,slot_address;rewrite Field;[exact(Ed j J)|exact Ik|try rewrite K;cbn[Yc6];lia|now left].
- apply(holds_local _ m m');[|exact V].
intros a Cell;destruct(YcfG _ _ _ Cell)as(k&off&Ik& -> &Fit&O).
apply Field;[exact Ik|exact Fit|destruct(decide(k=n))as[->|Nk];[right;apply Out;destruct O as[(K&_)|(_&O)];[rewrite Kn in K;discriminate K|lia]|now left]].
- intros k Ik;destruct(C k Ik)as(Al&D&Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(YkQ(kinds k));lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[Yc6];lia|now left].
+intros j J;destruct(decide(k=n))as[->|Nk].
*destruct(decide(j=i))as[->|Nj].
-- unfold Ylm;rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];exact Ne|exfalso;apply No;reflexivity].
-- unfold Ylm,slot_address;rewrite Field;[exact(Ek j J)|exact In|rewrite Kn;cbn[Yc6];lia|right;apply Out;lia].
*unfold Ylm,slot_address;rewrite Field;[exact(Ek j J)|exact Ik|try rewrite K;cbn[Yc6];lia|now left].
- intros k off Ik Key;pose proof(Ycgz _ _ Key)as R.
assert(Ok:forall o,o=off \/o=off+8 ->m'(k+n2w o)%w=m(k+n2w o)%w).
{ intros o Oo;apply Field;[exact Ik|destruct Oo as[->| ->];lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;rewrite Kn in Key;cbn in Key;injection Key as<-;lia|now left]. }
rewrite(Ok off(or_introl eq_refl)),(Ok(off+8)(or_intror eq_refl));exact(A k off Ik Key).
Qed.
End Qam6.
Module Qam7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import Qan QaQ QyY Qaa QoR QgM.
Import QaX QAT QbX QGF.
Import Q0W Qax.
Import QaM QAr.
Import alist.
Import finite_map.
Import option.
Import alignment.
Import Parameters SourceSemantics.
Import panSem.
Import asm.
Import Base.
Import Qsr QyY QaSw QgL QGF Qae QaQ Qalg QaKU Qalf Qax QaWU Qbb.
Import alignment.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qalh Qalg Qam5 Qam6 Qax Qalf QgL QAr QaWU QaKU QdS QaKZ Q0W QaSw Qsr QyY Qae QaUK.
  Definition YnO {F}(s:state 64 F)h hp out sec live kinds:=Yn s hp/\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp/\ Yg2 out<=w2n h/\(forall n,live n ->Yg2 out<=w2n n) /\ (forall n,live n ->w2n n+Yc6(kinds n)<=w2n h \/w2n h+16<=w2n n) /\ YjO(w2n hp)live kinds/\(forall n,live n ->w2n YG+16<=w2n n) /\ holds(YQk h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=panSem.Word sec.
Lemma YdkJ {F}(s:state 64 F)h ptr len hp out sec live kinds:Ydk9 s h ptr len hp out sec live kinds<->YnO s h hp out sec live kinds/\YB1 hp h kinds live ptr len.
Proof.
split.
- intros(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11);exact(conj(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9 A10)))))))))A11).
- intros((A1&A2&A3&A4&A5&A6&A7&A8&A9&A10) &A11);exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9(conj A10 A11)))))))))).
Qed.
  Theorem YdkK {F}(s t:state 64 F)h hp out sec live kinds size value k:YnO s h hp out sec live kinds ->Y5q s t hp size value ->Yc6 k<=size ->sourceBase<=w2n hp ->aligned 3 hp ->memory t hp=panSem.Word(Ynl k) ->YET(fun x=>live x \/x=hp)k(memory t)hp ->w2n(theWord(memory t(hp+n2w 16)%w))<=heapEnd ->match k with extension_block=>theWord(memory t(hp+n2w 48)%w)<>hp|branch_block=>forall i,i<16 ->Ylm(memory t)hp i<>hp|_=>True end -> (forall off,YU3 k=Some off ->YB1 hp h kinds live(theWord(memory t(hp+n2w off)%w))(theWord(memory t(hp+n2w(off+8))%w))) ->YnO t h(Yac hp(n2w size))out sec(fun x=>live x \/x=hp)(Ygy kinds hp k).
Proof.
intros(Ptr&Hash&Room&Low&Above&Ap&Blocks&Fl&Mem&Sec)(-> &Size&Limit&G&Outside)Kb HBase HAl Tag Ed Cache Edge Val.
set(next:=Yac hp(n2w size))in*;set(more:=fun x=>live x \/x=hp);set(ks:=Ygy kinds hp k).
pose proof Mem as((Graph&Values&Caches&Edges&Bnd) &HApart).
pose proof(w2n_lt hp)as HpL;pose proof(w2n_lt next)as NL.
change(w2n Yy)with 2952790016 in Limit.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Outside;left;lia).
assert(Field:forall n o,live n ->o+8<=Yc6(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit;pose proof(Bnd n In);apply Old;rewrite Yq by lia;lia. }
assert(Fresh:~live hp)by(intro I;pose proof(Bnd hp I);pose proof(YkQ(kinds hp));lia).
assert(KOld:forall n,live n ->ks n=kinds n)by(intros n In;unfold ks,Ygy;destruct(decide(n=hp))as[->|_];[contradiction|reflexivity]).
assert(KNew:ks hp=k)by(unfold ks,Ygy;destruct(decide _);congruence).
assert(Grow:forall n,more n ->live n \/w2n hp<=w2n n)by(intros n[In| ->];[now left|right;lia]).
assert(OldValue:forall n off,live n ->YU3(kinds n)=Some off ->YB1 next h ks more(theWord(memory t(n+n2w off)%w))(theWord(memory t(n+n2w(off+8))%w))).
{ intros n off In Key;pose proof(Ycgz _ _ Key)as R.
rewrite !Field by(first[exact In|lia]).
exact(YdkE hp next h kinds ks live more _ _(YdkF h hp kinds live(memory s)n off Mem In Key)ltac:(lia)Grow KOld). }
assert(NewValue:forall off,YU3 k=Some off ->YB1 next h ks more(theWord(memory t(hp+n2w off)%w))(theWord(memory t(hp+n2w(off+8))%w))).
{ intros off Key;exact(YdkE hp next h kinds ks live more _ _(Val off Key)ltac:(lia)Grow KOld). }
unfold YnO,Yn;rewrite G,!FLOOKUP_UPDATE.
split;[reflexivity|split;[exact Hash|split;[lia|split;[exact Low|]]]].
split;[intros n[In| ->];[exact(Above n In)|lia]|].
split;[intros n[In| ->];[rewrite KOld by exact In;exact(Ap n In)|right;lia]|].
split;[exact(YcIs live kinds hp(w2n next)k Blocks ltac:(lia))|].
split;[intros n[In| ->];[exact(Fl n In)|unfold Yg2 in Low;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia]|].
split;[|rewrite Outside;[exact Sec|left;rewrite Yq by lia;lia]].
split;[split;[|split;[|split;[|split]]]|].
- intros n[In| ->].
+rewrite KOld by exact In;destruct(Graph n In)as(Tg&Eo).
assert(T0:memory t n=memory s n)by(pose proof(Field n 0 In ltac:(pose proof(YkQ(kinds n));lia))as X;rewrite(proj1 WORD_ADD_0 n)in X;exact X).
rewrite T0;split;[exact Tg|].
destruct(kinds n)eqn:K;cbn[YET]in Eo|-*;try exact Logic.I.
*rewrite Field;[|exact In|rewrite K;cbn[Yc6];lia].
destruct Eo as[Z|I];[now left|right;left;exact I].
*intros i I;unfold Ylm,slot_address;rewrite Field;[|exact In|rewrite K;cbn[Yc6];lia].
destruct(Eo i I)as[Z|J];[now left|right;left;exact J].
+rewrite KNew,Tag;cbn[theWord];split;[reflexivity|exact Ed].
- intros n off[In| ->]Key.
+rewrite KOld in Key by exact In;destruct(Values n off In Key)as(D1&D2&_).
pose proof(Ycgz _ _ Key)as R.
split;[exact D1|split;[exact D2|exact(proj1(OldValue n off In Key))]].
+rewrite KNew in Key;pose proof(Ycgz _ _ Key)as R.
assert(O8:off mod 8=0)by(destruct k;cbn in Key;try discriminate;injection Key as<-;reflexivity).
split;[apply Ydie;[exact HBase|exact O8|change scratchStart with 2952790016;lia|exact HAl]|].
split;[apply Ydie;[exact HBase|rewrite N.add_mod by discriminate;rewrite O8;reflexivity|change scratchStart with 2952790016;lia|exact HAl]|].
exact(proj1(NewValue off Key)).
- intros n[In| ->].
+destruct(Caches n In)as(Al&Dm&Ln);split;[exact Al|split;[exact Dm|rewrite Field by(first[exact In|pose proof(YkQ(kinds n));lia]);exact Ln]].
+split;[exact HAl|split;[apply fresh_cache_domain;[exact HBase|change scratchStart with 2952790016;pose proof(YkQ k);lia|exact HAl]|exact Cache]].
- intros n[In| ->].
+pose proof(Edges n In)as En;rewrite KOld by exact In;destruct(kinds n)eqn:K;try exact En.
*rewrite Field by(first[exact In|rewrite K;cbn[Yc6];lia]);exact En.
*intros i I;unfold Ylm,slot_address;rewrite Field by(first[exact In|rewrite K;cbn[Yc6];lia]);exact(En i I).
+rewrite KNew;exact Edge.
- intros n[In| ->];[rewrite KOld by exact In;pose proof(Bnd n In);lia|rewrite KNew;lia].
- intros n off[In| ->]Key.
+rewrite KOld in Key by exact In;exact(proj2(OldValue n off In Key)).
+rewrite KNew in Key;exact(proj2(NewValue off Key)).
Qed.
  Theorem YdkL {F}(start s t:state 64 F)h hp out sec live kinds nib nlen vp vl ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->YnO s h hp out sec live kinds ->YB1 hp h kinds live vp vl ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\globals t=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 64))) /\ (forall a,w2n a<w2n hp ->memory t a=memory s a) /\ YnO t h(Yac hp(n2w 64))out sec(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block).
Proof.
intros M B At Pool V Ni Nl Vp Vn E;destruct(YN3 start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp' &Ptr&HBase&HLim&HAl).
pose proof Pool as(Hp&_);unfold Yn in Hp;rewrite Ptr in Hp;injection Hp as ->.
assert(Sc:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Y5G s t hp ret C Ptr HLim Sc E)as Fresh.
destruct(YcmZ s t hp nib nlen vp vl ret C Ptr Ni Nl Vp Vn E)as(Tag&P48&L56).
assert(Ms:mapped s)by(split;[exact C|rewrite(YbH _ _ _ _ At);exact(proj2 M)]).
destruct(YcEG s t hp nib nlen vp vl ret Ms Ptr HLim Ni Nl Vp Vn E)as(C16&_).
pose proof Fresh as(Ret&_&_&G&Outside).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|]]].
apply(YdkK s t h hp out sec live kinds 64 ret leaf_block Pool Fresh); [cbn;lia|exact HBase|exact HAl|exact Tag|exact Logic.I|rewrite C16;cbn;lia|exact Logic.I|].
intros off Key;cbn in Key;injection Key as<-;change(48+8)with 56;rewrite P48,L56;cbn[theWord];exact V.
Qed.
  Theorem YdkM {F}(start s t:state 64 F)h hp out sec live kinds ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_branch)s ->YnO s h hp out sec live kinds ->evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\globals t=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 176))) /\ (forall a,w2n a<w2n hp ->memory t a=memory s a) /\(forall i,i<16 ->Ylm(memory t)hp i=n2w 0) /\ YnO t h(Yac hp(n2w 176))out sec(fun x=>live x \/x=hp)(Ygy kinds hp branch_block).
Proof.
intros M B At Pool E;destruct(YN3 start s(Yh guestFn_node_new_branch)M B eq_refl At)as(hp' &Ptr&HBase&HLim&HAl).
pose proof Pool as(Hp&_);unfold Yn in Hp;rewrite Ptr in Hp;injection Hp as ->.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(YaGj s t hp ret C Ptr HLim HAl E)as Fresh.
destruct(YcER s t hp ret C Ptr HLim HAl E)as(Tag&Zero).
pose proof Fresh as(Ret&_&_&G&Outside).
assert(Slots:forall i,i<16 ->Ylm(memory t)hp i=n2w 0).
{ intros i I;unfold Ylm,slot_address;replace(32+i*8)with(8*(4+i))by lia;rewrite Zero by lia;reflexivity. }
assert(Nz:hp<>n2w 0)by(intro Z;rewrite Z in HBase;change(w2n(n2w 0:word 64))with 0 in HBase;change sourceBase with 2701131776 in HBase;lia).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|split;[exact Slots|]]]].
apply(YdkK s t h hp out sec live kinds 176 ret branch_block Pool Fresh); [cbn;lia|exact HBase|exact HAl|exact Tag| |replace 16 with(8*2)by lia;rewrite Zero by lia;cbn;lia| |].
- intros i I;rewrite Slots by exact I;now left.
- intros i I;rewrite Slots by exact I;intro E1;exact(Nz(eq_sym E1)).
- intros off Key;cbn in Key;injection Key as<-.
replace 160 with(8*20)by lia;replace(8*20+8)with(8*21)by lia;rewrite !Zero by lia;cbn[theWord].
split;[split;[cbn;lia|intro P;discriminate P]|intro P;discriminate P].
Qed.
End Qam7.
Module Qam8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qbg QaC QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ QyY Qaa.
Import Parameters.
Import QoR QaC Qmh QaK QgM.
Import QaX QAT QaO QbX QAr QaKX QaKW QaKV QYh.
Import alignment.
Import Qalh Qalg Qam5 Qam6 Qam7 QyY Qae QaZ.
Lemma YdkN {F}(s t:state 64 F)h hp out sec live kinds:YnO s h hp out sec live kinds ->globals t=globals s ->holds(YQk h hp kinds live)(memory t) ->memory t(h+n2w 8)%w=memory s(h+n2w 8)%w ->YnO t h hp out sec live kinds.
Proof.
intros(P&O&R&K&Kn&Ap&B&Fl&_&Sec)G Mem H8.
unfold YnO,Yn in*;rewrite G,H8.
exact(conj P(conj O(conj R(conj K(conj Kn(conj Ap(conj B(conj Fl(conj Mem Sec))))))))).
Qed.
Definition YdkO {F}(s:state 64 F)(h kb hp:word 64)live kinds k l v vl:=exists key len vp vn,Ya s k key/\Ya s l len/\Ya s v vp/\Ya s vl vn/\YB1 hp h kinds live vp vn/\ (len<>n2w 0 ->exists i,i<16/\w2n(byte_align key)<w2n kb/\eval s(LoadByte(panLang.Const key))=Some(ValWord(n2w i))).
Lemma YdkP {F}(s t:state 64 F)(h kb hp hp':word 64)live kinds more ks k l v vl:YdkO s h kb hp live kinds k l v vl -> (forall name w,List.In name[k;l;v;vl] ->Ya s name w ->Ya t name w) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a<w2n kb ->memory t a=memory s a) ->w2n hp<=w2n hp' ->(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->YdkO t h kb hp' more ks k l v vl.
Proof.
intros(key&len&vp&vn&K&L&Vp&Vn&V&Key)Loc D Be Mem G Grow Same.
exists key,len,vp,vn;split;[apply Loc;[cbn;tauto|exact K]|split;[apply Loc;[cbn;tauto|exact L]|split;[apply Loc;[cbn;tauto|exact Vp]|split;[apply Loc;[cbn;tauto|exact Vn]|]]]].
split;[exact(YdkE hp hp' h kinds ks live more vp vn V G Grow Same)|].
intros Z;destruct(Key Z)as(i&I&Lo&Byte);exists i;split;[exact I|split;[exact Lo|]].
rewrite(YcEJ s t key D Be);[exact Byte|apply Mem;exact Lo].
Qed.
  Theorem YdkQ {F}(s t:state 64 F)h hp out sec live kinds node v vl vp vn:YnO s h hp out sec live kinds ->live node ->kinds node=branch_block ->YB1 hp h kinds live vp vn ->Ya s(strlit "br")node ->Ya s v vp ->Ya s vl vn ->evaluate(YcEM(strlit "br")v vl,s)=(None,t) ->YnO t h hp out sec live kinds/\locals t=locals s/\memaddrs t=memaddrs s/\be t=be s/\ (forall a,w2n a<w2n node ->memory t a=memory s a).
Proof.
intros Pool In Kn V N Vp Vn Run;pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
unfold YcEM in Run;destruct(Ya5 _ _ _ _ Run)as(u&W1&W2).
destruct(header_store s u(strlit "br")node 160(Var Local v)vp N Vp W1)as(Lu&Gu&S1).
assert(Nu:Ya u(strlit "br")node)by(unfold Ya;rewrite Lu;exact N).
assert(Vu:Ya u vl vn)by(unfold Ya;rewrite Lu;exact Vn).
destruct(header_store u t(strlit "br")node 168(Var Local vl)vn Nu Vu W2)as(Lt&Gt&S2).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Yc6]in NF;pose proof(w2n_lt hp).
assert(MemT:forall a,memory t a=if decide(a=(node+n2w 168)%w)then panSem.Word vn else if decide(a=(node+n2w 160)%w)then panSem.Word vp else memory s a)by(intros a;rewrite S2,S1;reflexivity).
split;[|split;[rewrite Lt,Lu;reflexivity|split;[exact D|split;[exact Be|]]]].
- apply(YdkN s t h hp out sec live kinds Pool(eq_trans Gt Gu)).
+exact(YdkH h hp kinds live node vp vn(memory s)(memory t)Blocks In Kn Mem V MemT).
+rewrite MemT;destruct(decide _)as[E|_];[exfalso;exact(YdkB h hp node kinds live 168 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[Yc6];lia)E)|].
destruct(decide _)as[E|_];[exfalso;exact(YdkB h hp node kinds live 160 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[Yc6];lia)E)|reflexivity].
- intros a A;rewrite MemT;destruct(decide _)as[->|_];[rewrite Yq in A by lia;lia|].
destruct(decide _)as[->|_];[rewrite Yq in A by lia;lia|reflexivity].
Qed.
  Theorem YdkR {F}(start s t:state 64 F)h hp out sec live kinds node lf k l v vl key len vp vn i:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YcEL lf k l v vl)s ->YnO s h hp out sec live kinds ->live node ->kinds node=branch_block ->YB1 hp h kinds live vp vn ->Ya s(strlit "br")node ->Ya s k key ->Ya s l len ->Ya s v vp ->Ya s vl vn ->lf<>strlit "br" ->lf<>k ->w2n(byte_align key)<w2n hp ->i<16 ->eval s(LoadByte(panLang.Const key))=Some(ValWord(n2w i)) ->evaluate(YcEL lf k l v vl,s)=(None,t) ->YnO t h(Yac hp(n2w 64))out sec(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block) /\ locals t=locals s/\memaddrs t=memaddrs s/\be t=be s/\(forall a,w2n a<w2n node ->memory t a=memory s a).
Proof.
intros M B At Pool In Kn V Br K L Vp Vn FB FK KeyLow I Byte Run.
pose proof(YHU _ _ _ _ _ _ _ Run)as Ck.
destruct(evaluate_invariants _ _ _ _ Run)as(DomR&_&BeR&_).
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&ret&z&u&Args&Look&Alloc&Write& ->).
assert(Enter:QJ.entry_call s(strlit "node_new_leaf")(YcEK k l v vl)b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtLeaf.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn[YcEK extra.OPT_MMAP eval]in Args;rewrite K,L,Vp,Vn in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in*end.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Yc6]in NF;pose proof(w2n_lt hp)as HpL.
assert(Pc:YnO callee h hp out sec live kinds)by exact Pool.
assert(Hc:Ya callee(strlit "nib")(key+n2w 1)%w/\Ya callee(strlit "nlen")(len-n2w 1)%w/\ Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vn).
{ unfold callee,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4).
destruct(YdkL start callee z h hp out sec live kinds _ _ vp vn ret M B AtLeaf Pc V H1 H2 H3 H4 Alloc)as(-> &G&Below&Pool').
set(entry:=set_var lf(ValWord hp)(set_locals(locals s)z))in Write.
assert(Nb:Ya entry(strlit "br")node)by(unfold entry;apply Yat;[congruence|exact Br]).
assert(Kk:Ya entry k key)by(unfold entry;apply Yat;[congruence|exact K]).
assert(Leaf:Ya entry lf hp)by apply YaS.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz&_&Bz&_).
assert(KeyByte:eval entry(LoadByte(panLang.Const key))=Some(ValWord(n2w i))).
{ rewrite(YcEJ s entry key Dz Bz);[exact Byte|change(memory z(byte_align key)=memory s(byte_align key));apply Below;exact KeyLow]. }
pose proof(YcEI entry _ _ node key i Nb Kk KeyByte)as Addr.
destruct(YbT _ _ _(Var Local lf)_ _ Addr Leaf Write)as(_&Cell&Away).
destruct(Ybr _ _ _ _ Write)as(Loc&Gl).
set(next:=Yac hp(n2w 64))in*;set(more:=fun x=>live x \/x=hp);set(ks:=Ygy kinds hp leaf_block).
assert(KsN:ks node=branch_block).
{ unfold ks,Ygy;destruct(decide(node=hp))as[->|_];[lia|exact Kn]. }
assert(Sl:w2n(slot_address node i)=w2n node+32+i*8)by(unfold slot_address;rewrite Yq by lia;lia).
pose proof Pool' as(_&_&Room' &_&_&Ap' &Blocks' &_&Mem' &_).
assert(MemU:holds(YQk h next ks more)(memory u)).
{ apply(YdkI h next ks more node i hp(memory entry)(memory u)Blocks'(or_introl In)KsN I(or_intror(or_intror eq_refl))); [intro E;subst node;lia|exact Mem'|].
intros a;destruct(decide _)as[->|Ne];[exact Cell|exact(Away a Ne)]. }
assert(PoolU:YnO u h next out sec more ks).
{ apply(YdkN entry u h next out sec more ks Pool' Gl MemU).
apply Away;unfold slot_address;intro E;apply(YdkB h next node ks more(32+i*8)Blocks'(or_introl In)(Ap' node(or_introl In))Room'); [rewrite KsN;cbn[Yc6];lia|exact E]. }
split;[exact PoolU|split;[|split;[exact DomR|split;[exact BeR|]]]].
- unfold YcX;cbn[locals set_locals];rewrite Loc;unfold entry;cbn[set_var set_locals locals];apply YbUw.
- intros a A;change(memory u a=memory s a);rewrite Away;[apply Below;lia|intro E;rewrite E,Sl in A;lia].
Qed.
    End Qam8.
Module Qam9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QaC QgM.
Import QaX QAT QbX Q0W Qax QAr.
Import alignment.
Import Qa78 Qam7 Qae QaSw QaZ Qax Q0W Qa7.
  Theorem YdkS {F} (s t:state 64 F)nib len child out:code s=Yi ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return out),t) ->exists q,out=ValWord q/\memory t(q+n2w 0)%w=panSem.Word(n2w 2) /\memory t(q+n2w 16)%w=panSem.Word(n2w 0) /\ memory t(q+n2w 32)%w=panSem.Word nib/\memory t(q+n2w 40)%w=panSem.Word len/\memory t(q+n2w 48)%w=panSem.Word child.
Proof.
intros Code Nib Len Child Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&ptr&u&v& [= <-] &L&Init&Fields& ->).
unfold lookup_code in L;rewrite Code,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Init with evaluate(_,?st)=_=>set(callee:=st)in Init end.
destruct(Yd8 callee u(n2w 56)ptr Code ltac:(unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 56:word 64)))(strlit "n")=Some(ValWord(n2w 56)));rewrite FLOOKUP_UPDATE;reflexivity)Init)as(q&_&_&_& -> &_).
set(entry:=set_var(strlit "nd")(ValWord q)(set_locals(locals s)u))in Fields.
assert(T:store_trace entry q(ValWord q) (Yb7r nib len child) (YaAL guestFn_node_new_ext)).
{ apply Yb7s;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity. }
destruct(YaAQ _ _ _ _ _ _ _ _ eq_refl T Fields)as(Val&_&Mem).
exists q;split;[exact Val|];cbn[YcX set_locals memory].
assert(Fit:List.Forall(fun x:N*word 64=>fst x<dimword 64) (Yb7r nib len child))by repeat constructor.
repeat split.
all:rewrite(Mem _),YXF;[reflexivity|reflexivity|exact Fit].
Qed.
  Theorem YdkT {F}(start s t:state 64 F)h hp out sec live kinds nib len child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->YnO s h hp out sec live kinds ->YfX live child ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\globals t=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 56))) /\ (forall a,w2n a<w2n hp ->memory t a=memory s a) /\ YnO t h(Yac hp(n2w 56))out sec(fun x=>live x \/x=hp)(Ygy kinds hp extension_block).
Proof.
intros M B At Pool Ch Ni Nl Nc E;destruct(YN3 start s(Yh guestFn_node_new_ext)M B eq_refl At)as(hp' &Ptr&HBase&HLim&HAl).
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_);unfold Yn in Hp;rewrite Ptr in Hp;injection Hp as ->.
assert(Sc:YAw(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(YaAN s t hp ret C Ptr HLim Sc E)as Fresh.
destruct(YdkS s t nib len child ret C Ni Nl Nc E)as(q&Rq&Tag&C16&_&_&L48).
pose proof Fresh as(Ret&_&_&G&Outside).
rewrite Ret in Rq;injection Rq as<-.
rewrite(proj1 WORD_ADD_0 hp)in Tag.
assert(Nz:hp<>n2w 0)by(intro Z;rewrite Z in HBase;change(w2n(n2w 0:word 64))with 0 in HBase;change sourceBase with 2701131776 in HBase;lia).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|]]].
apply(YdkK s t h hp out sec live kinds 56 ret extension_block Pool Fresh); [cbn;lia|exact HBase|exact HAl|exact Tag| |rewrite C16;cbn;lia| |intros off Key;discriminate Key].
- cbn[YET];rewrite L48;cbn[theWord];destruct Ch as[Z|I];[now left|right;left;exact I].
- rewrite L48;cbn[theWord];intro Eq;subst child;destruct Ch as[Z|I];[exact(Nz Z)|pose proof(proj1 Blocks hp I);pose proof(YkQ(kinds hp));lia].
Qed.
    Lemma YdkU {F}(s:state 64 F)key n off:Ya s key n ->memaddrs s(n+n2w off)%w ->eval s(panLang.Load One(Op asm.Add[Var Local key;panLang.Const(n2w off)]))=Some(ValWord(theWord(memory s(n+n2w off)%w))).
Proof.
intros K D;pose proof(Ybj _ _ _(n2w off)K)as E;unfold increment in E.
set(a:=Op asm.Add[Var Local key;panLang.Const(n2w off)])in*.
cbn[eval];rewrite E;cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _)as[Ok|Bad];[destruct(memory s(n+n2w off)%w);reflexivity|contradiction].
Qed.
  End Qam9.
Module QamA.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q53 Qad QaWd QZH Qaa QT QU QQ QAr Qr9 QaQ QaZ Qae Qa72.
Import Parameters.
Import Qaa QQ QU QaWy Qalf QZs QIh Q84 Qalz QAT Qam1 Q61 Qam4 Qam7 Qam9 Qam5 QaLy Q0W Qae QJ QG QaSw Qalh Qaf.
Open Scope N_scope.
Local Opaque evaluate.
  Inductive path_region:= |AboveAddress(low:N) |OutsideInterval(low left right:N) |InheritedOrFresh(floor:N) (inherited:N->Prop).
Coercion AboveAddress:N>->path_region.
Definition YdkV region address:Prop:=match region with|AboveAddress low=>low<=address|OutsideInterval low left_edge right_edge=>low<=address/\(address<left_edge \/right_edge<=address) |InheritedOrFresh floor inherited=>inherited address \/floor<=address end.
Definition YUF region:=match region with|AboveAddress low=>low|OutsideInterval low _ right_edge=>N.max low right_edge|InheritedOrFresh floor _=>floor end.
Lemma YdkW region x:YUF region<=x ->YdkV region x.
Proof. destruct region;cbn;intros;try lia;right;assumption. Qed.
Definition YrH {F}(s:state 64 F)floor lo(live:word 64->Prop)kinds(key len:word 64):= (len=n2w 0 \/YzV s key len floor) /\YiR(YNd key(w2n len))(YxJ live kinds) /\ (forall a,YNd key(w2n len)a ->YdkV lo(w2n a)).
Definition YhG {F}(s:state 64 F)floor lo live kinds:=Yxa s floor live kinds/\ (forall n,live n ->Yu4(kinds n) ->forall key len,memory s(n+n2w 32)%w=panSem.Word key ->memory s(n+n2w 40)%w=panSem.Word len ->forall a,YNd key(w2n len)a ->YdkV lo(w2n a)).
Lemma YdkX {F}(s:state 64 F)floor lo live kinds n:YhG s floor lo live kinds ->live n ->Yu4(kinds n) ->exists key len,memory s(n+n2w 32)%w=panSem.Word key/\memory s(n+n2w 40)%w=panSem.Word len/\YrH s floor lo live kinds key len.
Proof.
intros(Sep&Up)In Pb;destruct(Sep n In Pb)as(key&len&P&L&Sl&Dj).
exists key,len;split;[exact P|split;[exact L|split;[exact Sl|split;[exact Dj|exact(Up n In Pb key len P L)]]]].
Qed.
  Lemma YdkY {F}(s t:state 64 F)floor lo live kinds key len:floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s -> (forall a,memory t a<>memory s a ->YxJ live kinds a \/floor<=w2n a) ->YrH s floor lo live kinds key len ->YrH t floor lo live kinds key len.
Proof.
intros Cap D Be W(Sl&Dj&Up);split;[exact(Ydjz s t key len floor live kinds Cap D Be W Sl Dj)|exact(conj Dj Up)].
Qed.
Lemma YdkZ {F}(s t:state 64 F)floor lo live kinds:floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s -> (forall a,memory t a<>memory s a ->YxJ live kinds a \/floor<=w2n a) -> (forall n,live n ->Yu4(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w/\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w) ->YhG s floor lo live kinds ->YhG t floor lo live kinds.
Proof.
intros Cap D Be W H(Sep&Up);split;[exact(Ydk0 s t floor live kinds Cap D Be W H Sep)|].
intros n In Pb key len P L;destruct(H n In Pb)as(H32&H40);rewrite H32 in P;rewrite H40 in L;exact(Up n In Pb key len P L).
Qed.
  Lemma Ydka {F}(s t:state 64 F)(hp next:word 64)lo live kinds more ks key len:aligned 3 hp ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->YrH s(w2n hp)lo live kinds key len ->YrH t(w2n next)lo more ks key len.
Proof.
intros Al G D Be Old Fresh Same(Sl&Dj&Up).
destruct(Ydjv s t hp next key len live kinds more ks Al G D Be Old Fresh Same Sl Dj)as(Sl' &Dj').
exact(conj Sl'(conj Dj' Up)).
Qed.
Lemma Ydkb {F}(s t:state 64 F)(hp next:word 64)lo live kinds more ks:aligned 3 hp ->w2n hp<=w2n next ->YjO(w2n hp)live kinds ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) -> (forall n,more n ->~live n ->Yu4(ks n) ->exists key len,memory t(n+n2w 32)%w=panSem.Word key/\memory t(n+n2w 40)%w=panSem.Word len/\ YrH t(w2n next)lo more ks key len) ->YhG s(w2n hp)lo live kinds ->YhG t(w2n next)lo more ks.
Proof.
intros Al G Blocks D Be Old Fresh Same New Paths.
pose proof(w2n_lt hp)as HpL.
assert(Hd:forall n o,live n ->Yu4(kinds n) ->o<=40 ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Pb O;pose proof(proj1 Blocks n In)as Fit.
assert(48<=Yc6(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
apply Old;rewrite Yq by lia;lia. }
split.
- intros n Mn Pb;destruct(classical_dec(live n))as[In|Out].
+rewrite Same in Pb by exact In.
destruct(YdkX s(w2n hp)lo live kinds n Paths In Pb)as(key&len&P&L&Ks).
destruct(Ydka s t hp next lo live kinds more ks key len Al G D Be Old Fresh Same Ks)as(Sl&Dj&_).
exists key,len;rewrite(Hd n 32 In Pb ltac:(lia)),(Hd n 40 In Pb ltac:(lia));exact(conj P(conj L(conj Sl Dj))).
+destruct(New n Mn Out Pb)as(key&len&P&L&Sl&Dj&_);exists key,len;exact(conj P(conj L(conj Sl Dj))).
- intros n Mn Pb key len P L;destruct(classical_dec(live n))as[In|Out].
+rewrite Same in Pb by exact In.
rewrite(Hd n 32 In Pb ltac:(lia))in P;rewrite(Hd n 40 In Pb ltac:(lia))in L.
exact(proj2 Paths n In Pb key len P L).
+destruct(New n Mn Out Pb)as(key' &len' &P' &L' &_&_&Up).
rewrite P in P';injection P' as<-;rewrite L in L';injection L' as<-;exact Up.
Qed.
  Lemma Ydkc {F}(s:state 64 F)floor lo live kinds key len off:floor<dimword 64 ->YrH s floor lo live kinds key len ->off<=w2n len ->YrH s floor lo live kinds(key+n2w off)%w(n2w(w2n len-off)).
Proof.
intros Cap(Sl&Dj&Up)Off.
assert(Sub:forall a,YNd(key+n2w off)%w(w2n(n2w(w2n len-off):word 64))a ->YNd key(w2n len)a).
{ intros a(i&I& ->);rewrite w2n_n2w,N.mod_small in I by(pose proof(w2n_lt len);lia).
exists(off+i);split;[lia|f_equal;rewrite<-word_add_n2w;word_ring]. }
split;[|split;[intros a C L;exact(Dj a(Sub a C)L)|intros a C;exact(Up a(Sub a C))]].
destruct Sl as[Z|S];[left;subst len;change(w2n(n2w 0:word 64))with 0 in Off|right;exact(YcES s key len floor off Cap S Off)].
assert(off=0)by lia;subst off;reflexivity.
Qed.
Lemma Ydkd {F}(s:state 64 F)floor lo live kinds key len pl:YrH s floor lo live kinds key len ->w2n pl<=w2n len ->YrH s floor lo live kinds key pl.
Proof.
intros(Sl&Dj&Up)Le.
assert(Sub:forall a,YNd key(w2n pl)a ->YNd key(w2n len)a)by(intros a(i&I& ->);exists i;split;[lia|reflexivity]).
split;[|split;[intros a C L;exact(Dj a(Sub a C)L)|intros a C;exact(Up a(Sub a C))]].
destruct Sl as[Z|(Fit&Pre)].
- left;subst len;change(w2n(n2w 0:word 64))with 0 in Le;rewrite<-(n2w_w2n pl);f_equal;lia.
- right;split;[lia|intros j J;apply Pre;lia].
Qed.
  Lemma Ydke {F}(s t:state 64 F)(hp next:word 64)lo live kinds k:aligned 3 hp ->w2n hp+Yc6 k<=w2n next ->YjO(w2n hp)live kinds ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a<w2n hp ->memory t a=memory s a) -> (Yu4 k ->exists key len,memory t(hp+n2w 32)%w=panSem.Word key/\memory t(hp+n2w 40)%w=panSem.Word len/\ YrH s(w2n hp)lo live kinds key len) ->YhG s(w2n hp)lo live kinds ->YhG t(w2n next)lo(fun x=>live x \/x=hp)(Ygy kinds hp k).
Proof.
intros Al Room Blocks D Be Below New Paths.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Below;lia).
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
assert(Same:forall n,live n ->Ygy kinds hp k n=kinds n).
{ intros n I;unfold Ygy;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YkQ(kinds hp));lia|reflexivity]. }
apply(Ydkb s t hp next lo live kinds _ _ Al ltac:(pose proof(YkQ k);lia)Blocks D Be Old Fresh Same);[|exact Paths].
intros n[I| ->]Out Pb;[contradiction|].
unfold Ygy in Pb;destruct(decide(hp=hp))as[_|No];[|contradiction].
destruct(New Pb)as(key&len&P&L&Ks);exists key,len;split;[exact P|split;[exact L|]].
exact(Ydka s t hp next lo live kinds _ _ key len Al ltac:(pose proof(YkQ k);lia)D Be Old Fresh Same Ks).
Qed.
Theorem Ydkf {F}(start s t:state 64 F)h hp out sec live kinds nib nlen vp vl ret lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->YnO s h hp out sec live kinds ->YB1 hp h kinds live vp vl ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YhG s(w2n hp)lo live kinds ->YrH s(w2n hp)lo live kinds nib nlen ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->YhG t(w2n(Yac hp(n2w 64)))lo(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block).
Proof.
intros M B At Pool V Ni Nl Vp Vn Paths Ks E.
destruct(YN3 start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp' &Ptr&HBase&HLim&HAl).
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_);unfold Yn in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(YdkL start s t h hp out sec live kinds nib nlen vp vl ret M B At Pool V Ni Nl Vp Vn E)as(_&_&Below&Pool').
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcKb s t hp nib nlen vp vl ret C Ptr HLim Ni Nl Vp Vn E)as(K32&K40).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Be&_).
pose proof Pool' as(_&_&_&_&_&_&Blocks' &_).
apply(Ydke s t hp _ lo live kinds leaf_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold Ygy in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros _;exists nib,nlen;exact(conj K32(conj K40 Ks)).
Qed.
Theorem Ydkg {F}(start s t:state 64 F)h hp out sec live kinds ret lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_branch)s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->YhG t(w2n(Yac hp(n2w 176)))lo(fun x=>live x \/x=hp)(Ygy kinds hp branch_block).
Proof.
intros M B At Pool Paths E.
destruct(YN3 start s(Yh guestFn_node_new_branch)M B eq_refl At)as(hp' &Ptr&HBase&HLim&HAl).
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_);unfold Yn in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(YdkM start s t h hp out sec live kinds ret M B At Pool E)as(_&_&Below&_&Pool').
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Be&_).
pose proof Pool' as(_&_&_&_&_&_&Blocks' &_).
apply(Ydke s t hp _ lo live kinds branch_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold Ygy in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros[Pb|Pb];discriminate Pb.
Qed.
Theorem Ydkh {F}(start s t:state 64 F)h hp out sec live kinds nib len child ret lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->YnO s h hp out sec live kinds ->YfX live child ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->YhG s(w2n hp)lo live kinds ->YrH s(w2n hp)lo live kinds nib len ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->YhG t(w2n(Yac hp(n2w 56)))lo(fun x=>live x \/x=hp)(Ygy kinds hp extension_block).
Proof.
intros M B At Pool Ch Ni Nl Nc Paths Ks E.
destruct(YN3 start s(Yh guestFn_node_new_ext)M B eq_refl At)as(hp' &Ptr&HBase&HLim&HAl).
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_);unfold Yn in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(YdkT start s t h hp out sec live kinds nib len child ret M B At Pool Ch Ni Nl Nc E)as(Ret&_&Below&Pool').
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YdkS s t nib len child ret C Ni Nl Nc E)as(q&Rq&_&_&K32&K40&_).
rewrite Ret in Rq;injection Rq as<-.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Be&_).
pose proof Pool' as(_&_&_&_&_&_&Blocks' &_).
apply(Ydke s t hp _ lo live kinds extension_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold Ygy in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros _;exists nib,len;exact(conj K32(conj K40 Ks)).
Qed.
  Lemma Ydki {F}(s t:state 64 F)(hp n:word 64)lo live kinds(os:list N):YjO(w2n hp)live kinds ->live n ->(forall o,List.In o os ->o+8<=Yc6(kinds n) /\(Yu4(kinds n) ->o<>32/\o<>40)) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a<>memory s a ->exists o,List.In o os/\a=(n+n2w o)%w) ->YhG s(w2n hp)lo live kinds ->YhG t(w2n hp)lo live kinds.
Proof.
intros Blocks In Os D Be W Paths;pose proof(w2n_lt hp)as HpL.
assert(Os1:forall o,List.In o os ->o+8<=Yc6(kinds n))by(intros o I;exact(proj1(Os o I))).
pose proof(Ydk5 hp n live kinds os(memory s)(memory t)Blocks In Os1 W)as Field.
apply(YdkZ s t(w2n hp)lo live kinds HpL D Be);[|intros k Ik Pb|exact Paths].
- intros a Ch;left;destruct(W a Ch)as(o&I& ->);exists n;split;[exact In|].
pose proof(proj1 Blocks n In);pose proof(Os1 o I);rewrite Yq by lia;lia.
- assert(R:48<=Yc6(kinds k))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Field;try exact Ik;try lia;(destruct(decide(k=n))as[->|Ne];[right;intro I;destruct(Os _ I)as(_&AB);destruct(AB Pb);lia|now left]).
Qed.
End QamA.
Module QamB.
Import Base.
Import words.
Import panSem.
Import Qali Qalg QaQ QamA Qaa QAr.
Open Scope N_scope.
Theorem Ydkj {F}(s t:state 64 F)h hp next out root sec live kinds region writes:YjO(w2n hp)live kinds ->YhG s(w2n hp)region live kinds ->Ywz writes(memory s)(memory t) ->YiR(cells(YQk h hp kinds live))writes ->YnN t h next out root sec live kinds ->YhG t(w2n next)region live kinds.
Proof.
intros Blocks(_&Region)Change Nodes End;split.
- destruct End as(_&_&_&_&_&_&_&_&_&_&_&Sep&_);exact Sep.
- intros n In K key len P L;assert(Header:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off O;apply Change;intro Hit;refine(Nodes _ _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Bound;destruct K as[E|E];rewrite E in Bound|-*;cbn[Yc6]in Bound|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Header 32(or_introl eq_refl))in P;rewrite(Header 40(or_intror eq_refl))in L;exact(Region n In K key len P L).
Qed.
End QamB.
Module QamC.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qali Qalj Qalk Qalr QaQ QGF Qalg Qaa QAr Qae QN QT QU.
Open Scope N_scope.
Import QamA QamB.
Theorem Ydkk {F}(s t:state 64 F)h hp out root sec live kinds dst ret region:code s=Yi ->Ya s(strlit "out")dst ->w2n dst+134<=dimword 64 ->YnN s h hp out root sec live kinds ->YhG s(w2n hp)region live kinds ->Y4b s h hp root sec live kinds(fun a=>w2n dst<w2n a+8/\w2n a<w2n dst+110) ->evaluate(Yh guestFn_encode_account,s)=(Some(panSem.Return ret),t) ->YnN t h hp out root sec live kinds/\YhG t(w2n hp)region live kinds/\exists n,1<=n<=110/\ret=ValWord(n2w n).
Proof.
intros C Dest Room Graph Zone(Nodes&Handle&Slices)Run.
pose proof Graph as(Hp&Hash&Size&Low&Above&_&Blocks&_&_&_&_&_&Keys).
assert(Cap:w2n out+32<=dimword 64)by(unfold Yg2 in Low;pose proof(w2n_lt h);lia).
destruct(YdjZ s t dst ret C Dest Room ltac:(intros scratch Binding;change(FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch))in Binding;rewrite Hash in Binding;injection Binding as<-;exact Cap)Run)as(scratch&Binding& (Globals&Words) &Width).
change(FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch))in Binding;rewrite Hash in Binding;injection Binding as<-.
set(writes:=fun a:word 64=>(w2n dst<w2n a+8/\w2n a<w2n dst+110) \/w2n a<Yg2 out).
assert(Changed:Ywz writes(memory s)(memory t)).
{ intros a Safe;apply Words;unfold writes,Yg2 in Safe;lia. }
assert(Nc:YiR(cells(YQk h hp kinds live))writes).
{ intros a A[Buf|Small];[exact(Nodes a A Buf)|].
destruct A as(n&In&L&R);specialize(Above n In);lia. }
assert(End:YnN t h hp out root sec live kinds).
{ refine(Ydih s t h hp hp out root sec live kinds _ _ writes Graph _(N.le_refl _)_ Run Changed Nc _ _).
- unfold Yn in*;now rewrite Globals.
- now rewrite Globals.
- intros a A[Buf|Small];[exact(Handle a A Buf)|].
destruct A as[->| ->];[lia|rewrite Yq in Small by(pose proof(w2n_lt hp);lia);lia].
- intros a A[Buf|Small];[exact(Slices a A Buf)|].
destruct A as(n&key&len&In&Pb&P&L&Cell);pose proof(Keys n In Pb key len P L a Cell);lia.
}
split;[exact End|split;[|exact Width]].
exact(Ydkj s t h hp hp out root sec live kinds region writes Blocks Zone Changed Nc End).
Qed.
End QamC.
Module QamD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qali QaQ QAr.
Open Scope N_scope.
Import Ast.
Import QN QT.
Import alignment.
Import panLang.
Import panProps.
Import Qall Qr8 QJ Qalk Qad.
Local Opaque evaluate Yi.
Local Example account_decl:FLOOKUP Yi(strlit "encode_account")=Some( [(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One); (strlit "code_hash",One);(strlit "out",One)],(Yh guestFn_encode_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example alloc_decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Import Qaln Qalh QamC QamB QamA.
Theorem Ydkl {F}(s t last:state 64 F)h hp out root sec live kinds key a als art val args body ls rt ret region:code s=Yi ->w2n hp<=w2n Yy ->aligned 3 hp ->YnN s h hp out root sec live kinds ->YhG s(w2n hp)region live kinds ->QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->let bound:=set_var key val(set_locals(locals s)t)in List.nth_error args 4=Some(Var Local key) ->QJ.entry_call bound(strlit "encode_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->val=ValWord hp/\YnN last h(Yac hp(n2w 128))out root sec live kinds/\ YhG last(w2n(Yac hp(n2w 128)))region live kinds/\exists bytes,1<=bytes<=110/\ret=ValWord(n2w bytes) /\ YB1(Yac hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al Graph Zone Alloc Run bound Arg Enter Enc.
destruct(YdG s _ _ a als art _ _ _ 0%nat _ _ C Alloc alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as<-.
set(en:=set_locals als(dec_clock s))in*.
destruct(Ydij en t h hp out root sec live kinds _ val C Lim Narg Graph Run)as(Return&Fit&New&_).
pose proof(Ydik en t h hp out root sec live kinds _ val C Lim Al Narg Graph Run)as(Nodes&Hdr&Paths).
assert(Cb:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(YdG bound _ args body ls rt _ _ _ 4%nat _ _ Cb Enter account_decl eq_refl Arg)as(dst& -> &E&Dst).
change(FLOOKUP(locals s|+ (key,val))key=Some(ValWord dst))in E;rewrite FLOOKUP_UPDATE in E;destruct(decide(key=key))in E;[rewrite Return in E;injection E as<-|contradiction].
set(z:=set_locals ls(dec_clock bound))in*.
assert(Away:Y4b z h(Yac hp(n2w 128))root sec live kinds(fun addr=>w2n hp<w2n addr+8/\w2n addr<w2n hp+110)).
{ split;[intros addr In(W&_);exact(Nodes addr In W)|split].
- intros addr In(W&_);exact(Hdr addr In W).
- intros addr In(W&_);exact(Paths addr In W). }
assert(Room:w2n hp+134<=dimword 64)by(assert(w2n Yy+134<dimword 64)by(vm_compute;reflexivity);lia).
destruct(Yd8 en t _ val C Narg Run)as(base&_&_&_&_&Mem&_).
assert(After:YhG z(w2n(Yac hp(n2w 128)))region live kinds).
{ destruct Graph as(_&_&_&_&_&_&Blocks&_).
refine(Ydkj en z h hp _ out root sec live kinds region(fun _=>False)Blocks Zone _ _ New).
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad. }
destruct(Ydkk z last h _ out root sec live kinds hp ret region Cb Dst Room New After Away Enc)as(End&ZoneEnd&used&Width&Ret).
split;[exact Return|split;[exact End|split;[exact ZoneEnd|]]].
exists used;split;[exact Width|split;[exact Ret|]].
apply(Ydiu en t h hp out root sec live kinds _ val _ C Lim Al Narg Graph Run).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 128:word 64))with 128;lia.
Qed.
End QamD.
Module QamE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qca SiteTracker QJ Qaq QT.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydkm(p:prog 64):option(list(exp 64)):=match p with DecCall _ _ f args _|Call _ f args=>if bool_decide(f=strlit "encode_account")then Some args else None|_=>None end.
Definition Ydkn p:=match Ydkm p with None=>true|_=>false end.
Definition alloc128 sh f(args:list(exp 64)):=match sh,args with One,[Const n]=>bool_decide(f=strlit "alloc") && (w2n n=?128)%N|_,_=>false end.
Definition Ydko key(xs:list(exp 64)):=match List.nth_error xs 4 with|Some(Var Local x)=>bool_decide(x=key)|_=>false end.
Lemma Ydkp sh f args:alloc128 sh f args=true ->sh=One/\f=strlit "alloc" /\args=[Const(n2w 128)].
Proof.
destruct sh;try discriminate;destruct args as[|a rest];[discriminate|].
destruct a;try discriminate;destruct rest;[|discriminate].
cbn[alloc128];intros H;apply andb_true_iff in H as(F&N).
apply bool_decide_spec in F;apply N.eqb_eq in N.
split;[reflexivity|split;[exact F|]];rewrite<-N,n2w_w2n;reflexivity.
Qed.
Lemma Ydkq key xs:Ydko key xs=true ->List.nth_error xs 4=Some(Var Local key).
Proof.
unfold Ydko;destruct(List.nth_error xs 4)as[e|];[|discriminate].
destruct e;try discriminate;destruct v;try discriminate;intro E;apply bool_decide_spec in E;now subst.
Qed.
Definition Ydkr(p:prog 64):bool:=match p with|Seq l r|If _ l r=>Ydkn l&&Ydkn r|While _ b|Dec _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>Ydkn b|DecCall key sh f args b=>match Ydkm b with None=>true|Some xs=>alloc128 sh f args&&Ydko key xs end|_=>true end.
Example replay_enc_parents:forallb Ydkr(subs replay)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydks {F}(en caller:state 64 F)site xs:lreach replay en site caller ->YJ site(strlit "encode_account")xs ->exists s key a ls rt val t,lreach replay en(DecCall key One(strlit "alloc")[Const(n2w 128)]site)s/\ QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a ls rt/\ evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\ caller=set_var key val(set_locals(locals s)t) /\List.nth_error xs 4=Some(Var Local key).
Proof.
intros Path Here.
assert(E:Ydkm site=Some xs)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(Root:Ydkm replay=None)by reflexivity.
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
pose proof(proj1(forallb_forall _ _)replay_enc_parents p(lreach_sub _ _ _ _ Prior))as Check.
destruct Edge;cbn[Ydkr]in Check;unfold Ydkn in Check.
- rewrite E in Check;discriminate.
- rewrite E in Check;discriminate.
- apply andb_true_iff in Check as[_ R];rewrite E in R;discriminate.
- destruct(negb _)in E;apply andb_true_iff in Check as[L R];[rewrite E in L|rewrite E in R];discriminate.
- rewrite E in Check;discriminate.
- discriminate E.
- rewrite E in Check;discriminate.
- rewrite E in Check;apply andb_true_iff in Check as[Binding Arg].
apply Ydkp in Binding as(-> & -> & ->).
exists s,key,body,ls,rt,val,u;repeat split;try assumption;now apply Ydkq.
Qed.
Import Parameters.
Import QG Qlc Qf7 Qmo Qav QiB.
Definition Y9g(p:prog 64):=match p with|DecCall _ sh f xs _=>alloc128 sh f xs|_=>false end.
Example account_alloc_checked:forallb(YaD Y9g writer_family)(functions guestAst)=true/\ forallb(YaD Y9g Ykd)(functions guestAst)=true/\ excludes_site Y9g Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QamE.
Module QamF.
Import Base Classical.
Import panLang.
Import panSem.
Import SiteTracker.
Fixpoint inside_mark(mark target:prog 64->bool)(p:prog 64):bool:=if mark p then true else negb(target p) &&match p with|Seq a b|If _ a b=>inside_mark mark target a&&inside_mark mark target b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>inside_mark mark target b|_=>true end.
Theorem Y5H {F} mark target root(en s:state 64 F)p:inside_mark mark target root=true ->lreach root en p s ->target p=true ->exists q t,mark q=true/\lreach root en q t/\lreach q t p s.
Proof.
intros Check At Is.
assert(Track:inside_mark mark target p=true \/exists q t,mark q=true/\lreach root en q t/\lreach q t p s).
{ clear Is;induction At as[|a x b y Prior IH Edge];[now left|].
destruct IH as[Pass|(q&t&Name&Visit&Tail)].
2:{ right;exists q,t;exact(conj Name(conj Visit(lrs _ _ _ _ _ _ Tail Edge))). }
destruct(mark a)eqn:Hit.
{ right;exists a,x;split;[exact Hit|split;[exact Prior|exact(lrs _ _ _ _ _ _(lr0 _ _)Edge)]]. }
left;pose proof Pass as Full;destruct Edge;cbn[inside_mark]in Pass;rewrite Hit in Pass;apply andb_true_iff in Pass as(_&Body).
- exact Body.
- apply andb_true_iff in Body;tauto.
- apply andb_true_iff in Body;tauto.
- apply andb_true_iff in Body;destruct(negb _);tauto.
- exact Body.
- exact Full.
- exact Body.
- exact Body. }
destruct Track as[Pass|Done];[|exact Done].
destruct(mark p)eqn:Hit;[exists p,s;exact(conj Hit(conj At(lr0 _ _)))|].
destruct p;cbn[inside_mark]in Pass;rewrite Hit,Is in Pass;discriminate.
Qed.
End QamF.
Module QamG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamE QamD Qalh Qali Qad QU Qae QJ SiteTracker Qca Qe0 Qjy QamF QG QY QxW Qlc QQ QT Qaf.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition account_insert_site addr buf len:prog 64:=Call(Some(None,None))(strlit "mpt_set") [loc "state_mpt";addr;Const(n2w 20);Var Local buf;Var Local len].
Local Definition account_target(p:prog 64):=match p with|Call _ f[Var Local k;_;_;Var Local b;Var Local n]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "state_mpt") |_=>false end.
Local Definition encoder_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_account")|_=>false end.
Local Example marked_encoders:inside_mark encoder_mark account_target replay=true.
Proof. vm_compute;reflexivity. Qed.
Import QamA QGF.
Theorem Ydkt {F}(start en caller:state 64 F)addr buf len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en(account_insert_site addr buf len)caller ->exists s site hp,lreach replay en(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)s/\Yn s hp/\ forall h out root sec live kinds region,Ya s(strlit "state_mpt")h ->YnN s h hp out root sec live kinds ->YhG s(w2n hp)region live kinds ->exists bytes,1<=bytes<=110/\Ya caller buf hp/\Ya caller len(n2w bytes) /\ Ya caller(strlit "state_mpt")h/\ YnN caller h(Yac hp(n2w 128))out root sec live kinds/\ YhG caller(w2n(Yac hp(n2w 128)))region live kinds/\ YB1(Yac hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros M Base Visit Hit.
destruct(Y5H encoder_mark account_target replay en caller _ marked_encoders Hit eq_refl)as(q&u&Mark&At&Route).
assert(Seen:List.In q(List.filter encoder_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
let two:=eval vm_compute in(List.filter encoder_mark(subs replay))in change(List.In q two)in Seen.
destruct Seen as[<-|[<-|[]]].
all:destruct(lreach_first _ _ _ _ Route)as[(Bad&_)|(next&st&Edge&Tail)];try discriminate Bad;inversion Edge;subst;destruct(YGb _ _ _ _ _ _ Tail)as(E& ->);injection E as Ea Eb El;subst addr buf len;match type of At with lreach _ _ ?site _=>destruct(Ydks en u site _ At(conj eq_refl eq_refl))as(s&key&a&als&art&ptr&t&Parent&Alloc&Returns& -> &Operand)end;cbn in Operand;injection Operand as<-;pose proof(reached_trans _ _ _ _ _ _ Visit(Y8 _ _ _ _ Parent))as Reach;destruct account_alloc_checked as(W&I&Init);match type of Parent with lreach _ _ ?parent _=>destruct(YCP Y9g W I Init eq_refl eq_refl start s parent M Base eq_refl Reach)as(hp&Heap&_&Lim&Al)end;do 3 eexists;split;[exact Parent|split;[exact Heap|]];intros h out root sec live kinds region Handle Graph Zone;match goal with|Enter:QJ.entry_call _ _ ?xs ?body ?ls ?rt,Run:evaluate(?body,_)=(Some(panSem.Return ?rv),?last) |- _=>destruct(Ydkl s t last h hp out root sec live kinds _ a als art ptr xs body ls rt rv region(YN _ _(proj1 M)_ _ Reach)Lim Al Graph Zone Alloc Returns eq_refl Enter Run)as(Ptr&GraphEnd&ZoneEnd&bytes&Width&Ret&Value)end;exists bytes;split;[exact Width|];split;[|split;[|split;[|exact(conj GraphEnd(conj ZoneEnd Value))]]];unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;first[exact Handle|now rewrite Ptr|now rewrite Ret].
Qed.
Theorem Ydku {F}(start en caller:state 64 F)addr buf len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en(account_insert_site addr buf len)caller ->exists s site hp,lreach replay en(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)s/\Yn s hp/\ forall h out root sec live kinds,Ya s(strlit "state_mpt")h ->YnN s h hp out root sec live kinds ->exists bytes,1<=bytes<=110/\Ya caller buf hp/\Ya caller len(n2w bytes) /\ Ya caller(strlit "state_mpt")h/\ YnN caller h(Yac hp(n2w 128))out root sec live kinds/\ YB1(Yac hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros M B Visit Site.
destruct(Ydkt start en caller addr buf len M B Visit Site)as(s&site&hp&At&Heap&Value).
exists s,site,hp;split;[exact At|split;[exact Heap|]];intros h out root sec live kinds H Graph.
assert(Zone:YhG s(w2n hp)(Yg2 out)live kinds).
{ destruct Graph as(_&_&_&_&_&_&_&_&_&_&_&Paths);exact Paths. }
destruct(Value h out root sec live kinds(AboveAddress(Yg2 out))H Graph Zone)as(n&Width&Ptr&Len&Handle&End&_&Safe).
exists n;exact(conj Width(conj Ptr(conj Len(conj Handle(conj End Safe))))).
Qed.
End QamG.
Module QamH.
Import Base.
Import words.
Import panSem.
Import Qalj.
Open Scope N_scope.
  Definition Ydkv {F}(s t:state 64 F)(hp:word 64)live kinds more ks:Prop:=forall a,Ydig t more ks a ->Ydig s live kinds a \/w2n hp<=w2n a.
End QamH.
Module QamI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN QPA QOx Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QMe QQY QQ2 Qan QaQ QgF Qaa QKX.
Import Parameters.
Import Qwi QoR QgM.
Import QaX QAT QbX QvA QGF Qa4 Qwi QaL7 QAr QaLz QaLx.
Import alignment.
Import QOx Qali Qae Qalg Qalh Qam6 QamH.
Theorem Ydkw {F}(start st before:state 64 F)handle hp out root sec live kinds vp vn:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")handle ->YnN st handle hp out root sec live kinds ->YB1 hp handle kinds live vp vn ->child_run setter_body st YQ2 before ->Ya before(strlit "m")handle/\exists next len,YnN before handle next out root sec live kinds/\ YB1 next handle kinds live vp vn/\ FLOOKUP(locals before)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len]) /\ Yg2 out<=w2n hp/\aligned 3 hp/\YcKX before(w2n next)live kinds hp len/\ w2n hp<=w2n next/\Ydkv st before hp live kinds live kinds.
Proof.
intros M B Site Hm(Hp&Out&Room&Low&Above&Apart&Blocks&Floor&Mem&Handle&Valid&Paths&Keys)Value Edge.
destruct(YcFV start st M B Site)as(h&n&Ptr&Lim&K&Fit);unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YcFq start st setter_body M B eq_refl Site)as(Layout&o&_&Output&x&X&Span).
rewrite Out in Output;injection Output as<-;rewrite Hp in X;injection X as<-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YcFt entry z hp n val YcZ YcY YG out)as Transfer.
destruct(YcGO handle root sec hp out Room Low)as(Fh&Ph).
assert(Wf:owned_below(YQk handle hp kinds live)hp/\YzR(YQk handle hp kinds live)YcZ YcY out).
{ destruct(Ydia hp kinds live out Blocks Above)as(Fd&Pd);split;[exact Fd|exact Pd]. }
destruct Wf as(Fw&Pw).
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fh Ph Handle Exec)as HandZ.
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fw Pw Mem Exec)as MemZ.
destruct(YcEh entry z hp n val C Hp Lim En Fit Exec)as(hashed&More& (Ret&Next&NextCap&Slice) &_).
pose proof(YbU(strlit "mpt_hash_scratch")_(YbM _ 16)_(proj2 key_preserves_workspaces)entry z _ C Exec)as HashG.
destruct(YcFU start st setter_body M B eq_refl Site)as(actual&HH&_&_&Al);rewrite Hp in HH;injection HH as<-.
assert(Window:forall a,Yg2 out<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory st a).
{ intros a Lo Hi;set(frame:=Yjx a(memory st a)).
assert(Foot:owned_below frame hp)by(intros x0 ->;exact Hi).
assert(Safe:YzR frame YcZ YcY out).
{ apply YcGN;intros x0 ->;exact Lo. }
exact(Transfer frame C Hp Lim En Fit Layout Out OutBound Foot Safe eq_refl Exec). }
set(next:=Yac hp(n2w(2*key_words hashed n)))in*.
destruct(YcKg entry z(Yg2 out)hp(w2n next)kinds live _ _ Al ltac:(lia)Blocks Above Paths Keys Exec Window)as(New&High).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm|].
exists next,(n2w(2*key_words hashed n));split.
2:{ split;[apply(YdkE hp next handle kinds kinds live live vp vn Value);auto;lia|].
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ret;reflexivity|].
split;[lia|split;[exact Al|split]].
- apply(YcKY _(w2n hp));[lia|exact Al|apply w2n_lt|exact Blocks|exact Slice].
- split;[lia|];intros addr(nd&sk&l&In&Kind&P&L&Cell);left;exists nd,sk,l.
assert(Field:forall off,off=32 \/off=40 ->memory z(nd+n2w off)%w=memory st(nd+n2w off)%w).
{ intros off Off;apply Window;pose proof(proj1 Blocks nd In)as Bound;pose proof(Above nd In);destruct Kind as[E|E];rewrite E in Bound;cbn[Yc6]in Bound;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory z(nd+n2w 32)%w=panSem.Word sk)in P;change(memory z(nd+n2w 40)%w=panSem.Word l)in L;rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L;auto. }
change(YnN z handle next out root sec live kinds).
split;[exact Next|split;[rewrite HashG;exact Out|]].
split;[lia|split;[exact Low|split;[exact Above|split;[exact Apart|]]]].
split;[destruct Blocks as(Fits&Sep);split;[intros n0 In;specialize(Fits n0 In);lia|exact Sep]|split;[exact Floor|]].
split;[apply(Ydic handle hp);[lia|exact MemZ]|exact(conj HandZ(conj Valid(conj New High)))].
Qed.
End QamI.
Module QamJ.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qar Qad Qax Qaa Qa13 Qa16 Qa74 Qa19 QdS Qa15 Qsg Qa7 Ql0 QaWZ QyP Qa72 QaKZ Q5o QaWa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma length_field_write {F}(s t:state 64 F)q writes len program out:List.Forall(fun x:N*word 64=>fst x<dimword 64)writes -> (forall old,offset_value writes 56 old=panSem.Word len) ->store_trace s q(Yus q)writes program ->evaluate(program,s)=(Some(panSem.Return out),t) ->memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(YaAQ s s t _ _ _ _ out eq_refl Trace Run)as(_&_&Writes).
rewrite Writes,YXF;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma descriptor_field_write {F}(s t:state 64 F)q writes arr program out:List.Forall(fun x:N*word 64=>fst x<dimword 64)writes -> (forall old,offset_value writes 24 old=panSem.Word arr) ->store_trace s q(Yus q)writes program ->evaluate(program,s)=(Some(panSem.Return out),t) ->memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros Fits Arr Trace Run.
destruct(YaAQ s s t _ _ _ _ out eq_refl Trace Run)as(_&_&Writes).
rewrite Writes,YXF;[apply Arr|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma Ydkx {F}(s t:state 64 F)hp fp sp br arr ptr len out:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "br")br ->Ya s(strlit "arr")arr ->Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->exists q,out=Yus q/\ memory t(q+n2w 16)%w=panSem.Word br/\memory t(q+n2w 24)%w=panSem.Word arr/\memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros C Ptr O Br Arr P N Run.
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec2")(ValWord q)(set_locals(locals s)z)in w2n q+88<=dimword 64 ->evaluate(Y93(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->out=Yus q/\ (memory u(q+n2w 16)%w=panSem.Word br/\memory u(q+n2w 24)%w=panSem.Word arr/\memory u(q+n2w 56)%w=panSem.Word len) /\ forall a,Yym q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:Ya entry(strlit "rec2")q/\Ya entry(strlit "br")br/\ Ya entry(strlit "arr")arr/\Ya entry(strlit "p")ptr/\Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
destruct Keys as(Q&B&A&Ps&Ns).
destruct(YaAY entry u q br arr ptr len out Q B A Ps Ns Fit Tail)as(Val&_&_&Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(YaFK entry u q br arr ptr len out Q B A Ps Ns Tail).
- split;[exact(descriptor_field_write entry u q(YaAR br arr ptr len)arr _ out ltac:(repeat constructor)ltac:(reflexivity) (YaAT _ _ _ _ _ _ Q B A Ps Ns)Tail)|].
exact(length_field_write entry u q(YaAR br arr ptr len)len _ out ltac:(repeat constructor)ltac:(reflexivity) (YaAT _ _ _ _ _ _ Q B A Ps Ns)Tail). }
destruct(YaHG(strlit "rec2")s t hp fp sp out _ C Ptr O Ready Run)as(q&u&Val&Mem&Slots&_).
exists q;rewrite Mem;exact(conj Val Slots).
Qed.
Theorem Ydky {F}(s t:state 64 F)hp fp sp arr ptr len lo hi out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "arr")arr ->w2n arr+272<=w2n hp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->Yrp s arr 17 lo hi ->evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->exists q,out=Yus q/\Ycmo t q arr 17 lo hi/\ memory t(q+n2w 16)%w=panSem.Word hp/\ memory t hp=panSem.Word(n2w 3) /\ (forall i,1<=i<22 ->memory t(hp+n2w(8*i))%w=panSem.Word(n2w 0)) /\memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros M Ptr O A Space P N Rows Run.
pose proof(Yb7g s t hp fp sp arr ptr len out M Ptr O A P N Run)as Older.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&br&z&u& [= <-] &L&Alloc&Tail& ->).
assert(Lookup:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Lookup in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Alloc with evaluate(_,?st)=_=>set(input:=st)in*end.
assert(Al:aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(YaGj input z hp _(proj1 M)(proj1 Ptr)(proj1(proj2 O))Al Alloc)as Fresh.
destruct(YcER input z hp _(proj1 M)(proj1 Ptr)(proj1(proj2 O))Al Alloc)as(Tag&Zero).
destruct(YaFu input z hp fp sp 176 _ Ptr O Fresh)as(Pt&Ot).
destruct Fresh as(-> &Room&_&_&_).
match type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Keys:Ya entry(strlit "br")hp/\Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")ptr/\Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
destruct Keys as(B&Arr&Ps&Ns).
assert(Code:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)).
destruct(Ydkx entry u _ fp sp hp arr ptr len out Code Pt Ot B Arr Ps Ns Tail)as(q&Val&Node&Desc&Len56).
pose proof(Yb7f entry u _ fp sp hp arr ptr len out Code Pt Ot Room B Arr Ps Ns Tail)as Keep.
exists q;split;[exact Val|split;[split|split;[exact Node|split;[|split]]]].
- exact Desc.
- exact(Ycmn s u arr 17 hp lo hi Older Space Rows).
- change(memory u hp=panSem.Word(n2w 3));rewrite Keep;[exact Tag|lia].
- intros i Index;change(memory u(hp+n2w(8*i))%w=panSem.Word(n2w 0));rewrite Keep.
+exact(Zero i ltac:(lia)).
+rewrite Yq by(pose proof(w2n_lt(Yac hp(n2w 176)));lia);lia.
- exact Len56.
Qed.
Theorem Ydkz {F}(s t:state 64 F)hp fp sp arr ptr len path plen flag lo hi out:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "arr")arr ->w2n arr+32<=w2n hp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]) ->Yrp s arr 2 lo hi ->evaluate(YaGz,s)=(Some(panSem.Return out),t) ->exists q,out=Yus q/\Ycmo t q arr 2 lo hi/\ memory t(q+n2w 8)%w=panSem.Word(n2w 1) /\memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros C Ptr O Arr Space P N Cn Rows Run.
pose proof(Yb7h s t hp fp sp arr ptr len path plen flag out C Ptr O Arr P N Cn Run)as Keep.
apply after_mpt_guard in Run;[|exact C].
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec")(ValWord q)(set_locals(locals s)z)in w2n q+88<=dimword 64 ->evaluate(Y93(strlit "rec"),entry)=(Some(panSem.Return out),u) ->out=Yus q/\ (memory u(q+n2w 24)%w=panSem.Word arr/\memory u(q+n2w 8)%w=panSem.Word(n2w 1) /\memory u(q+n2w 56)%w=panSem.Word len) /\ forall a,Yym q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:Ya entry(strlit "rec")q/\Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")ptr/\Ya entry(strlit "n")len/\ FLOOKUP(locals entry)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
destruct Keys as(Q&A&Ps&Ns&Word).
destruct(YaAZ entry u q arr ptr len path plen flag out Q A Ps Ns Word Fit Tail)as(Val&_&Tag&Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(descriptor_field_write entry u q(YaAS arr ptr len path plen)arr _ out ltac:(repeat constructor)ltac:(reflexivity) (YaAU _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail).
- split;[exact Tag|].
exact(length_field_write entry u q(YaAS arr ptr len path plen)len _ out ltac:(repeat constructor)ltac:(reflexivity) (YaAU _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail). }
destruct(YaHG(strlit "rec")s t hp fp sp out _ C Ptr O Ready Run)as(q&u&Val&Mem& (Field&Tag&Len56) &_).
exists q;split;[exact Val|split;[split|rewrite Mem;exact(conj Tag Len56)]].
- rewrite Mem;exact Field.
- exact(Ycmn s t arr 2 hp lo hi Keep Space Rows).
Qed.
End QamJ.
Module QamK.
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
Import QT QU QQ Qbe Qad QaIw QAr Qar.
Import Parameters.
Import Qar QAr QaM.
Import alignment.
Import Qar Qlc.
Import ProtectedGlobal.
Import QAT QdH QaM QaQ QAr.
Import finite_map alist.
Import QT QU QJ Qad QaQ QoR Qar QgM QaX QAT QQ QbX QaT.
Import SourceSemantics.
Import QAr QaQ.
Import panSem.
Import asm.
Import Qar QaWd QAr QaQ QT QiF Qad Qa7 QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 Qg2 QAr QaQ.
Import Base.
Import QtU QaWY Qa75 Qa16 Qa7 QaWZ Qab QaWy QaX3 Qa72 Q53 QdH Qg2 QaQ Qar Qad QT QU QQ QAr.
Import QaWj QaX5 QaWd Qalf QamJ.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Ydl0 {F}(t:state 64 F)(hp:word 64)(out:panSem.v 64)(size:word 64):Prop:= (forall node,out=panSem.RStruct[ValWord(n2w 0);ValWord node] ->node=n2w 0 \/w2n hp<=w2n node) /\ (forall q,out=Yus q ->memory t(q+n2w 56)%w=panSem.Word size/\ (memory t(q+n2w 8)%w=panSem.Word(n2w 2) ->forall br,memory t(q+n2w 16)%w=panSem.Word br ->w2n hp<=w2n br)).
Theorem Ydl1 {F}(s t:state 64 F)(hp fp sp input size:word 64)lo hi out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->Ydl0 t hp out size.
Proof.
intros M Arena Order P N Low High Upper Run.
destruct(Ycmm s t hp fp sp input size lo hi out M Arena Order P N Low High Upper Run)as[(Empty&End)|(count&entry&final&Map&Pointers&ArenaOrder&Size&Arr&Rows&Pe&Ne&Mem&G&Case)].
{ split;[intros node E;rewrite Empty in E;injection E as<-;now left|intros q E;rewrite Empty in E;unfold Yus in E;discriminate E]. }
destruct Case as[(-> &Pair)|(-> &Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=Yac hp(n2w 32))in*.
destruct(Yb7i entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)as(arm&end_arm&base&path&plen&flag&MappedArm&PtrArm&OrderArm&GrowArm&OldCells&A&Ps&Ns&Compact&GArm&MArm&Arm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(Ycmn entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(YaH0 arm end_arm out Arm)as[Leaf|Extension].
+destruct(decoded_leaf_cache arm end_arm base fp sp hp path plen flag input size lo hi out MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia)Compact Ps Ns Leaf)as(ptr&len&Answer&_).
split;[intros node E;rewrite Answer in E;injection E as<-;right;lia|intros q E;rewrite Answer in E;unfold Yus in E;discriminate E].
+destruct(Ydkz arm end_arm base fp sp hp input size path plen(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)as(record&Answer&Record&Tag8&Len56).
split;[intros node E;rewrite Answer in E;unfold Yus in E;discriminate E|].
intros q E;rewrite Answer in E;unfold Yus in E;injection E as<-.
split;[rewrite Mem,MArm;exact Len56|].
intros T8;rewrite Mem,MArm,Tag8 in T8;injection T8 as T8;discriminate T8.
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=Yac hp(n2w 272))in*.
change(w2n hp+272<=w2n base)in Size.
destruct(Ydky entry final base fp sp hp input size lo hi out Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record&Answer&Record&Link&Tag&Zeros&Len56).
split;[intros node E;rewrite Answer in E;unfold Yus in E;discriminate E|].
intros q E;rewrite Answer in E;unfold Yus in E;injection E as<-.
split;[rewrite Mem;exact Len56|].
intros _ br B;rewrite Mem,Link in B;injection B as<-;lia.
Qed.
End QamK.
Module QamL.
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
Import Parameters.
Import QaWj Qa1C Qa6w Qa1B Qa7 Q7F QaWb QaWa Qa1I QgX Q53 Qa0Y Qar Qa76 Qa18 QaWd QaWS QaQ QAr Qr9 QaVs QaVt Qae Qaa QT QQ QN QU QaC QaZ Qa72 QaWZ Qbg QaK QaO QbC QaWc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qalf QamK.
Local Lemma decode_arm_shape:YRu=DecCall(strlit "d") (Comb[One;One]) (strlit "_decode_step") [Var Local(strlit "db");Var Local(strlit "cur_p");Var Local(strlit "cur_n")]decode_tail.
Proof. reflexivity. Qed.
Local Lemma decoder_step_lookup:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)], (Yh guestFn__decode_step,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma step_same_frame(m:YxU)q f g:YKw m q f ->YKw m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn[YKw];try reflexivity.
- intros A(_&B&_);rewrite A in B;discriminate B.
- intros(_&A&_)B;rewrite A in B;discriminate B.
- intros(I&_&A) (J&_&B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.
Local Lemma install_preserves_word {F}(s t:state 64 F)q top frame name w:name<>YbB ->name<>strlit "slot" ->name<>YeL ->FLOOKUP(locals s)(strlit "d")=Some(Yus q) ->YKw(memory s)q frame ->w2n q+88<=dimword 64 ->Ya s YbB top ->Ya s name w ->evaluate(YaAA,s)=(None,t) ->Ya t name w.
Proof.
intros Top Slot Mode D Fields Fit T0 W Run.
destruct(Ya5 _ _ _ _ Run)as(u&Link&More).
destruct(Ya5 _ _ _ _ More)as(v&PutTop&More').
destruct(Ya5 _ _ _ _ More')as(z&Select&PutMode).
destruct(Ybr _ _ _ _ Link)as(L&_).
destruct(Yc5 _ _ _ _ PutTop)as(value&Value& ->).
cbn[eval]in Value;rewrite L,D in Value;injection Value as<-.
set(entry:=set_var YbB(ValWord q)u)in*.
assert(T:Ya entry YbB q)by apply YaS.
assert(M:forall a,a<>q ->memory entry a=memory s a).
{ intros a Other.
unfold entry;cbn[set_var set_locals memory].
assert(Addr:eval s(Op Add[YaA9;Const(n2w 0)])=Some(ValWord q)).
{ cbn[YaA9 eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(YbT s u _(Var Local YbB)q top Addr T0 Link))a Other). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
assert(Fields':YKw(memory entry)q frame).
{ destruct frame;cbn[YKw]in*;rewrite ?M by(apply Away;lia);exact Fields. }
rewrite(YaAD entry z q frame T Fields' Select)in PutMode.
destruct(Yc5 _ _ _ _ PutMode)as(value&_& ->).
apply(Yat _ YeL value name w ltac:(congruence)).
apply(Yat _(strlit "slot") (ValWord(YaAC frame))name w ltac:(congruence)).
unfold entry;apply(Yat _ YbB(ValWord q)name w ltac:(congruence)).
unfold Ya in*;rewrite L;exact W.
Qed.
Theorem decode_iteration_extras {F}(s t:state 64 F) (hp fp sp db originals top input size:word 64)n lo hi frames kinds live:Yro s hp fp sp top frames 1 ->YoM s db originals n lo hi ->w2n originals+16*n<=w2n hp ->active_witness_records s hp lo hi kinds live top frames ->separated_record_arrays(memory s)top frames kinds live ->Ykp s hp lo hi kinds live ->decoded_extras s live kinds ->Ya s(strlit "db")db ->Ya s(strlit "cur_p")input ->Ya s(strlit "cur_n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->evaluate(snd YhK,s)=(None,t) ->exists next scratch top' frames' mode ks more,w2n hp<=w2n next/\Yro t next fp scratch top' frames' mode/\ YoM t db originals n lo hi/\ active_witness_records t next lo hi ks more top' frames' /\ separated_record_arrays(memory t)top' frames' ks more/\ Ykp t next lo hi ks more/\ Ycmx(w2n hp)live more/\YO0 s t hp/\ (forall n0,live n0 ->ks n0=kinds n0) /\ (forall k w,k<>YbB ->k<>YeL ->k<>strlit "result" ->k<>strlit "slot" ->Ya s k w ->Ya t k w) /\ ((mode=0/\exists child,Ya t(strlit "result")child/\YfX more child) \/ (mode=2/\exists f,frames'=f::frames/\ (f=ExtensionFrame \/f=BranchFrame 0) /\Ya t(strlit "slot")(YaAC f))) /\decoded_extras t more ks.
Proof.
intros(M&Ptrs&Order&Top&Mode&Chain&Owners&_)Owned Size Rows Separated Forest Extras Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(YaHY s Mode),decode_arm_shape in Run.
destruct(Yhn _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&u&Args&L&Call&Tail&Exit).
rewrite(proj1 M)in L.
destruct(YaHX _ _ _ _(dec_clock s)z hp fp sp top frames val L M Ptrs Order Chain Owners Call)as(next&Grow&Post).
cbn[extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as<-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(callee:=set_locals _(dec_clock s))in Call.
assert(P:Ya callee(strlit "p")input).
{ change(FLOOKUP(FEMPTY|+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input) |+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:Ya callee(strlit "n")size).
{ change(FLOOKUP(FEMPTY|+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input) |+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(KeepOld:forall a,w2n a+8<=w2n hp ->memory z a=memory s a)by(exact(Yb7l callee z hp fp sp input size val M Ptrs Order P N Call)).
destruct(decoded_step_extras callee z hp fp sp input size lo hi kinds live val M Ptrs Order P N Low High Cap Forest Extras Call)as(forest_heap&ks&more&Heap&_& (Blocks&Graph&Values) &Extends&NewAbove&Fields&ExtZ).
destruct(Yb7S s t hp fp sp top frames M Ptrs Order Top Mode Chain Owners Whole)as(ScratchKeep&_).
assert(KeepRecords:forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a).
{ intros a A;apply ScratchKeep.
pose proof(Ycmv top frames(memory s)(w2n sp)scratchEnd a Chain ltac:(vm_compute;discriminate)A);lia. }
assert(Map:mapped t)by exact(YI _ _ _ _ Whole M).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Endian&_).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(EntryWord:forall k w,k<>strlit "d" ->Ya s k w ->Ya entry k w).
{ intros k w Diff W;unfold entry;apply Yat;[congruence|exact W]. }
assert(T:Ya entry YbB top)by exact(EntryWord YbB top ltac:(discriminate)Top).
assert(Leave:forall k w,k<>strlit "d" ->Ya u k w ->Ya t k w).
{ intros k w Diff W;rewrite Exit;apply YcJ;[congruence|exact W]. }
match goal with|- ?goal=>assert(Finish:forall scratch new_top new_frames mode,YaH t next fp scratch ->YbD next fp scratch ->Yn z next ->witness_chain(memory t)(w2n scratch)scratchEnd new_top new_frames ->branch_owners(memory t)new_top new_frames(w2n next) ->Ya t YbB new_top ->Ya t YeL(n2w mode) ->YaHr t next new_frames mode -> (forall a,w2n a+8<=w2n next ->memory t a=memory z a) ->active_witness_records t next lo hi ks more top frames/\ separated_record_arrays(memory t)top frames ks more/\ (active_witness_records t next lo hi ks more new_top new_frames ->separated_record_arrays(memory t)new_top new_frames ks more -> (forall k w,k<>YbB ->k<>YeL ->k<>strlit "result" ->k<>strlit "slot" ->Ya s k w ->Ya t k w) -> ((mode=0/\exists child,Ya t(strlit "result")child/\YfX more child) \/ (mode=2/\exists f,new_frames=f::frames/\ (f=ExtensionFrame \/f=BranchFrame 0) /\Ya t(strlit "slot")(YaAC f))) ->goal))end.
{ intros q top' frames' mode Arena Order' Pointer Chain' Owners' Top' Mode' Ready Keep.
assert(HeapEq:forest_heap=next).
{ unfold Yn in Heap,Pointer;rewrite Pointer in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fits;rewrite Keep by lia;exact(KeepOld a Fits). }
split;[exact(Ycmt s t hp next lo hi kinds live ks more top frames Rows Grow Extends Old KeepRecords)|].
split;[exact(Ycn0 s t hp lo hi kinds live ks more top frames Rows Separated NewAbove(fun n0 H=>proj2(Extends n0 H))KeepRecords)|].
intros Active Sep Locals Choice.
exists next,q,top',frames',mode,ks,more;split;[exact Grow|].
split;[exact(conj Map(conj Arena(conj Order'(conj Top'(conj Mode'(conj Chain'(conj Owners' Ready)))))))|].
split.
- refine(Yckz s t db originals n lo hi hp Owned(proj1 Ptrs)_ Dom Endian _ _).
+exists next;split;[exact(proj1 Arena)|split;[exact Grow|exact(proj1(proj2 Order'))]].
+intros a _ Fits;exact(Old a Fits).
+refine(Ycl0 s t originals hp n lo hi Size(proj2(Yckw s db originals n lo hi Owned))_).
intros a _ Fits;exact(Old a Fits).
- split;[exact Active|split;[exact Sep|]].
split;[|exact(conj NewAbove(conj Old(conj(fun n0 H=>proj2(Extends n0 H))(conj Locals(conj Choice(decoded_extras_old z t next more ks Blocks ExtZ Keep))))))].
exact(conj Blocks(conj(Ycn1 _ _ next _ _ Blocks Graph Keep) (YcmR _ _ next lo hi _ _ Blocks Values Keep))). }
match goal with|- ?goal=>assert(ReturnChild:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbD next fp sp ->witness_chain(memory z)(w2n sp)scratchEnd top frames ->branch_owners(memory z)top frames(w2n next) ->goal)end.
{ intros child Answer Fit Arena Ord Ch Own;rewrite Answer in D.
pose proof(YaHZ entry u child D Tail)as U.
assert(Mem:memory t=memory z)by(rewrite Exit,U;reflexivity).
assert(End:YaH t next fp sp)by(rewrite Exit,U;exact Arena).
assert(Child:Ya t(strlit "result")child).
{ apply Leave;[discriminate|rewrite U].
apply(Yat _ YeL(ValWord(n2w 0)) (strlit "result")child ltac:(discriminate));apply YaS. }
assert(Result:YfX more child).
{ destruct Fields as[(child' &Ans&In)|(f&rec&arr&Ans&_)];rewrite Answer in Ans;[injection Ans as<-;exact In|unfold Yus in Ans;discriminate Ans]. }
assert(Top':Ya t YbB top).
{ apply Leave;[discriminate|rewrite U].
apply(Yat _ YeL(ValWord(n2w 0))YbB top ltac:(discriminate)).
apply(Yat _(strlit "result") (ValWord child)YbB top ltac:(discriminate));exact T. }
assert(Mode':Ya t YeL(n2w 0))by(apply Leave;[discriminate|rewrite U;apply YaS]).
destruct(Finish sp top frames 0 End Ord(proj1 Arena)ltac:(rewrite Mem;exact Ch)ltac:(rewrite Mem;exact Own)Top' Mode' ltac:(right;left;split;[reflexivity|exists child;auto]) (fun a _=>f_equal(fun m=>m a)Mem))as(Active&Sep&Finish').
apply Finish';[exact Active|exact Sep| |left;split;[reflexivity|exists child;auto]].
intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
- rewrite Exit;unfold Ya,YcX,res_var;cbn[set_locals locals].
unfold Ya in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
- apply Leave;[exact Diff|rewrite U].
apply(Yat _ YeL(ValWord(n2w 0))k w ltac:(congruence)).
apply(Yat _(strlit "result") (ValWord child)k w ltac:(congruence)).
exact(EntryWord k w Diff W). }
destruct Post as[(V&Arena&Ord&Ch&Own)| [(child&V&Fit&Arena&Ord&Ch&Own)|(f& (q&V&NZ&Floor&Room&Arena&Ord&PhysicalFields&Ch) &Owner)]].
- apply(ReturnChild(n2w 0)V);try assumption.
change(32<=w2n next);pose proof(proj1 Ord)as Lower;change(2701131776<=w2n next)in Lower;lia.
- apply(ReturnChild child V);try assumption;lia.
- destruct Fields as[(child&Ans&_)|(frame&record&arr&Ans&Fresh&Extent&Desc&Branch&Frame&SepNew)].
{ rewrite V in Ans;unfold Yus in Ans;discriminate Ans. }
rewrite V in Ans;unfold Yus in Ans;injection Ans as Same;subst record.
pose proof(step_same_frame(memory z)q f frame PhysicalFields Frame)as FrameEq;subst frame.
destruct Owner as(record&Ans&Own&OldOwn).
rewrite V in Ans;unfold Yus in Ans;injection Ans as Same;subst record.
assert(HeapEq:forest_heap=next).
{ unfold Yn in Heap;rewrite(proj1 Arena)in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
rewrite V in D.
pose proof(YaHa entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_&_&_&_&B&_);exact B).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaAE entry u(ValWord(n2w 1))q top(w2n fp)(w2n sp)scratchEnd frames f D T NZ Floor Room Lim Ceiling PhysicalFields Ch Install)as(Ch' &Top' &Mode' &Slot&G&_).
pose proof(YaHF entry u(ValWord(n2w 1))q top(w2n sp)scratchEnd frames f(w2n next)D T NZ Room Lim Ceiling PhysicalFields Own Ch OldOwn Install)as Own'.
destruct(Yb7R entry u(ValWord(n2w 1))q top D T Install)as(Link&Kept).
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory t a=memory z a).
{ intros a Fits;rewrite Exit;apply Kept.
intros ->;destruct Ord as(_&B&A&C&_);lia. }
assert(End:YaH t next fp q).
{ rewrite Exit;change(YaH u next fp q);unfold YaH;rewrite G;exact Arena. }
assert(TopFinal:Ya t YbB q)by exact(Leave YbB q ltac:(discriminate)Top').
assert(MdFinal:Ya t YeL(n2w 2))by exact(Leave YeL(n2w 2)ltac:(discriminate)Mode').
assert(SlotFinal:Ya t(strlit "slot")(YaAC f))by exact(Leave(strlit "slot") (YaAC f)ltac:(discriminate)Slot).
destruct(Finish q q(f::frames)2 End Ord(proj1 Arena)ltac:(rewrite Exit;exact Ch')ltac:(rewrite Exit;exact Own')TopFinal MdFinal ltac:(left;split;[reflexivity|discriminate])KeepNew)as(Old&SepOld&Finish').
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
apply Finish'.
+change(exists a prev,w2n a+16*YWA f<=w2n next/\ Ycmo t q a(YWA f)lo hi/\ Ycms t ks more q f/\memory t q=panSem.Word prev/\ active_witness_records t next lo hi ks more prev frames).
exists arr,top;split;[exact Extent|].
split.
*destruct Desc as(A&B);split.
-- rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact A.
-- exact(Ycmn z t arr(YWA f)next lo hi KeepNew Extent B).
*split.
-- destruct f;[exact Logic.I|].
destruct Branch as(br&In&K&Field);exists br;split;[exact In|split;[exact K|]].
rewrite Exit;change(memory u(q+n2w 16)%w=panSem.Word br).
rewrite Kept by(apply Away;lia);exact Field.
-- split;[rewrite Exit;exact Link|exact Old].
+exists arr,top;split.
*rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact(proj1 Desc).
*split;[rewrite Exit;exact Link|exact(conj SepNew SepOld)].
+intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
*rewrite Exit;unfold Ya,YcX,res_var;cbn[set_locals locals].
unfold Ya in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
*apply Leave;[exact Diff|].
exact(install_preserves_word entry u q top f k w OtherTop OtherSlot OtherMode D PhysicalFields ltac:(pose proof(w2n_lt sp);lia)T(EntryWord k w Diff W)Install).
+right;split;[reflexivity|exists f;exact(conj eq_refl(conj Fresh SlotFinal))].
Qed.
  Theorem decode_iteration_new {F}(s t:state 64 F) (hp fp sp db top input size:word 64)lo hi frames:Yro s hp fp sp top frames 1 ->Ya s(strlit "db")db ->Ya s(strlit "cur_p")input ->Ya s(strlit "cur_n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->evaluate(snd YhK,s)=(None,t) -> (forall child,Ya t YeL(n2w 0) ->Ya t(strlit "result")child ->child=n2w 0 \/w2n hp<=w2n child) /\ (forall q,Ya t YbB q ->Ya t YeL(n2w 2) ->memory t(q+n2w 56)%w=panSem.Word size/\ (memory t(q+n2w 8)%w=panSem.Word(n2w 2) ->forall br,memory t(q+n2w 16)%w=panSem.Word br ->w2n hp<=w2n br)).
Proof.
intros(M&Ptrs&Order&Top&Mode&Chain&Owners&_)Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(YaHY s Mode),decode_arm_shape in Run.
destruct(Yhn _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&u&Args&L&Call&Tail&Exit).
rewrite(proj1 M)in L.
destruct(YaHX _ _ _ _(dec_clock s)z hp fp sp top frames val L M Ptrs Order Chain Owners Call)as(next&Grow&Post).
cbn[extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as<-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(callee:=set_locals _(dec_clock s))in Call.
assert(P:Ya callee(strlit "p")input).
{ change(FLOOKUP(FEMPTY|+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input) |+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:Ya callee(strlit "n")size).
{ change(FLOOKUP(FEMPTY|+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input) |+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ydl1 callee z hp fp sp input size lo hi val M Ptrs Order P N Low High Cap Call)as(NewNode&NewRec).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Leave:forall k w,k<>strlit "d" ->Ya u k w ->Ya t k w).
{ intros k w Diff W;rewrite Exit;apply YcJ;[congruence|exact W]. }
assert(Mode0:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->Ya t YeL(n2w 0) /\Ya t(strlit "result")child).
{ intros child Answer;rewrite Answer in D;pose proof(YaHZ entry u child D Tail)as U.
split;apply Leave;try discriminate;rewrite U.
- apply YaS.
- apply(Yat _ YeL(ValWord(n2w 0)) (strlit "result")child ltac:(discriminate));apply YaS. }
assert(NotTwo:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->~Ya t YeL(n2w 2)).
{ intros child Answer T2;destruct(Mode0 child Answer)as(T0&_);unfold Ya in T0,T2;rewrite T0 in T2;injection T2 as T2;discriminate T2. }
assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->forall c,Ya t(strlit "result")c ->c=child).
{ intros child Answer c R;destruct(Mode0 child Answer)as(_&Rc);unfold Ya in R,Rc;rewrite Rc in R;injection R as ->;reflexivity. }
destruct Post as[(V&_)|[(child&V&_)|(f& (q&V&NZ&Floor&Room&Arena&Ord&PhysicalFields&Ch) &_)]].
- split;[intros c _ R;left;exact(Child(n2w 0)V c R)|intros q _ T2;exfalso;exact(NotTwo _ V T2)].
- split;[intros c _ R;rewrite(Child child V c R);exact(NewNode child V)|intros q _ T2;exfalso;exact(NotTwo _ V T2)].
- rewrite V in D.
pose proof(YaHa entry u q D Tail)as Install.
assert(T:Ya entry YbB top)by(unfold entry;apply Yat;[discriminate|exact Top]).
destruct(Yb7R entry u(ValWord(n2w 1))q top D T Install)as(Link&Kept).
assert(Mode0':~Ya t YeL(n2w 0)).
{ assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_&_&_&_&B&_);exact B).
destruct(YaAE entry u(ValWord(n2w 1))q top(w2n fp)(w2n sp)scratchEnd frames f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)PhysicalFields Ch Install)as(_&_&Mode' &_).
intro T0;pose proof(Leave YeL(n2w 2)ltac:(discriminate)Mode')as T2.
unfold Ya in T0,T2;rewrite T0 in T2;injection T2 as T2;discriminate T2. }
assert(TopQ:Ya t YbB q).
{ assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_&_&_&_&B&_);exact B).
destruct(YaAE entry u(ValWord(n2w 1))q top(w2n fp)(w2n sp)scratchEnd frames f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)PhysicalFields Ch Install)as(_&Top' &_).
exact(Leave YbB q ltac:(discriminate)Top'). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;pose proof(w2n_lt sp);apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
split;[intros c T0;exfalso;exact(Mode0' T0)|].
intros q' Tq _;assert(q'=q)as ->by(unfold Ya in Tq,TopQ;rewrite TopQ in Tq;injection Tq as ->;reflexivity).
destruct(NewRec q V)as(L56&B16).
assert(Mt:forall a,a<>q ->memory t a=memory z a)by(intros a A;rewrite Exit;exact(Kept a A)).
split;[rewrite Mt by(apply Away;lia);exact L56|].
intros T8 br B;rewrite Mt in T8,B by(apply Away;lia);exact(B16 T8 br B).
Qed.
End QamL.
Module QamM.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qax Qad Qam QN QT QU Qbg QaZ Qaa Qda QaO QaK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition hash_store(off:N)e:prog 64:=Store(increment(strlit "nd")(n2w off))e.
Local Lemma Ydl2 {F}(s t:state 64 F)base digest ret:Ya s(strlit "nd")base ->Ya s(strlit "hash")digest ->w2n base+32<=dimword 64 ->evaluate(YaAL guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->memory t base=panSem.Word(n2w 0) /\memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros Nd Hash Limit Run.
change(evaluate(Seq(hash_store 0(Const(n2w 0)))(Seq(hash_store 8(Const(n2w 0))) (Seq(hash_store 16(Const(n2w 0)))(Seq(hash_store 24(loc "hash"))(panLang.Return(loc "nd"))))),s)= (Some(panSem.Return ret),t))in Run.
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Put&R1).
destruct(Yc4 _ _ _ _ _ _ R1)as(v&Put8&R2).
destruct(Yc4 _ _ _ _ _ _ R2)as(w&Put16&R3).
destruct(Yc4 _ _ _ _ _ _ R3)as(z&Put24&Exit).
pose proof(Ybj _ _ _(n2w 0)Nd)as Address;rewrite(proj1 WORD_ADD_0)in Address.
destruct(YbT s u _(Const(n2w 0))_(n2w 0)Address eq_refl Put)as(_&Tag&_).
destruct(Ybr _ _ _ _ Put)as(Lu&_).
destruct(Ybr _ _ _ _ Put8)as(Lv&_).
destruct(Ybr _ _ _ _ Put16)as(Lw&_).
assert(U:Ya u(strlit "nd")base)by(unfold Ya;rewrite Lu;exact Nd).
assert(V:Ya v(strlit "nd")base)by(unfold Ya;rewrite Lv,Lu;exact Nd).
assert(W:Ya w(strlit "nd")base)by(unfold Ya;rewrite Lw,Lv,Lu;exact Nd).
assert(D:eval w(loc "hash")=Some(ValWord digest))by(cbn[loc eval];rewrite Lw,Lv,Lu;exact Hash).
destruct(YbT u v _(Const(n2w 0))_(n2w 0) (Ybj _ _ _(n2w 8)U)eq_refl Put8)as(_&_&Keep8).
destruct(YbT v w _(Const(n2w 0))_(n2w 0) (Ybj _ _ _(n2w 16)V)eq_refl Put16)as(_&S16&Keep16).
destruct(YbT w z _ _ _ _(Ybj _ _ _(n2w 24)W)D Put24)as(_&_&Keep24).
rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
destruct(eval z _)in Exit;[destruct(_<=?_)in Exit|];try discriminate Exit.
injection Exit as _<-;split;[change(memory z base=panSem.Word(n2w 0))|change(memory z(base+n2w 16)%w=panSem.Word(n2w 0))].
- rewrite Keep24,Keep16,Keep8;[exact Tag| | |];intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
- rewrite Keep24;[exact S16|];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Theorem Ydl3 {F}(s t:state 64 F)base digest ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yy ->Ya s(strlit "hash")digest ->evaluate(Yh guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->memory t base=panSem.Word(n2w 0) /\memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros C Heap Top Hash Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&u&final& [= <-] &Look&Call&Tail& ->).
unfold lookup_code in Look;rewrite C,Yey in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(Yd8 st u(n2w 32)val C eq_refl Call)as(addr&Hp&Room&High& -> &_&_)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord addr))in Hp.
rewrite Heap in Hp;injection Hp as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(memory final base=panSem.Word(n2w 0) /\memory final(base+n2w 16)%w=panSem.Word(n2w 0)).
apply(Ydl2 entry final base digest ret).
- apply YaS.
- apply Yat;[discriminate|exact Hash].
- specialize(Room Top);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt Yy);lia.
- exact Tail.
Qed.
End QamM.
Module QamN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qar Qg2 Qa1 Qax.
Open Scope N_scope.
Import Q53.
Local Opaque Yi evaluate.
Import QtU Qa0Z QZH.
Import Qa0w Qa0x Qsg.
Import Parameters.
Import Qa72 Qa10 QamM.
Definition Ydl4 {F}(s:state 64 F) (v:panSem.v 64):Prop:=forall ptr,v=panSem.RStruct[ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] ->ptr<>n2w 0 ->memory s ptr=panSem.Word(n2w 0) /\memory s(ptr+n2w 16)%w=panSem.Word(n2w 0).
Theorem Ydl5 {F} (s t:state 64 F)hp fp sp out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(Yh guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->Ydl4 t out.
Proof.
intros M Ptr O E;unfold Yh in E;cbn[guestFn__resolve_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it&u&_&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err&y&_&B& ->).
match type of B with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(YaG0 _ _ _ _ start y out(proj1 M)B)as(args&pc&ls&rt&v&z&_&L&Run&Rest).
set(input:=set_locals ls(dec_clock start))in*.
assert(Pre:framed s input hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof(Y0d _ _ _ _ L s input z hp fp sp v Pre Run)as Post.
destruct(YaFY _ _ _ _ input z v L(proj1 M)Run)as(tag&hash&len&total& ->).
match type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in*end.
assert(It:FLOOKUP(locals parsed) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total]))by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply Y8F in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(YaG1 _ _ _ _ _ _ _ Inline)as(w&x&sz&h& [= <-] &_&_& [= <-] & -> & ->).
intros ptr H _;discriminate H. }
apply Y8F in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(YaG1 _ _ _ _ _ _ _ Empty)as(w&x&sz&h& [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
intros ptr H Nonzero;injection H as<-;contradiction. }
assert(C:code parsed=Yi)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed y out C Lookup)as DB.
destruct(Ybd _ _ _ _ _ _ _ _ DB)as(vs&b&locals0&sh&val0&looked&a&_&DBL&DBR&Cont& ->).
rewrite C in DBL;pose proof(YaFf _ _ _ _ DBL s(set_locals locals0(dec_clock parsed))looked hp fp sp val0 Post DBR)as PostDB.
match type of Cont with evaluate(_,?st)=_=>set(found:=st)in*end.
assert(IF:FLOOKUP(locals found) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply Y8F in Cont;[|reflexivity];destruct Cont as[Miss|Hit].
2:{ destruct(YaG1 _ _ _ _ _ _ _ Hit)as(w&x&sz&h& [= <-] &_&_&H& -> & ->).
cbn[eval]in H;rewrite IF in H;injection H as<-.
intros ptr Eq _;discriminate Eq. }
destruct(Ybd _ _ _ _ _ _ _ _ Miss)as(argsH&pcH&lsH&rtH&node&alloc&final&Hargs&LH&Alloc&Ret& ->).
cbn[extra.OPT_MMAP eval]in Hargs;rewrite IF in Hargs;injection Hargs as<-.
destruct PostDB as(Map&_&P&Low&High).
assert(Code:code found=Yi)by exact(proj1 Map);rewrite Code in LH.
pose proof(YaG2 hash pcH lsH rtH(dec_clock found)alloc hp fp sp node LH Code P O Alloc)as Fresh.
assert(Tag:memory alloc hp=panSem.Word(n2w 0) /\memory alloc(hp+n2w 16)%w=panSem.Word(n2w 0)).
{ assert(Fn:FLOOKUP Yi(strlit "node_new_hashed")=Some([(strlit "hash",One)],(Yh guestFn_node_new_hashed,One)))by(vm_compute;reflexivity).
pose proof LH as Look;unfold lookup_code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>exact(Ydl3 st alloc hp hash node Code(proj1 P) (proj1(proj2 O))eq_refl Alloc)end. }
destruct Fresh as(-> &Room&Limit&_&Outside).
destruct(YaG1 _ _ _ _ _ _ _ Ret)as(w&x&sz&h& [= <-] &X& [= <-] & [= <-] & -> & ->).
cbn[eval set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;injection X as<-.
intros ptr Eq _;injection Eq as EqP;subst ptr;exact Tag.
Qed.
End QamN.
Module QamO.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaWn QaWp QaWd Qa77 Qa10 Qa17 Qa0m QaWb QaVs QaVt QgX Q53 Q7F Qar Qad QQ QaQ QaVZ QAr Qr9 QaWS QN QT QU Qaa QaC Qab Qa72 QaWc QaN.
Import Qam3 QWU Q61.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Ast.
Import Qa77 Qa10 Qar Qad QQ QaQ QAr Qsr QaVZ QaWS Qaa Qr9 QT QaWc.
Import Ast.
Import QaWd QaSw Qalf QamN QaWq QafN Qaly QZs QAT QlV.
Theorem resolved_child_extras {F}(s t:state 64 F) (hp fp sp child:word 64)lo hi kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YjO(w2n hp)live kinds ->holds(Ylx kinds live)(memory s) ->holds(YMN lo hi kinds live)(memory s) ->decoded_extras s live kinds ->evaluate(Yh guestFn__resolve_step,s)= (Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord child;ValWord(n2w 0);ValWord(n2w 0)])),t) ->exists next ks more,YaH t next fp sp/\YbD next fp sp/\ YjO(w2n next)more ks/\holds(Ylx ks more)(memory t) /\ holds(YMN lo hi ks more)(memory t) /\YfX more child/\ (forall n,live n ->more n/\ks n=kinds n) /\Ycmx(w2n hp)live more/\decoded_extras t more ks/\ (forall n,more n ->~live n ->ks n=hashed_block).
Proof.
intros M Arena Order Layout Graph Values Extras Run.
destruct(Yb7p s t hp fp sp _ M Arena Order Run)as(Frame&Child).
pose proof(Ydl5 s t hp fp sp _ M Arena Order Run)as TagC.
assert(Tag:forall ptr,_ ->ptr<>n2w 0 ->memory t ptr=panSem.Word(n2w 0))by(intros ptr E N0;exact(proj1(TagC ptr E N0))).
pose proof(decoded_extras_old s t hp live kinds Layout Extras Frame)as OldX.
pose proof Order as(HBase&HCap&_&_&_&HAl&_).
destruct(YaG5 s t hp fp sp _ M Arena Order Run)as(next&Grow&NextOrder&NextArena&_&Result).
destruct(decide(child=n2w 0))as[->|Nonzero].
- exists next,kinds,live;split;[exact NextArena|split;[exact NextOrder|]].
split.
+destruct Layout as(A&B);split;[intros n In;specialize(A n In);lia|exact B].
+exact(conj(Ycn1 _ _ hp _ _ Layout Graph Frame) (conj(YcmR _ _ hp lo hi _ _ Layout Values Frame) (conj(or_introl eq_refl)(conj(fun n In=>conj In eq_refl)(conj(fun n In=>or_introl In)(conj OldX(fun n Mn Nn=>False_rect _(Nn Mn)))))))).
- destruct(Child child eq_refl)as[Bad| ->];[contradiction|].
assert(Room:w2n hp+32<=w2n next).
{ destruct Result as[(p&E&Fit)|(p&bytes&hash&E)];[injection E as<-;exact Fit|discriminate E]. }
destruct(Ycn3(memory s)(memory t)hp(w2n next)lo hi kinds live Layout Room Graph Values Frame(Tag hp eq_refl Nonzero))as(Blocks&Structure&Payload).
exists next,(Ygy kinds hp hashed_block),(fun n=>live n \/n=hp).
split;[exact NextArena|split;[exact NextOrder|split;[exact Blocks|split;[exact Structure|split;[exact Payload|]]]]].
split;[right;right;reflexivity|split].
+intros n In;split;[now left|].
unfold Ygy;destruct(decide _)as[->|_];[|reflexivity].
destruct Layout as(Fit&_);specialize(Fit hp In);destruct(kinds hp);cbn[Yc6]in Fit;lia.
+split;[intros q[In| ->];[now left|right;lia]|].
pose proof NextOrder as(_&NHi&_).
split.
2:{ intros n[I| ->]NI;[contradiction|unfold Ygy;destruct(decide(hp=hp));congruence]. }
apply(decoded_extras_extend t live kinds hp hashed_block OldX).
*intro In;destruct Layout as(Fit&_);specialize(Fit hp In);pose proof(YkQ(kinds hp));lia.
*exact HAl.
*apply fresh_cache_domain;[exact HBase|lia|exact HAl].
*rewrite(proj2(TagC hp eq_refl Nonzero));cbn[theWord];change heapEnd with 33806089704;cbn;lia.
*exact Logic.I.
Qed.
Theorem resolve_iteration_extras {F}(s t:state 64 F) (hp fp sp db originals top:word 64)n lo hi frame rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db originals n lo hi ->w2n originals+16*n<=w2n hp ->witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->active_witness_records s hp lo hi kinds live top(frame::rest) ->separated_record_arrays(memory s)top(frame::rest)kinds live ->Ykp s hp lo hi kinds live ->decoded_extras s live kinds ->Ya s YbB top ->Ya s YeL(n2w 2) ->Ya s(strlit "db")db ->Ya s(strlit "slot")(n2w(YcnU frame)) ->evaluate(snd YhK,s)=(None,t) ->exists next ks more descends,w2n hp<=w2n next/\ YaH t next fp sp/\YbD next fp sp/\ Ya t YbB top/\Ya t YeL(n2w(YaCa descends)) /\ witness_chain(memory t)(w2n sp)scratchEnd top(frame::rest) /\ active_witness_records t next lo hi ks more top(frame::rest) /\ separated_record_arrays(memory t)top(frame::rest)ks more/\ YoM t db originals n lo hi/\ Ykp t next lo hi ks more/\YcnV t lo hi more descends/\ Ycmx(w2n hp)live more/\YO0 s t hp/\(forall n0,live n0 ->ks n0=kinds n0) /\ Ya t(strlit "db")db/\(forall v,Ya s go_key v ->Ya t go_key v) /\decoded_extras t more ks.
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Extras Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(YaH4 s Mode)in Run.
assert(HpRange:w2n hp<=w2n Yy)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array&prev&_&Descriptor&_&_&_).
assert(Small:YcnU frame<YWA frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_&_&_& (Fits&_) &_);cbn;lia. }
destruct(YcnM s t hp fp sp db originals top rec_array n(YWA frame)(YcnU frame)lo hi M Arena Order HpRange DbSize Db Descriptor Small Top Slot DbLocal Run)as(callee&mid&finish&value&input&size&Layout&DbC&Exit&InL&InH&P&N&Call&Tail&Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in*.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in*.
assert(Code:code callee=Yi)by exact(eq_trans(f_equal(@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal(@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal(@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal(@globals _ _)Layout).
assert(Ptrs:YaH callee hp fp sp)by(unfold YaH;rewrite G;exact Arena).
destruct(YaG5 callee mid hp fp sp value Map Ptrs Order Call)as(next&Grow&NextOrder&Next&High&Choice).
assert(T:Ya enter YbB top)by(unfold Ya,enter,before,YbB;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)by(unfold enter;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(YGZ _(memory s)_(w2n sp));try assumption;try lia.
intros a[Above _];change(memory mid a=memory s a);rewrite<-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(YaH7 enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_&Low&End&_);apply Yq;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_&Low&_);destruct NextOrder as(_&A&B&C&_);lia. }
destruct(Yb7p callee mid hp fp sp value Map Ptrs Order Call)as(Old&_).
assert(Kept:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepNew by lia;rewrite Old by exact Low;rewrite Mem;reflexivity. }
assert(KeptRecords:forall a,active_witness_record_cell(memory s)top(frame::rest)a ->memory t a=memory s a).
{ intros a Seat;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepMeta;[|exact(Ycmw _ _ _ _ _ _ _ _ Chain Ceiling Seat(or_intror(or_intror eq_refl)))].
destruct(Ycmv top(frame::rest)(memory s)(w2n sp)scratchEnd a Chain Ceiling Seat)as(Above&_);rewrite<-Mem;apply High;exact Above. }
assert(Incoming:Ykp callee hp lo hi kinds live)by(unfold Ykp;rewrite Mem;exact Forest).
destruct Incoming as(Blocks&Graph&Values).
assert(ExC:decoded_extras callee live kinds)by(unfold decoded_extras,witness_edges,Ylm;rewrite Mem;exact Extras).
assert(Outcome:exists ks more descends,Ykp mid next lo hi ks more/\decoded_extras mid more ks/\ (forall n0,live n0 ->more n0/\ks n0=kinds n0) /\Ycmx(w2n hp)live more/\ Ya finish YbB top/\Ya finish YeL(n2w(YaCa descends)) /\ YcnV finish lo hi more descends/\ globals finish=globals mid/\witness_chain(memory finish)(w2n sp)scratchEnd top(frame::rest)).
{ destruct Choice as[(child&Result&ChildBound)|(p0&n0&hash&Result)].
- rewrite Result in Call,R.
destruct(resolved_child_extras callee mid hp fp sp child lo hi kinds live Map Ptrs Order Blocks Graph Values ExC Call)as(end_heap&ks&more&Ptr&_&NewBlocks&NewGraph&NewValues&Live&Monotone&Growth&XMid&HashNew).
pose proof(proj1 Ptr)as End;rewrite(proj1 Next)in End;injection End as<-.
destruct(YaCb false enter finish top child(n2w 0)(n2w 0) (w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(FinalTop&Md&Child&Global&Ch&_).
exists ks,more,false;split;[exact(conj NewBlocks(conj NewGraph NewValues))|split;[exact XMid|]].
split;[exact Monotone|split;[exact Growth|]].
split;[exact FinalTop|split;[exact Md|split;[exists child;auto|auto]]].
- rewrite Result in Call.
destruct(YcnT callee mid input size p0 n0 hash Code P N Call)as(ptr&len& -> & ->).
destruct(Bounds ptr len hash Result)as(L&H).
rewrite Result in R.
destruct(YaCb true enter finish top ptr len hash(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(FinalTop&Md& (CurP&CurN) &Global&Ch&_).
exists kinds,live,true;split;[|split;[exact(decoded_extras_old callee mid hp live kinds Blocks ExC Old)|]].
+split.
*destruct Blocks as(Fit&Disjoint);split;[intros q In;specialize(Fit q In);lia|exact Disjoint].
*exact(conj(Ycn1 _ _ hp _ _ Blocks Graph Old) (YcmR _ _ hp lo hi _ _ Blocks Values Old)).
+split;[intros q In;exact(conj In eq_refl)|split;[intros q In;now left|]].
split;[exact FinalTop|split;[exact Md|split;[exists ptr,len;auto|auto]]]. }
destruct Outcome as(ks&more&descends& (LayoutMid&GraphMid&ValuesMid) &XMid&Extends&NewAbove&FinalTop&Md&Payload&Global&Ch).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->Ya finish key w ->Ya t key w).
{ intros key w Diff Arr W;rewrite Exit;apply YcJ;[congruence|apply YcJ;[congruence|exact W]]. }
assert(NextT:YaH t next fp sp).
{ rewrite Exit;change(YaH finish next fp sp);unfold YaH;rewrite Global;exact Next. }
assert(Owned:YoM t db originals n lo hi).
{ destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Endian&_).
refine(Yckz s t db originals n lo hi hp Db(proj1 Arena)_ Dom Endian _ _).
- exists next;split;[exact(proj1 NextT)|split;[exact Grow|exact(proj1(proj2 NextOrder))]].
- intros a Above Low;exact(Kept a Low).
- apply(Ycl0 s t originals hp n lo hi DbSize(proj2(Yckw s db originals n lo hi Db))).
intros a Above Low;exact(Kept a Low). }
exists next,ks,more,descends;split;[exact Grow|split;[exact NextT|split;[exact NextOrder|]]].
split;[apply Final;[discriminate|discriminate|exact FinalTop]|].
split;[apply Final;[discriminate|discriminate|exact Md]|].
split;[rewrite Exit;exact Ch|].
split;[exact(Ycmt s t hp next lo hi kinds live ks more top(frame::rest)Records Grow Extends Kept KeptRecords)|].
split;[exact(Ycn0 s t hp lo hi kinds live ks more top(frame::rest)Records Separated NewAbove(fun j J=>proj2(Extends j J))KeptRecords)|].
split;[exact Owned|split].
- rewrite Exit;change(Ykp finish next lo hi ks more);split;[exact LayoutMid|].
exact(conj(Ycn1 _ _ next _ _ LayoutMid GraphMid KeepNew) (YcmR _ _ next lo hi _ _ LayoutMid ValuesMid KeepNew)).
- split;[|split;[exact NewAbove|split;[exact Kept|split;[intros j J;exact(proj2(Extends j J))|split]]]].
2:{ unfold Ya;rewrite(QaN.Ybg(strlit "db")YaH3 eq_refl s t None Run Logic.I);exact DbLocal. }
2:{ split;[intros v V;unfold Ya;rewrite(QaN.Ybg go_key YaH3 eq_refl s t None Run Logic.I);exact V|].
apply(decoded_extras_old mid t next more ks LayoutMid XMid);intros a Below;rewrite Exit;exact(KeepNew a Below). }
destruct descends.
+destruct Payload as(p&n0&CurP&CurN&L&H).
exists p,n0;split;[apply Final;[discriminate|discriminate|exact CurP]|].
split;[apply Final;[discriminate|discriminate|exact CurN]|auto].
+destruct Payload as(child&Returned&Live);exists child;split.
*apply Final;[discriminate|discriminate|exact Returned].
*exact Live.
Qed.
Theorem resolve_iteration_new {F}(s t:state 64 F) (hp fp sp db originals top:word 64)n lo hi frame rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db originals n lo hi ->w2n originals+16*n<=w2n hp ->witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->active_witness_records s hp lo hi kinds live top(frame::rest) ->separated_record_arrays(memory s)top(frame::rest)kinds live ->Ykp s hp lo hi kinds live ->Ya s YbB top ->Ya s YeL(n2w 2) ->Ya s(strlit "db")db ->Ya s(strlit "slot")(n2w(YcnU frame)) ->evaluate(snd YhK,s)=(None,t) -> (forall a,w2n sp<=w2n a ->a<>(top+n2w 80)%w ->memory t a=memory s a) /\ (forall child,Ya t YeL(n2w 0) ->Ya t(strlit "result")child ->child=n2w 0 \/w2n hp<=w2n child).
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(YaH4 s Mode)in Run.
assert(HpRange:w2n hp<=w2n Yy)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array&prev&_&Descriptor&_&_&_).
assert(Small:YcnU frame<YWA frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_&_&_& (Fits&_) &_);cbn;lia. }
destruct(YcnM s t hp fp sp db originals top rec_array n(YWA frame)(YcnU frame)lo hi M Arena Order HpRange DbSize Db Descriptor Small Top Slot DbLocal Run)as(callee&mid&finish&value&input&size&Layout&DbC&Exit&InL&InH&P&N&Call&Tail&Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in*.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in*.
assert(Code:code callee=Yi)by exact(eq_trans(f_equal(@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal(@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal(@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal(@globals _ _)Layout).
assert(Ptrs:YaH callee hp fp sp)by(unfold YaH;rewrite G;exact Arena).
destruct(YaG5 callee mid hp fp sp value Map Ptrs Order Call)as(next&Grow&NextOrder&Next&High&Choice).
assert(T:Ya enter YbB top)by(unfold Ya,enter,before,YbB;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)by(unfold enter;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(YGZ _(memory s)_(w2n sp));try assumption;try lia.
intros a[Above _];change(memory mid a=memory s a);rewrite<-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(YaH7 enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_&Low&End&_);apply Yq;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_&Low&_);destruct NextOrder as(_&A&B&C&_);lia. }
destruct(Yb7p callee mid hp fp sp value Map Ptrs Order Call)as(Old&At).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->Ya finish key w ->Ya t key w).
{ intros key w Diff Arr W;rewrite Exit;apply YcJ;[congruence|apply YcJ;[congruence|exact W]]. }
split.
{ intros a A N80;rewrite Exit;change(memory finish a=memory s a);rewrite KeepMeta by exact N80;rewrite<-Mem;apply High;exact A. }
intros c T0 Rc.
destruct Choice as[(child&Result&ChildBound)|(p0&n0&hash&Result)].
- rewrite Result in R.
destruct(YaCb false enter finish top child(n2w 0)(n2w 0) (w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(_&_&Child&_).
pose proof(Final(strlit "result")child ltac:(discriminate)ltac:(discriminate)Child)as Ct.
unfold Ya in Rc,Ct;rewrite Ct in Rc;injection Rc as<-.
destruct(At child Result)as[->| ->];[now left|right;lia].
- rewrite Result in Call.
destruct(YcnT callee mid input size p0 n0 hash Code P N Call)as(ptr&len& -> & ->).
rewrite Result in R.
destruct(YaCb true enter finish top ptr len hash(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(_&Md&_).
pose proof(Final YeL _ ltac:(discriminate)ltac:(discriminate)Md)as Mt.
unfold Ya in T0,Mt;rewrite Mt in T0;injection T0 as T0;discriminate T0.
Qed.
Theorem Ydl6 {F}(s t:state 64 F) (hp fp sp db originals top:word 64)n lo hi frame rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db originals n lo hi ->w2n originals+16*n<=w2n hp ->witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->active_witness_records s hp lo hi kinds live top(frame::rest) ->separated_record_arrays(memory s)top(frame::rest)kinds live ->Ykp s hp lo hi kinds live ->decoded_extras s live kinds ->Yxa s(w2n hp)live kinds ->Ya s YbB top ->Ya s YeL(n2w 2) ->Ya s(strlit "db")db ->Ya s(strlit "slot")(n2w(YcnU frame)) ->evaluate(snd YhK,s)=(None,t) ->exists next ks more descends,w2n hp<=w2n next/\ YaH t next fp sp/\YbD next fp sp/\ Ya t YbB top/\Ya t YeL(n2w(YaCa descends)) /\ witness_chain(memory t)(w2n sp)scratchEnd top(frame::rest) /\ active_witness_records t next lo hi ks more top(frame::rest) /\ separated_record_arrays(memory t)top(frame::rest)ks more/\ YoM t db originals n lo hi/\ Ykp t next lo hi ks more/\YcnV t lo hi more descends/\ Ycmx(w2n hp)live more/\YO0 s t hp/\(forall n0,live n0 ->ks n0=kinds n0) /\ Ya t(strlit "db")db/\(forall v,Ya s go_key v ->Ya t go_key v) /\decoded_extras t more ks/\Yxa t(w2n next)more ks/\ (forall L,Yx5 s L live kinds ->Yx5 t L more ks).
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Extras Paths Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(YaH4 s Mode)in Run.
assert(HpRange:w2n hp<=w2n Yy)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array&prev&_&Descriptor&_&_&_).
assert(Small:YcnU frame<YWA frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_&_&_& (Fits&_) &_);cbn;lia. }
destruct(YcnM s t hp fp sp db originals top rec_array n(YWA frame)(YcnU frame)lo hi M Arena Order HpRange DbSize Db Descriptor Small Top Slot DbLocal Run)as(callee&mid&finish&value&input&size&Layout&DbC&Exit&InL&InH&P&N&Call&Tail&Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in*.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in*.
assert(Code:code callee=Yi)by exact(eq_trans(f_equal(@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal(@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal(@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal(@globals _ _)Layout).
assert(Ptrs:YaH callee hp fp sp)by(unfold YaH;rewrite G;exact Arena).
destruct(YaG5 callee mid hp fp sp value Map Ptrs Order Call)as(next&Grow&NextOrder&Next&High&Choice).
assert(T:Ya enter YbB top)by(unfold Ya,enter,before,YbB;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)by(unfold enter;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(YGZ _(memory s)_(w2n sp));try assumption;try lia.
intros a[Above _];change(memory mid a=memory s a);rewrite<-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(YaH7 enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_&Low&End&_);apply Yq;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_&Low&_);destruct NextOrder as(_&A&B&C&_);lia. }
destruct(Yb7p callee mid hp fp sp value Map Ptrs Order Call)as(Old&_).
assert(Kept:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepNew by lia;rewrite Old by exact Low;rewrite Mem;reflexivity. }
assert(KeptRecords:forall a,active_witness_record_cell(memory s)top(frame::rest)a ->memory t a=memory s a).
{ intros a Seat;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepMeta;[|exact(Ycmw _ _ _ _ _ _ _ _ Chain Ceiling Seat(or_intror(or_intror eq_refl)))].
destruct(Ycmv top(frame::rest)(memory s)(w2n sp)scratchEnd a Chain Ceiling Seat)as(Above&_);rewrite<-Mem;apply High;exact Above. }
assert(Incoming:Ykp callee hp lo hi kinds live)by(unfold Ykp;rewrite Mem;exact Forest).
destruct Incoming as(Blocks&Graph&Values).
assert(ExC:decoded_extras callee live kinds)by(unfold decoded_extras,witness_edges,Ylm;rewrite Mem;exact Extras).
pose proof Order as(_&_&_&_&_&HpAl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Dc&_&Bc&_).
assert(PathC:Yxa callee(w2n hp)live kinds).
{ intros q Q Pb;destruct(Paths q Q Pb)as(key&len&P1&P2&Sl&Dj);exists key,len;rewrite Mem.
split;[exact P1|split;[exact P2|split;[|exact Dj]]].
destruct Sl as[Z|(Kf&Pre)];[now left|right;split;[exact Kf|]].
intros q0 Q0;destruct(Pre q0 Q0)as(w&Lw&Sw);exists w;split;[|exact Sw].
unfold Yio,mem_load_byte in*;assert(BL:be callee=be s)by(pose proof(f_equal(@be _ _)Layout)as X;cbn in X;exact X).
rewrite Mem,(proj2 Map),BL,<-(proj2 M);exact Lw. }
assert(Outcome:exists ks more descends,Ykp mid next lo hi ks more/\decoded_extras mid more ks/\Yxa mid(w2n next)more ks/\ (forall q,more q ->~live q ->~Yu4(ks q)) /\ (forall n0,live n0 ->more n0/\ks n0=kinds n0) /\Ycmx(w2n hp)live more/\ Ya finish YbB top/\Ya finish YeL(n2w(YaCa descends)) /\ YcnV finish lo hi more descends/\ globals finish=globals mid/\witness_chain(memory finish)(w2n sp)scratchEnd top(frame::rest)).
{ destruct Choice as[(child&Result&ChildBound)|(p0&n0&hash&Result)].
- rewrite Result in Call,R.
destruct(resolved_child_extras callee mid hp fp sp child lo hi kinds live Map Ptrs Order Blocks Graph Values ExC Call)as(end_heap&ks&more&Ptr&_&NewBlocks&NewGraph&NewValues&Live&Monotone&Growth&XMid&HashNew).
pose proof(proj1 Ptr)as End;rewrite(proj1 Next)in End;injection End as<-.
destruct(YaCb false enter finish top child(n2w 0)(n2w 0) (w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(FinalTop&Md&Child&Global&Ch&_).
exists ks,more,false;split;[exact(conj NewBlocks(conj NewGraph NewValues))|split;[exact XMid|split;[intros q Q Pb;destruct(classical_dec(live q))as[Lq|Nq];[exact(Ydjm callee mid hp next live kinds more ks PathC Blocks HpAl Grow Dc Bc Old Growth(fun n0 H=>proj2(Monotone n0 H))q Lq Pb)|rewrite(HashNew q Q Nq)in Pb;destruct Pb as[E|E];discriminate E]|]]].
split;[intros q Q Nq Pb;rewrite(HashNew q Q Nq)in Pb;destruct Pb as[E|E];discriminate E|].
split;[exact Monotone|split;[exact Growth|]].
split;[exact FinalTop|split;[exact Md|split;[exists child;auto|auto]]].
- rewrite Result in Call.
destruct(YcnT callee mid input size p0 n0 hash Code P N Call)as(ptr&len& -> & ->).
destruct(Bounds ptr len hash Result)as(L&H).
rewrite Result in R.
destruct(YaCb true enter finish top ptr len hash(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(FinalTop&Md& (CurP&CurN) &Global&Ch&_).
exists kinds,live,true;split;[|split;[exact(decoded_extras_old callee mid hp live kinds Blocks ExC Old)|split;[intros q Q Pb;exact(Ydjm callee mid hp next live kinds live kinds PathC Blocks HpAl Grow Dc Bc Old(fun n0 H=>or_introl H)(fun n0 H=>eq_refl)q Q Pb)|]]].
+split.
*destruct Blocks as(Fit&Disjoint);split;[intros q In;specialize(Fit q In);lia|exact Disjoint].
*exact(conj(Ycn1 _ _ hp _ _ Blocks Graph Old) (YcmR _ _ hp lo hi _ _ Blocks Values Old)).
+split;[intros q Q Nq;contradiction|split;[intros q In;exact(conj In eq_refl)|split;[intros q In;now left|]]].
split;[exact FinalTop|split;[exact Md|split;[exists ptr,len;auto|auto]]]. }
destruct Outcome as(ks&more&descends& (LayoutMid&GraphMid&ValuesMid) &XMid&PathMid&NewNP&Extends&NewAbove&FinalTop&Md&Payload&Global&Ch).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->Ya finish key w ->Ya t key w).
{ intros key w Diff Arr W;rewrite Exit;apply YcJ;[congruence|apply YcJ;[congruence|exact W]]. }
assert(NextT:YaH t next fp sp).
{ rewrite Exit;change(YaH finish next fp sp);unfold YaH;rewrite Global;exact Next. }
assert(Owned:YoM t db originals n lo hi).
{ destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Endian&_).
refine(Yckz s t db originals n lo hi hp Db(proj1 Arena)_ Dom Endian _ _).
- exists next;split;[exact(proj1 NextT)|split;[exact Grow|exact(proj1(proj2 NextOrder))]].
- intros a Above Low;exact(Kept a Low).
- apply(Ycl0 s t originals hp n lo hi DbSize(proj2(Yckw s db originals n lo hi Db))).
intros a Above Low;exact(Kept a Low). }
exists next,ks,more,descends;split;[exact Grow|split;[exact NextT|split;[exact NextOrder|]]].
split;[apply Final;[discriminate|discriminate|exact FinalTop]|].
split;[apply Final;[discriminate|discriminate|exact Md]|].
split;[rewrite Exit;exact Ch|].
split;[exact(Ycmt s t hp next lo hi kinds live ks more top(frame::rest)Records Grow Extends Kept KeptRecords)|].
split;[exact(Ycn0 s t hp lo hi kinds live ks more top(frame::rest)Records Separated NewAbove(fun j J=>proj2(Extends j J))KeptRecords)|].
split;[exact Owned|split].
- rewrite Exit;change(Ykp finish next lo hi ks more);split;[exact LayoutMid|].
exact(conj(Ycn1 _ _ next _ _ LayoutMid GraphMid KeepNew) (YcmR _ _ next lo hi _ _ LayoutMid ValuesMid KeepNew)).
- split;[|split;[exact NewAbove|split;[exact Kept|split;[intros j J;exact(proj2(Extends j J))|split]]]].
2:{ unfold Ya;rewrite(QaN.Ybg(strlit "db")YaH3 eq_refl s t None Run Logic.I);exact DbLocal. }
2:{ split;[intros v V;unfold Ya;rewrite(QaN.Ybg go_key YaH3 eq_refl s t None Run Logic.I);exact V|].
split;[apply(decoded_extras_old mid t next more ks LayoutMid XMid);intros a Below;rewrite Exit;exact(KeepNew a Below)|].
pose proof NextOrder as(_&_&_&_&_&NAl&_).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dw&_&Bw&_).
split.
{ intros q Q Pb;apply(Ydjm mid t next next more ks more ks PathMid LayoutMid NAl(N.le_refl _)); [rewrite Dw,Dc,(proj2 Map),(proj2 M);reflexivity|rewrite Bw,Bc;pose proof(f_equal(@be _ _)Layout)as X;cbn in X;exact(eq_sym X)|intros a Below;rewrite Exit;exact(KeepNew a Below)|intros n0 H;now left|intros n0 H;reflexivity|exact Q|exact Pb]. }
intros L Ab.
assert(AbC:Yx5 callee L live kinds)by(unfold Yx5;rewrite Mem;exact Ab).
assert(AbM:Yx5 mid L more ks).
{ intros q Q Pb key len K Lq a A;destruct(classical_dec(live q))as[Lv|Nv].
- exact(Ydjs callee mid hp L live kinds ks AbC Blocks Old(fun n0 H=>proj2(Extends n0 H))q Lv Pb key len K Lq a A).
- exfalso;exact(NewNP q Q Nv Pb). }
assert(KeepT:forall a,w2n a+8<=w2n next ->memory t a=memory mid a)by(intros a0 B0;rewrite Exit;exact(KeepNew a0 B0)).
intros q Q Pb key len K Lq a A;exact(Ydjs mid t next L more ks ks AbM LayoutMid KeepT(fun n0 _=>eq_refl)q Q Pb key len K Lq a A). }
destruct descends.
+destruct Payload as(p&n0&CurP&CurN&L&H).
exists p,n0;split;[apply Final;[discriminate|discriminate|exact CurP]|].
split;[apply Final;[discriminate|discriminate|exact CurN]|auto].
+destruct Payload as(child&Returned&Live);exists child;split.
*apply Final;[discriminate|discriminate|exact Returned].
*exact Live.
Qed.
End QamO.
Module QamP.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaWd QaWt QaWc QaWu QaVs Qa1I Q53 QgX Q7F Qar Qa0m QAr Qr9 QU Qbg QQ Qa72 QbC.
Open Scope N_scope.
Import QaX5 Qa1I Qalt Qam2 QamL QamO Qalz QamK Qalf QaSw Qa6w.
Local Opaque evaluate.
Definition witness_building_x {F}(s:state 64 F)db arr end_db n lo hi fp:Prop:=exists hp sp top frames mode kinds live,witness_assembly s db arr end_db n lo hi fp hp sp top frames mode kinds live/\asm_extras s top frames mode live kinds hi.
Definition witness_built_x {F}(s:state 64 F)(end_db fp:word 64)lo hi:Prop:=exists hp sp kinds live root,YaH s hp fp sp/\YbD hp fp sp/\ Ykp s hp lo hi kinds live/\ YEj 0(w2n end_db)kinds live/\ Ya s go_key(n2w 0) /\Ya s(strlit "result")root/\YfX live root/\decoded_extras s live kinds.
Local Lemma witness_database_rows_fit {F}(s:state 64 F)db arr n lo hi end_db:YCL s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_&_&_&_&_&_&_&Fit&_);exact Fit. Qed.
Lemma witness_chain_unique m lo lo' hi top fs fs':witness_chain m lo hi top fs ->witness_chain m lo' hi top fs' ->fs=fs'.
Proof.
revert top lo lo' fs';induction fs as[|f rest IH];intros top lo lo' fs' A B;destruct fs' as[|g more].
- reflexivity.
- destruct B as(NZ&_);cbn in A;contradiction.
- destruct A as(NZ&_);cbn in B;contradiction.
- destruct A as(_&_&_&Ff&prev&L&Ta);destruct B as(_&_&_&Fg&prev' &L' &Tb).
rewrite L in L';injection L' as<-.
assert(f=g)as ->.
{ destruct f as[|i],g as[|j];cbn in Ff,Fg.
- reflexivity.
- destruct Fg as(_&T2&_);rewrite Ff in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(_&T2&_);rewrite Fg in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(Ii&_&Ci);destruct Fg as(Ij&_&Cj);rewrite Ci in Cj;injection Cj as Cj.
change(dimword 64)with 18446744073709551616 in Cj.
rewrite !N.mod_small in Cj by lia;subst;reflexivity. }
f_equal;exact(IH prev _ _ more Ta Tb).
Qed.
Theorem witness_assembly_step_x {F}(s t:state 64 F)db arr end_db n lo hi fp:witness_building_x s db arr end_db n lo hi fp ->hi<=heapEnd ->sourceBase<=w2n end_db ->evaluate(snd YhK,s)=(None,t) ->witness_building_x t db arr end_db n lo hi fp \/witness_built_x t end_db fp lo hi.
Proof.
intros(hp&sp&top&frames&mode&kinds&live& [M Arena Ord Top Mode Go DbWord Chain Forest Records Ranges Db DbRange End Cap Payload] &Asm)HiE Base Run.
assert(NZ:forall q,live q ->q<>n2w 0).
{ intros q L Z;subst q;destruct(DbRange _ L)as[X|X];[pose proof(YkQ(kinds(n2w 0)));lia|change(w2n(n2w 0:word 64))with 0 in X;change sourceBase with 2701131776 in Base;lia]. }
pose proof(record_brs_live s hp lo hi kinds live top frames Records)as BrsLive.
assert(Fresh:forall c,w2n hp<=w2n c ->~List.In c(record_brs(memory s)top frames)).
{ intros c C I;pose proof(BrsLive c I)as L;pose proof(proj1(proj1 Forest)c L);pose proof(YkQ(kinds c));lia. }
pose proof Asm as(X&RecS&DupS&ResS).
assert(Map:mapped t)by exact(YI _ _ _ _ Run M).
assert(DbFit:w2n arr+16*n<=w2n hp)by(pose proof(witness_database_rows_fit _ _ _ _ _ _ _ Db);lia).
assert(Owned:YoM s db arr n lo hi).
{ apply(Ycnn _ _ _ _ _ _ _ Db).
exists hp;split;[exact(proj1 Arena)|split;[exact End|exact(proj1(proj2 Ord))]]. }
assert(KeepDb:YO0 s t hp ->YCL t db arr n lo hi end_db).
{ intros Kept;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(Ycno s t db arr n lo hi end_db Db Dom Endian).
intros a Below;apply Kept;lia. }
destruct Payload as[(-> &child&Result&Live)|[(-> &p&length&P&N&Lo&Hi)|(-> &frame&rest& -> &Slot)]].
- destruct frames as[|frame rest].
+change(top=n2w 0)in Chain;subst top.
rewrite(YaA7 s Mode Top)in Run.
destruct(Yc5 _ _ _ _ Run)as(value& [= <-] & ->).
right;exists hp,sp,kinds,live,child.
split;[exact Arena|split;[exact Ord|split;[exact Forest|split;[exact DbRange|split;[apply YaS|]]]]].
split;[exact(Yat _ go_key(ValWord(n2w 0))(strlit "result")child ltac:(discriminate)Result)|split;[exact Live|exact X]].
+destruct(resume_iteration_extras s t hp fp sp top child db arr end_db n lo hi frame rest kinds live M Arena Ord Top Mode Result Live DbWord Go Chain Forest Records Ranges Db DbRange Cap End Asm NZ HiE Run)as(next&parent&frames&mode&ks&more&Rise&P&O&T&Md&D&G&Ch&Trees&Rs&S&Database&Sep&Choice&XT).
left;exists next,sp,parent,frames,mode,ks,more.
split;[|exact XT].
constructor;try assumption;try lia.
destruct Choice as[Stop|Next];[now left|right;now right].
- assert(Config:Yro s hp fp sp top frames 1).
{ split;[exact M|split;[exact Arena|split;[exact Ord|split;[exact Top|split;[exact Mode|split;[exact Chain|]]]]]].
split;[exact(Ycnk s hp lo hi kinds live top frames Records(proj1 Forest))|].
right;right;reflexivity. }
destruct(decode_iteration_extras s t hp fp sp db arr top p length n lo hi frames kinds live Config Owned DbFit Records Ranges Forest X DbWord P N Lo Hi Cap Run)as(next&scratch&parent&frames' &mode&ks&more&Rise& (_&Ptr&Ord' &T&Md&Ch&_&_) &_&Rs&S&Trees&Added&Old&Same&Locals&Choice&XT).
destruct(decode_iteration_new s t hp fp sp db top p length lo hi frames Config DbWord P N Lo Hi Cap Run)as(New0&New2).
destruct(Yb7S s t hp fp sp top frames M Arena Ord Top Mode Chain(Ycnk s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(Above&_).
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top frames Chain(fun a A _ _ _=>Above a A))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT&BrsEq).
left;exists next,scratch,parent,frames',mode,ks,more.
split.
2:{ split;[exact XT|].
destruct Choice as[(-> &child&Child&_)|(-> &f& -> &Shape&_)].
- assert(parent=top)as ->.
{ destruct(Yb7S s t hp fp sp top frames M Arena Ord Top Mode Chain(Ycnk s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(_& [(_&Tt)|(q&Tq&M2&_)]).
- unfold Ya in T,Tt;rewrite Tt in T;injection T as<-;reflexivity.
- unfold Ya in Md,M2;rewrite Md in M2;injection M2 as M2;discriminate M2. }
assert(frames'=frames)as ->.
{ apply(witness_chain_unique(memory t)(w2n scratch)(w2n sp)scratchEnd top);[exact Ch|].
apply(YGZ frames(memory s)(memory t)(w2n sp)(w2n sp)scratchEnd top(N.le_refl _)ltac:(vm_compute;discriminate));[|exact Chain].
intros a(A&_);exact(Above a A). }
split;[exact RecT|split;[rewrite BrsEq;exact DupS|]].
intros _ r R;destruct(New0 r Md R)as[Z|Hi'];[now left|right;rewrite BrsEq;exact(Fresh r Hi')].
- destruct(New2 parent T Md)as(L56&B16).
destruct(Yb7S s t hp fp sp top frames M Arena Ord Top Mode Chain(Ycnk s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(_& [(M0&_)|(q&Tq&M2&Lq&Room&_)]).
{ unfold Ya in Md,M0;rewrite Md in M0;injection M0 as M0;discriminate M0. }
assert(q=parent)as ->by(unfold Ya in T,Tq;rewrite T in Tq;injection Tq as ->;reflexivity).
split;[split;[exists length;split;[exact L56|lia]|rewrite Lq;exact RecT]|].
split;[|intro E;discriminate E].
cbn[record_brs];rewrite Lq;cbn[theWord];rewrite BrsEq.
destruct Shape as[->| ->];[exact DupS|].
pose proof Ch as(_&_&_& (_&T8&_) &_).
destruct(memory t(parent+n2w 16)%w)as[br]eqn:B;cbn[theWord app].
apply NoDup_cons;[exact(Fresh br(B16 T8 br eq_refl))|exact DupS]. }
constructor;try assumption;try lia.
+exact(Locals go_key(n2w 1)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Go).
+exact(Locals(strlit "db")db ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)DbWord).
+exact(KeepDb Old).
+exact(Ycmy 0(w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+destruct Choice as[Child|(-> &f&Frames&Shape&Slot)];[now left|right;right].
split;[reflexivity|exists f,frames;split;[exact Frames|]].
destruct Shape as[->| ->];exact Slot.
- destruct(resolve_iteration_extras s t hp fp sp db arr top n lo hi frame rest kinds live M Arena Ord Owned DbFit Chain Records Ranges Forest X Top Mode DbWord Slot Run)as(next&ks&more&descends&Rise&P&O&T&Md&Ch&Rs&S&_&Trees&NewPayload&Added&Old&Same&DbWord' &Go' &XT).
destruct(resolve_iteration_new s t hp fp sp db arr top n lo hi frame rest kinds live M Arena Ord Owned DbFit Chain Records Ranges Forest Top Mode DbWord Slot Run)as(KeepR&New0).
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top(frame::rest)Chain(fun a A _ _ N80=>KeepR a A N80))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT&BrsEq).
left;exists next,sp,top,(frame::rest),(YaCa descends),ks,more.
split.
2:{ split;[exact XT|split;[exact RecT|split;[rewrite BrsEq;exact DupS|]]].
intros Z r R;destruct(New0 r ltac:(rewrite<-Z;exact Md)R)as[Zr|Hi'];[now left|right;rewrite BrsEq;exact(Fresh r Hi')]. }
constructor;try assumption;try lia.
+exact(Go' _ Go).
+exact(KeepDb Old).
+exact(Ycmy 0(w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+destruct descends.
*right;left;exact(conj eq_refl NewPayload).
*left;exact(conj eq_refl NewPayload).
Qed.
End QamP.
Module QamQ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaWd QaWc QaWu QaVs QaWb Qa1I QcL Qa0X Q53 QgX Q7F Qar QAr Qr9 QU QQ Qa72 QaZ.
Import Ast.
Import Qa0X QcL Q7F QaWd Qar Q53 QgX QaWu QaVs QaWc QaWb QAr Qr9 QT QU QQ QdH QaZ Qg2 Qa1 QaX5 Qa1I QamP Qalf.
Open Scope N_scope.
Local Opaque evaluate.
Lemma witness_assembly_after_tick_x {F}(s:state 64 F)db arr end_db n lo hi fp:witness_building_x s db arr end_db n lo hi fp ->witness_building_x(dec_clock s)db arr end_db n lo hi fp.
Proof.
intros(hp&sp&top&frames&mode&kinds&live&Inv&Asm).
exists hp,sp,top,frames,mode,kinds,live.
split;[|exact Asm].
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(Ycmt s(dec_clock s)hp hp lo hi kinds live kinds live top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.
Theorem witness_loop_builds_x {F}(s t:state 64 F)db arr end_db n lo hi fp:witness_building_x s db arr end_db n lo hi fp ->hi<=heapEnd ->sourceBase<=w2n end_db ->evaluate(witness_scan,s)=(None,t) ->witness_built_x t end_db fp lo hi.
Proof.
remember(clock s)as ticks eqn:Tick;revert s t Tick.
induction ticks as[ticks IH]using(well_founded_induction N.lt_wf_0).
intros s t Clock Build HiE Base Run.
pose proof Build as(_&_&_&_&_&_&_& [_ _ _ _ _ Go _ _ _ _ _ _ _ _ _ _] &_).
unfold witness_scan in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Guard:eval s(fst YhK)=Some(ValWord(n2w 1))).
{ change(eval s(Cmp asm.NotEqual(Var Local go_key)(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn[eval];rewrite Go;reflexivity. }
rewrite Guard in Run;cbn[ValWord]in Run.
assert(Yes:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by reflexivity.
rewrite Yes in Run.
destruct(clock s=?0)eqn:ClockZero;[discriminate Run|].
apply N.eqb_neq in ClockZero.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(snd YhK,dec_clock s))as[[exit|]u]eqn:Body.
- pose proof(YaUJ _ _ _ Body)as Ordinary.
destruct exit;try contradiction;discriminate Run.
- destruct(witness_assembly_step_x(dec_clock s)u db arr end_db n lo hi fp(witness_assembly_after_tick_x _ _ _ _ _ _ _ _ Build)HiE Base Body)as[Next|Finished].
+pose proof(evaluate_clock _ _ _ _ Body)as Used.
cbn[dec_clock set_clock clock]in Used.
exact(IH(clock u)ltac:(lia)u t eq_refl Next HiE Base Run).
+destruct Finished as(hp&sp&ks&more&root&Arena&Ord&Forest&Sep&Stop&R&Live&XT).
change(evaluate(witness_scan,u)=(None,t))in Run.
rewrite(YaA8 u Stop)in Run;injection Run as<-.
exists hp,sp,ks,more,root;exact(conj Arena(conj Ord(conj Forest(conj Sep(conj Stop(conj R(conj Live XT))))))).
Qed.
Definition returns_witness_forest_x {F}(s:state 64 F)program(initial fp:word 64)lo hi:Prop:=forall ret t,evaluate(program,s)=(Some(panSem.Return ret),t) ->exists hp sp kinds live root,ret=ValWord root/\YaH t hp fp sp/\YbD hp fp sp/\ Ykp t hp lo hi kinds live/\YEj 0(w2n initial)kinds live/\YfX live root/\ decoded_extras t live kinds.
Local Lemma witness_forest_declarations_x {F} p(s:state 64 F)initial fp lo hi:after_declarations s p(fun u=>returns_witness_forest_x u(drop_declarations p)initial fp lo hi) ->returns_witness_forest_x s p initial fp lo hi.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations].
intros H ret t Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(arg&u&V&Eval& ->).
exact(IH p _(H _ V)ret u Eval).
Qed.
Theorem witness_body_extras {F}(s:state 64 F) (hp fp sp db arr input size:word 64)n lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->returns_witness_forest_x s(Yh guestFn__decode_witness_node_body)hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap.
apply witness_forest_declarations_x.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold returns_witness_forest_x.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp PV curn NV mode[= <-]slot[= <-]go[= <-].
cbn[eval set_var set_locals locals]in PV,NV.
rewrite !FLOOKUP_UPDATE,P in PV;injection PV as<-.
rewrite !FLOOKUP_UPDATE,N in NV;injection NV as<-.
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(T:Ya entry YbB(n2w 0)).
{ unfold entry,Ya,YbB;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mode:Ya entry YeL(n2w 1)).
{ unfold entry,Ya,YeL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Build:witness_building_x entry db arr hp n lo hi fp).
{ exists hp,sp,(n2w 0),[],1,(fun _=>hashed_block),(fun _=>False).
split.
2:{ split;[split;[intros q[]|intros q[]]|split;[exact Logic.I|split;[constructor|intro E;discriminate E]]]. }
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
- apply(Ycno s entry db arr n lo hi hp(Ycnm s db arr n lo hi hp Db(proj1 Arena)Extent));reflexivity.
- intros node[].
- reflexivity.
- exact Cap.
- right;left;split;[reflexivity|exists input,size].
unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
exact(conj eq_refl(conj eq_refl(conj Low High))). }
intros ret t Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:Loop.
- injection Run as Eq _;subst res.
assert(Rank:Y4O entry(Yph(w2n sp-w2n fp)[]1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yro;split;[exact M|split;[exact Arena|split;[exact Order|]]].
split;[exact T|split;[exact Mode|split;[reflexivity|split;[exact Logic.I|right;right;reflexivity]]]]. }
assert(Frame:YaUH entry fp)by(exists hp,sp;split;assumption).
destruct(witness_scan_frame _ entry fp Rank Frame _ _ Loop Logic.I)as(Bad&_);discriminate Bad.
- destruct(witness_loop_builds_x entry u db arr hp n lo hi fp Build ltac:(destruct Order as(_&HC&_);change heapEnd with 33806089704;change scratchStart with 2952790016 in HC;lia)(proj1 Order)Loop)as(next&scratch&kinds&live&root&Pointers&ArenaOrder&Forest&Sep&_&Result&Live&XT).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Result in Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run].
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Pointers(conj ArenaOrder(conj Forest(conj Sep(conj Live XT)))))).
Qed.
End QamQ.
Module QamR.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa7N Qar Qad QaVs QaVt QaWc Qae QaWd Qa1 QU QT QN QQ QaA Qr9 Qax.
Open Scope N_scope.
Import QaX7 QamQ Qalf QafN Qsr.
Local Opaque evaluate Yi.
Local Lemma returning_cleanup_arguments {F} dst f args eid key cleanup cleanup_args tail(s t:state 64 F)out:evaluate(Seq(panLang.Call(Some(Some(Local,dst),Some(eid,(key,YaCn eid key cleanup cleanup_args))))f args)tail,s)=(Some(panSem.Return out),t) ->exists vs pc ls rt v z,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(pc,(ls,rt)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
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
lazymatch type of Run with context[evaluate(YaCn _ _ _ _,?entry)]=>set(handler:=entry)in*end.
destruct(evaluate(YaCn _ _ _ _,handler))as[[r|]u]eqn:H;[injection Run as -> ->|].
all:exfalso;eapply YaCo;[exact H|exact Logic.I].
Qed.
Local Lemma witness_database_same_frame {F}(s t:state 64 F)hp db arr n lo hi:Yn s hp ->w2n hp<=w2n Yy ->w2n arr+16*n<=w2n hp ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YoM s db arr n lo hi ->YoM t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(Yckz s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(Ycl0 s t arr hp n lo hi Fits(proj2(Yckw s db arr n lo hi Db)) (fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
Theorem mpt_cleanup_extras {F}(s:state 64 F) (hp fp sp db arr input size:word 64)n lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->returns_witness_forest_x s(Yh guestFn__decode_witness_node_mpt)hp fp lo hi.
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
assert(Dbc:YoM callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent);try reflexivity;exact Db. }
assert(W:Ya callee(strlit "db")db/\Ya callee(strlit "p")input/\Ya callee(strlit "n")size).
{ unfold callee,Ya;cbn[set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(witness_body_extras callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap value mid Call)as(next&scratch&kinds&live&root& -> &Ptrs&Ord&Forest&Sep&In&XT).
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in*end.
assert(Ret:Ya returning(strlit "nd")root)by(unfold returning,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yb8m returning z(strlit "nd")root ret Ret Finish)as(-> & ->).
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Ptrs(conj Ord(conj Forest(conj Sep(conj In XT)))))).
Qed.
Theorem witness_node_extras {F}(s t:state 64 F) (hp fp sp db arr input size:word 64)n lo hi ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return ret),t) ->exists next kinds live root,ret=ValWord root/\YaH t next fp sp/\YbD next fp sp/\ Ykp t next lo hi kinds live/\YEj 0(w2n hp)kinds live/\YfX live root/\ decoded_extras t live kinds.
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
assert(Dbc:YoM callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent);try reflexivity;exact Db. }
assert(W:Ya callee(strlit "db")db/\Ya callee(strlit "p")input/\Ya callee(strlit "n")size).
{ unfold callee,Ya;cbn[set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(mpt_cleanup_extras callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap item parsed Parse)as(next&scratch&kinds&live&root& -> &Ptrs&Ord&Forest&Sep&In&XT).
assert(NoReturn:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "mark")],a)<> (Some(panSem.Return w),b)).
{ intros a b w H.
destruct(YbP _ _ _ _ _ H Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_).
discriminate Bad. }
destruct(YdO _ _ _ _ _ NoReturn After)as(released&Rel&Finish).
destruct(YbP _ _ _ _ _ Rel Logic.I)as(args' &pc' &ls' &rt' &value&done0&Args' &Look' &Ran&_& ->).
set(before:=set_var(strlit "nd")(ValWord root)(set_locals(locals start)parsed))in*.
assert(Mark:Ya before(strlit "mark")sp).
{ unfold before,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval before)[Var Local(strlit "mark")]=Some args')in Args'.
cbn[extra.OPT_MMAP eval]in Args';rewrite Mark in Args';injection Args' as<-.
unfold before in Look';cbn[set_var set_locals code]in Look'.
rewrite(proj1(YI _ _ _ _ Parse M))in Look'.
destruct(YaCq _ _ _ _ _ _ _ Look' Ran)as[G Mem].
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in*end.
assert(R:Ya returning(strlit "nd")root).
{ unfold returning,before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Yb8m returning exit(strlit "nd")root ret R Finish)as(-> & ->).
exists next,kinds,live,root;split;[reflexivity|split;[|split]].
- change(YaH done0 next fp sp).
destruct Ptrs as(Hp&Fp&_);unfold YaH;rewrite G,!FLOOKUP_UPDATE;exact(conj Hp(conj Fp eq_refl)).
- destruct Ord as(Base&Limit&_&_&_&Al&_).
destruct Order as(_&_&Floor&Between&High' &_&Fp&Sp).
exact(conj Base(conj Limit(conj Floor(conj Between(conj High'(conj Al(conj Fp Sp))))))).
- split;[|split;[exact Sep|split;[exact In|]]].
+change(Ykp done0 next lo hi kinds live);unfold Ykp in*.
rewrite Mem;exact Forest.
+change(decoded_extras done0 live kinds);unfold decoded_extras,witness_edges,Ylm in*;rewrite Mem;exact XT.
Qed.
End QamR.
Module QamS.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qa0z QaWu QaWc QaWb Q53 Q7F QgX Qar Qad QaWd QAr Qr9 QaC QU QQ.
Import finite_map.
Import panSem.
Import QaWy QaX3 QgX Qar Qad Q7F QaWd QaWc QaWu QaWb QAr Qr9 QaWq QaC QU QaN QQ Qalf Qalt Qam1 Qalz Q53 Qa0z Qam2 Qam4 QZs Qa1D Qam3 QWU.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Ydl7 {F}(s t:state 64 F) (hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s YeL(n2w 0) ->Ya s(strlit "result")child ->YfX live child ->Ya s(strlit "db")db ->Ya s go_key(n2w 1) ->witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->Ykp s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(frame::rest) ->separated_record_arrays(memory s)top(frame::rest)kinds live ->YCL s db arr n lo hi end_db ->YEj 0(w2n end_db)kinds live ->hi<=w2n hp ->w2n end_db<=w2n hp ->asm_extras s top(frame::rest)0 live kinds hi ->(forall n,live n ->n<>n2w 0) ->hi<=heapEnd ->Yxa s(w2n hp)live kinds ->record_paths s top(frame::rest)(w2n hp)live kinds ->evaluate(snd YhK,s)=(None,t) ->exists next parent frames mode ks more,w2n hp<=w2n next/\YaH t next fp sp/\YbD next fp sp/\ Ya t YbB parent/\Ya t YeL(n2w mode) /\ Ya t(strlit "db")db/\Ya t go_key(n2w 1) /\ witness_chain(memory t)(w2n sp)scratchEnd parent frames/\ Ykp t next lo hi ks more/\ active_witness_records t next lo hi ks more parent frames/\ separated_record_arrays(memory t)parent frames ks more/\ YCL t db arr n lo hi end_db/\ YEj 0(w2n end_db)ks more/\ ((mode=0/\exists node,Ya t(strlit "result")node/\YfX more node) \/ (mode=2/\exists f tail,frames=f::tail/\Ya t(strlit "slot")(n2w(YcnU f)))) /\ asm_extras t parent frames mode more ks hi/\ Yxa t(w2n next)more ks/\record_paths t parent frames(w2n next)more ks/\ (forall L,L<=w2n hp ->Yx5 s L live kinds ->record_above s top(frame::rest)L ->Yx5 t L more ks/\record_above t parent frames L).
Proof.
intros M Arena Order Top Mode Child Live Db Go Chain Forest Records Separated Owned Prefix Hi End Asm NZ HiE Paths RecP Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(DomT&_&BeT&_).
pose proof Chain as ChainC.
destruct(hash_entry_extras s t hp fp sp top child db arr end_db n lo hi frame rest kinds live M Arena Order Top Mode Child Live Chain Forest Records Separated Owned Prefix Run)as(entry&last&Arm&Exit&Map&Ptrs&Ch&Trees&Records' &Sep&Owned' &Locals&WritesE&AboveE).
destruct(evaluate_invariants _ _ _ _ Arm)as(DomA&_&BeA&_).
assert(DomL:memaddrs t=memaddrs last)by(rewrite Exit;reflexivity).
assert(BeL:be t=be last)by(rewrite Exit;reflexivity).
assert(MemL:memory t=memory last)by(rewrite Exit;reflexivity).
assert(DomE:memaddrs entry=memaddrs s)by(rewrite<-DomA,<-DomL;exact DomT).
assert(BeE:be entry=be s)by(rewrite<-BeA,<-BeL;exact BeT).
pose proof(w2n_lt hp)as HpL.
destruct(Ydk2 s entry hp live kinds(proj1 Forest)WritesE)as(ExE&HdE).
pose proof(Ydk0 s entry(w2n hp)live kinds HpL DomE BeE ExE HdE Paths)as PathsE.
pose proof(Ydk1 s entry(w2n sp)top(frame::rest)(w2n hp)live kinds ChainC HpL RecP DomE BeE ExE(fun a A _ _ _=>AboveE a A))as RecPE.
assert(ExL:forall fl lv kd a,memory t a<>memory last a ->YxJ lv kd a \/fl<=w2n a)by(intros fl lv kd a Cg;exfalso;apply Cg;rewrite MemL;reflexivity).
assert(ToT:forall fl lv kd,fl<dimword 64 ->Yxa last fl lv kd ->Yxa t fl lv kd).
{ intros fl lv kd Cap Pl;apply(Ydk0 last t fl lv kd Cap DomL BeL(ExL fl lv kd));[|exact Pl].
intros;rewrite MemL;split;reflexivity. }
assert(ToR:forall fl lv kd pa fs,fl<dimword 64 ->witness_chain(memory last)(w2n sp)scratchEnd pa fs ->record_paths last pa fs fl lv kd ->record_paths t pa fs fl lv kd).
{ intros fl lv kd pa fs Cap Cl Rl;apply(Ydk1 last t(w2n sp)pa fs fl lv kd Cl Cap Rl DomL BeL(ExL fl lv kd)).
intros;rewrite MemL;reflexivity. }
assert(AsmE:asm_extras entry top(frame::rest)0 live kinds hi).
{ destruct Asm as(XS&RecS&DupS&ResS).
pose proof(chain_cells_from_frame(memory s)(memory entry)(w2n sp)top(frame::rest)ChainC(fun a A _ _ _=>AboveE a A))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecE&BrsE).
split;[exact(extras_hash_writes s entry hp live kinds(proj1 Forest)XS WritesE)|split;[exact RecE|split;[rewrite BrsE;exact DupS|]]].
intros _ r R;pose proof(Locals(strlit "result")child ltac:(discriminate)Child)as CE.
unfold Ya in R,CE;rewrite CE in R;injection R as<-;rewrite BrsE;exact(ResS eq_refl child Child). }
assert(Final:forall name w,name<>strlit "hash" ->Ya last name w ->Ya t name w).
{ intros name w Ne W;rewrite Exit;apply YcJ;[congruence|exact W]. }
assert(RecordLeave:forall heap ks more parent frames,active_witness_records last heap lo hi ks more parent frames ->active_witness_records t heap lo hi ks more parent frames).
{ intros heap ks more parent frames Recorded.
apply(Ycmt last t heap heap lo hi ks more ks more parent frames Recorded); [reflexivity|intros node In;auto|intros a _;rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(DatabaseLeave:YCL last db arr n lo hi end_db ->YCL t db arr n lo hi end_db).
{ intros H;apply(Ycno last t db arr n lo hi end_db H); [rewrite Exit;reflexivity|rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(CE:forall L,Yx5 s L live kinds ->Yx5 entry L live kinds).
{ intros L Ab nd In Pb kx lx Kx Lx ax Ax;rewrite(proj1(HdE nd In Pb))in Kx;rewrite(proj2(HdE nd In Pb))in Lx;exact(Ab nd In Pb kx lx Kx Lx ax Ax). }
assert(RAE:forall L,record_above s top(frame::rest)L ->record_above entry top(frame::rest)L).
{ intros L RA;exact(Ydjt s entry(w2n sp)top(frame::rest)L ChainC RA(fun a A _ _ _=>AboveE a A)). }
assert(CL:forall L lv kd,Yx5 last L lv kd ->Yx5 t L lv kd)by(intros L lv kd C0;unfold Yx5;rewrite MemL;exact C0).
assert(RL:forall L pa fs,witness_chain(memory last)(w2n sp)scratchEnd pa fs ->record_above last pa fs L ->record_above t pa fs L)by(intros L pa fs C0 R0;exact(Ydjt last t(w2n sp)pa fs L C0 R0(fun a _ _ _ _=>f_equal(fun m=>m a)MemL))).
rewrite(YaFn s top Mode Top(proj1 Chain))in Run.
assert(Db':Ya t(strlit "db")db).
{ unfold Ya;rewrite(QaN.Ybg(strlit "db")YaFl eq_refl s t None Run Logic.I).
exact Db. }
assert(Go':Ya t go_key(n2w 1)).
{ unfold Ya;rewrite(QaN.Ybg go_key YaFl eq_refl s t None Run Logic.I).
exact Go. }
assert(T:Ya entry YbB top)by exact(Locals YbB top ltac:(discriminate)Top).
assert(Md:Ya entry YeL(n2w 0))by exact(Locals YeL(n2w 0)ltac:(discriminate)Mode).
assert(R:Ya entry(strlit "result")child)by exact(Locals(strlit "result")child ltac:(discriminate)Child).
destruct frame as[|slot].
- destruct(ext_state_extras entry last hp fp sp top child db arr end_db n lo hi rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix End AsmE HiE Arm)as(parent&Rise&A&O&P&Mode' &Result&C&New&Active&S&Database&Disjoint&XL).
destruct(Ydjy entry last hp fp sp top child lo hi rest kinds live Map Ptrs Order T R Live Ch Trees PathsE RecPE Arm)as(PT&RT&CT).
pose proof Ch as(_&LowE&_&_&saved&LinkE&_).
destruct(YaHd entry last hp fp sp top saved Map Ptrs Order T LinkE LowE Arm)as(PS&_).
assert(PE:parent=saved)by(unfold Ya in P,PS;rewrite P in PS;injection PS as E;exact E).
subst parent;rewrite LinkE in RT;cbn[theWord]in RT.
exists(Yac hp(n2w 56)),saved,rest,0,(Ygy kinds hp extension_block),(fun node=>live node \/node=hp).
split;[exact Rise|split;[rewrite Exit;exact A|split;[exact O|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Disjoint|]]].
split;[left;split;[reflexivity|exists hp;split;[apply Final;[discriminate|exact Result]|right;right;reflexivity]]|].
split;[apply(asm_transfer last t saved rest 0 _ _ hi XL);[rewrite Exit;reflexivity|]|].
{ intros _ r Rt;pose proof(Final(strlit "result")hp ltac:(discriminate)Result)as Ht;unfold Ya in Rt,Ht;rewrite Ht in Rt;injection Rt as<-;exact Result. }
split;[exact(ToT _ _ _(w2n_lt _)PT)|split;[exact(ToR _ _ _ _ _(w2n_lt _)C RT)|]].
intros L _ Ab RA;destruct(CT L(CE L Ab)(RAE L RA))as(C1&R1);rewrite LinkE in R1;cbn[theWord]in R1.
exact(conj(CL _ _ _ C1)(RL _ _ _ C R1)).
- destruct(branch_state_extras entry last hp fp sp top child db arr end_db n lo hi slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix Hi End AsmE NZ HiE Arm)as(parent&frames&mode&P&Mode' &A&C&New&Active&S&Database&Cases&XB).
destruct(Ydk4 entry last hp fp sp top child lo hi slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Hi PathsE RecPE Arm)as(PT&CB&RF).
pose proof(ToT _ _ _ HpL PT)as PT'.
pose proof(ToR _ _ _ _ _ HpL C(proj1(RF parent frames P C)))as RT'.
assert(CT':forall L,L<=w2n hp ->Yx5 s L live kinds ->record_above s top(BranchFrame slot::rest)L ->Yx5 t L live kinds/\record_above t parent frames L).
{ intros L _ Ab RA;exact(conj(CL _ _ _(CB L(CE L Ab)))(RL _ _ _ C(proj2(RF parent frames P C)L(RAE L RA)))). }
exists hp,parent,frames,mode,kinds,live.
split;[reflexivity|split;[rewrite Exit;exact A|split;[exact Order|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Prefix|]]].
destruct Cases as[(-> &node&Node&In)|(-> &j&Frames&Slot)].
+split;[left;split;[reflexivity|exists node;split;[apply Final;[discriminate|exact Node]|exact In]]|].
split;[apply(asm_transfer last t parent frames 0 _ _ hi XB);[rewrite Exit;reflexivity|]|exact(conj PT'(conj RT' CT'))].
intros _ r Rt;pose proof(Final(strlit "result")node ltac:(discriminate)Node)as Ht;unfold Ya in Rt,Ht;rewrite Ht in Rt;injection Rt as<-;exact Node.
+split;[right;split;[reflexivity|exists(BranchFrame j),rest;split;[exact Frames|apply Final;[discriminate|exact Slot]]]|].
split;[apply(asm_transfer last t parent frames 2 _ _ hi XB);[rewrite Exit;reflexivity|intro E;discriminate E]|exact(conj PT'(conj RT' CT'))].
Qed.
End QamS.
Module QamT.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qar Qax Qa16 Qa74 Qa19 Qsg Qa7 QaWZ QyP Qa72 QaWa QamJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma descriptor_field_write {F}(s t:state 64 F)q writes arr program out:List.Forall(fun x:N*word 64=>fst x<dimword 64)writes -> (forall old,offset_value writes 24 old=panSem.Word arr) ->store_trace s q(Yus q)writes program ->evaluate(program,s)=(Some(panSem.Return out),t) ->memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros Fits Arr Trace Run.
destruct(YaAQ s s t _ _ _ _ out eq_refl Trace Run)as(_&_&Writes).
rewrite Writes,YXF;[apply Arr|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma length_field_write {F}(s t:state 64 F)q writes len program out:List.Forall(fun x:N*word 64=>fst x<dimword 64)writes -> (forall old,offset_value writes 56 old=panSem.Word len) ->store_trace s q(Yus q)writes program ->evaluate(program,s)=(Some(panSem.Return out),t) ->memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(YaAQ s s t _ _ _ _ out eq_refl Trace Run)as(_&_&Writes).
rewrite Writes,YXF;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma Ydl8 {F}(s t:state 64 F)q writes len program out:List.Forall(fun x:N*word 64=>fst x<dimword 64)writes -> (forall old,offset_value writes 64 old=panSem.Word len) ->store_trace s q(Yus q)writes program ->evaluate(program,s)=(Some(panSem.Return out),t) ->memory t(q+n2w 64)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(YaAQ s s t _ _ _ _ out eq_refl Trace Run)as(_&_&Writes).
rewrite Writes,YXF;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma Ydl9 {F}(s t:state 64 F)q writes len program out:List.Forall(fun x:N*word 64=>fst x<dimword 64)writes -> (forall old,offset_value writes 72 old=panSem.Word len) ->store_trace s q(Yus q)writes program ->evaluate(program,s)=(Some(panSem.Return out),t) ->memory t(q+n2w 72)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(YaAQ s s t _ _ _ _ out eq_refl Trace Run)as(_&_&Writes).
rewrite Writes,YXF;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Theorem YdlA {F}(s t:state 64 F)hp fp sp arr ptr len path plen flag lo hi out:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "arr")arr ->w2n arr+32<=w2n hp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]) ->Yrp s arr 2 lo hi ->evaluate(YaGz,s)=(Some(panSem.Return out),t) ->exists q,out=Yus q/\Ycmo t q arr 2 lo hi/\ memory t(q+n2w 8)%w=panSem.Word(n2w 1) /\memory t(q+n2w 56)%w=panSem.Word len/\ memory t(q+n2w 64)%w=panSem.Word path/\memory t(q+n2w 72)%w=panSem.Word plen.
Proof.
intros C Ptr O Arr Space P N Cn Rows Run.
pose proof(Yb7h s t hp fp sp arr ptr len path plen flag out C Ptr O Arr P N Cn Run)as Keep.
apply after_mpt_guard in Run;[|exact C].
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec")(ValWord q)(set_locals(locals s)z)in w2n q+88<=dimword 64 ->evaluate(Y93(strlit "rec"),entry)=(Some(panSem.Return out),u) ->out=Yus q/\ (memory u(q+n2w 24)%w=panSem.Word arr/\memory u(q+n2w 8)%w=panSem.Word(n2w 1) /\memory u(q+n2w 56)%w=panSem.Word len/\ memory u(q+n2w 64)%w=panSem.Word path/\memory u(q+n2w 72)%w=panSem.Word plen) /\ forall a,Yym q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:Ya entry(strlit "rec")q/\Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")ptr/\Ya entry(strlit "n")len/\ FLOOKUP(locals entry)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
destruct Keys as(Q&A&Ps&Ns&Word).
destruct(YaAZ entry u q arr ptr len path plen flag out Q A Ps Ns Word Fit Tail)as(Val&_&Tag&Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(descriptor_field_write entry u q(YaAS arr ptr len path plen)arr _ out ltac:(repeat constructor)ltac:(reflexivity) (YaAU _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail).
- split;[exact Tag|].
split;[exact(length_field_write entry u q(YaAS arr ptr len path plen)len _ out ltac:(repeat constructor)ltac:(reflexivity) (YaAU _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail)|].
split;[exact(Ydl8 entry u q(YaAS arr ptr len path plen)path _ out ltac:(repeat constructor)ltac:(reflexivity) (YaAU _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail)|].
exact(Ydl9 entry u q(YaAS arr ptr len path plen)plen _ out ltac:(repeat constructor)ltac:(reflexivity) (YaAU _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail). }
destruct(YaHG(strlit "rec")s t hp fp sp out _ C Ptr O Ready Run)as(q&u&Val&Mem& (Field&Tag&Len56&K64&K72) &_).
exists q;split;[exact Val|split;[split|rewrite Mem;exact(conj Tag(conj Len56(conj K64 K72)))]].
- rewrite Mem;exact Field.
- exact(Ycmn s t arr 2 hp lo hi Keep Space Rows).
Qed.
End QamT.
Module QamU.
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
Import QN QT QU QQ Qbe Qaa QbC QaZ Qad QaIw QAr Qar Qae QaC QgX.
Import Parameters.
Import Qar QAr QaM QgX.
Import alignment.
Import Qar Qlc QgX.
Import ProtectedGlobal.
Import QaSw QIh Q84 QZs QWU QAT QdH QaC QaM Qsr QyY Qr9 QaQ QAr Qae.
Import finite_map alist.
Import QN QT QU QJ QIh Qad QaZ Qbg QaQ QyY Qaa Qr9 QoR Qar QgX QaC QaK QgM QaX QAT QaO QQ QbX QaT.
Import SourceSemantics.
Import Qsr QZs QaSw QAr QaQ Qae.
Import panSem.
Import asm.
Import Qae Qar Qsr QaWd QaWc QAr QaQ QyY QT Qbg QaK QaO QiF Qad QN Qa7 QU QaM QJ QaC QbC QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QaO QaK QgI QyP Qf0 Qar QtU QbX QbY Qbe Qr7 QgX QyY Qg2 Qsr QaSw QAr QaQ Qae QZs.
Import Base.
Import QaSw QtU QaWY Qa16 Qa13 Qa1C Qa6w Qa1B Qa7 Qa1A Qa19 Qa76 Qa18 QyP QaWZ QaK QaO QaWa QaVt QN Qab QaWy QaX3 Qa0Y Qbg Qa72 QbC Qa1I Q7F Q53 QgX QaWb QdH QaZ QaC Qg2 QaQ Qsr QyY QaWS QaVs Qar Qad QT QU QQ QAr.
Import Qr9 QaWc Qae Qaa QaWj QaWk QaX5 QaWd Qam3 QWU.
Open Scope N_scope.
Import QaWj Qa1C Qa6w Qa1B Qa7 Qa1A Qa19 Q7F QaWb QaWa Qa1I QgX Q53 Qa0Y Qar Qad Qa76 Qa18 QaWd QaWS QaQ QAr Qr9 QaVs QaVt Qae Qaa QT QQ QN QU QaC QaZ Qa72 QyP QaWZ Qbg QaK QaO QbC QaWc Qalf QamK Qaly QZs QamL QamT Qam4 Qa74 QIh Q84 Qalw Qalx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma trie_blocks_raise hp upper kinds live:hp<=upper ->YjO hp live kinds ->YjO upper live kinds.
Proof.
intros Grow[Fit Sep];split;[intros n In;exact(N.le_trans _ _ _(Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends(hp base:word 64)kinds live kind:YjO(w2n hp)live kinds ->w2n hp<=w2n base ->forall node,live node ->(live node \/node=base) /\Ygy kinds base kind node=kinds node.
Proof.
intros(Fit&_)Grow n In;split;[left;exact In|].
unfold Ygy;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn[Yc6]in Fit;lia.
Qed.
Local Example witness_list_binding_shape:list_site=Ycmk.
Proof. reflexivity. Qed.
Local Example list_slices_lookup:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma list_slice_call_args(data rem:word 64):lookup_code Yi(strlit "rlp_list_to_slices")[ValWord data;ValWord rem]=Some(Yh guestFn_rlp_list_to_slices, (FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord rem),Comb[One;One])).
Proof.
unfold lookup_code;rewrite list_slices_lookup.
match goal with|- (if ?test then _ else _)=_=>assert(Check:test=true)by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);rewrite Check;reflexivity end.
Qed.
Local Lemma YdlB(m:YxU)q f g:YKw m q f ->YKw m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn[YKw];try reflexivity.
- intros A(_&B&_);rewrite A in B;discriminate B.
- intros(_&A&_)B;rewrite A in B;discriminate B.
- intros(I&_&A) (J&_&B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.
Theorem YdlC {F}(s t:state 64 F) (hp fp sp input size:word 64)lo hi kinds live out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->Ykp s hp lo hi kinds live ->decoded_extras s live kinds ->Yxa s(w2n hp)live kinds ->evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->exists next ks more,Yn t next/\w2n hp<=w2n next/\ Ykp t next lo hi ks more/\ (forall n,live n ->more n/\ks n=kinds n) /\ Ycmx(w2n hp)live more/\ YcnG t next lo hi ks more out/\decoded_extras t more ks/\Yxa t(w2n next)more ks/\ (forall L,L<=w2n hp ->Yx5 s L live kinds ->Yx5 t L more ks) /\ (forall q,out=Yus q ->YKw(memory t)q ExtensionFrame ->exists key len,memory t(q+n2w 64)%w=panSem.Word key/\memory t(q+n2w 72)%w=panSem.Word len/\ (len=n2w 0 \/YzV t key len(w2n next)) /\YiR(YNd key(w2n len))(YxJ more ks) /\ (forall a,YNd key(w2n len)a ->w2n hp<=w2n a)).
Proof.
intros M Arena Order P N Low High Upper(Layout&Graph&Values)Extras Paths Run.
destruct(evaluate_invariants _ _ _ _ Run)as(DomR&_&BeR&_).
pose proof(Yb7l s t hp fp sp input size out M Arena Order P N Run)as Keep.
pose proof(decoded_extras_old s t hp live kinds Layout Extras Keep)as OldX.
pose proof Order as(HBase&HCap&_&_&_&HAl&_).
assert(Below:forall n,live n ->w2n n+Yc6(kinds n)<=w2n hp)by exact(proj1 Layout).
pose proof(Ycn1 _ _ hp _ _ Layout Graph Keep)as Structure.
pose proof(YcmR _ _ hp lo hi _ _ Layout Values Keep)as Payload.
destruct(Ydjo s t hp fp sp input size lo hi out M Arena Order P N Low High Upper Run)as[(Empty&End)|(count&entry&final&Map&Pointers&ArenaOrder&Size&Arr&Rows&Pe&Ne&BeE&Mem&G&Case)].
{ exists hp,kinds,live;split;[exact(proj1 End)|split;[lia|]].
split;[exact(conj Layout(conj Structure Payload))|split;[intros q Q;auto|]].
split;[intros q Q;now left|].
split;[left;exists(n2w 0);split;[exact Empty|left;reflexivity]|split;[exact OldX|]].
split;[intros q Q Pb;exact(Ydjm s t hp hp live kinds live kinds Paths Layout HAl(N.le_refl _)DomR BeR Keep(fun n I=>or_introl I)(fun n I=>eq_refl)q Q Pb)|].
split;[intros Lb _ Ab q Q Pb kx lx Kx Lq ax Ax;exact(Ydjs s t hp Lb live kinds kinds Ab Layout Keep(fun _ _=>eq_refl)q Q Pb kx lx Kx Lq ax Ax)|].
intros q0 Hq _;rewrite Empty in Hq;unfold Yus in Hq;discriminate Hq. }
destruct Case as[(-> &Pair)|(-> &Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=Yac hp(n2w 32))in*.
destruct(Ydjj entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)as(arm&end_arm&base&path&plen&flag&MappedArm&PtrArm&OrderArm&GrowArm&OldCells&A&Ps&Ns&Compact&GArm&MArm&Arm&PathEq&PathFit&PathNib&BeArm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(Ycmn entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(YaH0 arm end_arm out Arm)as[Leaf|Extension].
+destruct(Ydjl arm end_arm base fp sp hp path plen flag input size lo hi out MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia)Compact Ps Ns Leaf)as(ptr&len&Answer&Value&Length&L&H&Tag&Cache16&K32&K40&LeafOld&LeafDom&LeafBe).
destruct(YaH2 arm end_arm base fp sp path plen flag input size out MappedArm PtrArm OrderArm Compact Ps Ns Leaf)as(_&Room&Next&ONext&_).
set(next:=Yac base(n2w 64))in*.
set(ks:=Ygy kinds base leaf_block).
set(more:=fun n=>live n \/n=base).
pose proof(Ycn2(memory t)(memory t)base(w2n next)lo hi kinds live leaf_block(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)Room Structure Payload(fun _ _=>eq_refl)ltac:(rewrite Mem,MArm;exact Tag)Logic.I(YcmT(memory t)base lo hi ptr len ltac:(rewrite Mem,MArm;exact Value)ltac:(rewrite Mem,MArm;exact Length)L H))as(New&NewGraph&NewValue).
exists next,ks,more;split;[unfold Yn;rewrite G,GArm;exact(proj1 Next)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q[Q| ->];[now left|right;lia]|].
split;[left;exists base;split;[exact Answer|right;right;reflexivity]|].
pose proof OrderArm as(BLo&_&_&_&_&BAl&_);pose proof ONext as(_&NHi&_).
split.
2:{ split;[|split;[|intros q0 Hq _;rewrite Answer in Hq;unfold Yus in Hq;discriminate Hq]].
2:{ intros Lb LeL Ab q[Q| ->]Pb kx lx Kx Lq ax Ax.
- refine(Ydjs s t hp Lb live kinds(Ygy kinds base leaf_block)Ab Layout Keep _ q Q Pb kx lx Kx Lq ax Ax).
intros r R;unfold Ygy;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(YkQ(kinds base));lia|reflexivity].
- rewrite Mem,MArm,K32 in Kx;injection Kx as<-;rewrite Mem,MArm,K40 in Lq;injection Lq as<-.
pose proof HAl as HA8;apply aligned_w2n in HA8;change(w2n hp mod 8=0)in HA8.
assert(Fit:w2n hp<=w2n path/\w2n path+w2n plen<dimword 64)by(pose proof(w2n_lt base);subst path;lia).
pose proof(Ydjr path plen(w2n hp)ax HA8(proj1 Fit)(proj2 Fit)Ax);lia. }
pose proof OrderArm as(_&_&_&_&_&BAl2&_).
assert(MemT:forall a,memory t a=memory end_arm a)by(intro a;rewrite Mem,MArm;reflexivity).
intros q[Q| ->]Pb.
-- apply(Ydjm s t hp next live kinds(fun n=>live n \/n=base)(Ygy kinds base leaf_block)Paths Layout HAl ltac:(lia)DomR BeR Keep); [intros r[R| ->];[now left|right;lia]|intros r R;try unfold ks;try unfold more;unfold Ygy;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(YkQ(kinds base));lia|reflexivity]|exact Q|exact Pb].
-- exists path,plen;split;[rewrite MemT;exact K32|split;[rewrite MemT;exact K40|split]].
++right;split;[subst path;lia|].
apply(Ydjk arm t path(w2n plen)base); [rewrite DomR,(proj2 M),(proj2 MappedArm);reflexivity|rewrite BeR,BeArm,BeE;reflexivity|intros a A0;rewrite MemT;exact(LeafOld a A0)|subst path;lia|exact BAl2|pose proof(w2n_lt plen);lia|pose proof(w2n_lt base);subst path;lia|exact PathNib].
++subst path;apply(Ydjn list_end plen base live kinds _ _ hp);[lia|lia|exact Layout|exact HAl|intros r[R| ->];[now left|now right]|].
intros r R;try unfold ks;try unfold more;unfold Ygy;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(YkQ(kinds base));lia|reflexivity]. }
apply(decoded_extras_extend t live kinds base leaf_block OldX).
*intro Lb;pose proof(Below base Lb);pose proof(YkQ(kinds base));lia.
*exact BAl.
*apply fresh_cache_domain;[exact BLo|lia|exact BAl].
*rewrite Mem,MArm,Cache16;cbn[theWord];change heapEnd with 33806089704;change scratchStart with 2952790016 in HCap;lia.
*exact Logic.I.
+destruct(Ycmr arm end_arm base fp sp hp input size path plen(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)as(record&Answer&Record&_).
destruct(YaHM arm end_arm base fp sp(n2w 0)[]hp input size path plen(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm eq_refl Logic.I A Ps Ns Compact Extension)as((fresh&Ret&_&_&_&End&_&Fields&_) &_).
rewrite Answer in Ret;unfold Yus in Ret;injection Ret as Match;subst fresh.
exists base,kinds,live.
split;[unfold Yn;rewrite G,GArm;exact(proj1 End)|split;[lia|]].
split;[exact(conj(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)(conj Structure Payload))|split;[intros q Q;auto|]].
split;[intros q Q;now left|].
split;[|split;[exact OldX|split;[intros q Q Pb;exact(Ydjm s t hp base live kinds live kinds Paths Layout HAl ltac:(lia)DomR BeR Keep(fun n I=>or_introl I)(fun n I=>eq_refl)q Q Pb)|split;[intros Lb _ Ab q Q Pb kx lx Kx Lq ax Ax;exact(Ydjs s t hp Lb live kinds kinds Ab Layout Keep(fun _ _=>eq_refl)q Q Pb kx lx Kx Lq ax Ax)|]]]].
2:{ intros q0 Hq _.
destruct(YdlA arm end_arm base fp sp hp input size path plen(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)as(q1&A1&_&_&_&K64&K72).
rewrite Hq in A1;unfold Yus in A1;injection A1 as E;rewrite<-E in K64,K72.
pose proof(Yb7h arm end_arm base fp sp hp input size path plen(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm A Ps Ns Compact Extension)as ArmOld.
pose proof OrderArm as(_&_&_&_&_&BAl2&_).
exists path,plen;split;[rewrite Mem,MArm;exact K64|split;[rewrite Mem,MArm;exact K72|split]].
- right;split;[subst path;lia|].
apply(Ydjk arm t path(w2n plen)base); [rewrite DomR,(proj2 M),(proj2 MappedArm);reflexivity|rewrite BeR,BeArm,BeE;reflexivity|intros a A0;rewrite Mem,MArm;exact(ArmOld a A0)|subst path;lia|exact BAl2|pose proof(w2n_lt plen);lia|pose proof(w2n_lt base);subst path;lia|exact PathNib].
- split;[subst path;apply(Ydjn list_end plen base live kinds live kinds hp);[lia|lia|exact Layout|exact HAl|intros r R;now left|intros r R;reflexivity]|].
intros a A0;pose proof HAl as HA8;apply aligned_w2n in HA8;change(w2n hp mod 8=0)in HA8.
assert(Fit:w2n hp<=w2n path/\w2n path+w2n plen<dimword 64)by(pose proof(w2n_lt base);subst path;lia).
exact(Ydjr path plen(w2n hp)a HA8(proj1 Fit)(proj2 Fit)A0). }
right;exists ExtensionFrame,record,hp;split;[exact Answer|split;[now left|split;[exact Available|]]].
split.
*unfold Ycmo,Yrp,descriptor in*;rewrite Mem,MArm;exact Record.
*split;[exact Logic.I|split;[rewrite Mem,MArm;exact Fields|]].
intros q Q;left;exact(proj1 Layout q Q).
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=Yac hp(n2w 272))in*.
change(w2n hp+272<=w2n base)in Size.
destruct(Ycmq entry final base fp sp hp input size lo hi out Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record&Answer&Record&Link&Tag&Zeros).
destruct(YaHJ entry final base fp sp(n2w 0)[]hp input size out Map Pointers ArenaOrder eq_refl Logic.I Arr Pe Ne Branch)as((fresh&Ret&_&_&_&End&ONext&Fields&_) &_).
rewrite Answer in Ret;unfold Yus in Ret;injection Ret as Match;subst fresh.
set(next:=Yac base(n2w 176))in*.
assert(Room:w2n base+176<=w2n next).
{ pose proof(proj1(proj2 ArenaOrder))as B;change(w2n base<=2952790016)in B.
exact(proj1(YaHP base 176 ltac:(change(w2n base+176+7<18446744073709551616);lia))). }
assert(NextEdges:YET(fun n=>live n \/n=base)branch_block(memory t)base).
{ intros j J;left;unfold Ylm,slot_address.
rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;reflexivity. }
assert(Zero:memory t(base+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Mem;exact(Zeros 21 ltac:(lia)). }
pose proof(Ycn2(memory t)(memory t)base(w2n next)lo hi kinds live branch_block(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)Room Structure Payload(fun _ _=>eq_refl)ltac:(rewrite Mem;exact Tag)NextEdges(YcmU _ _ _ _ Zero))as(New&NewGraph&NewValue).
exists next,(Ygy kinds base branch_block),(fun n=>live n \/n=base).
split;[unfold Yn;rewrite G;exact(proj1 End)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q[Q| ->];[now left|right;lia]|].
split.
2: { pose proof ONext as(_&NHi&_).
assert(BAl:aligned 3 base)by(unfold base,Yac;apply aligned_align).
assert(Bnz:base<>n2w 0)by(intro Z;rewrite Z in Size;change(w2n(n2w 0:word 64))with 0 in Size;lia).
split.
2:{ split;[|split;[|intros q0 Hq Ff;rewrite Answer in Hq;unfold Yus in Hq;injection Hq as E;subst q0;exact(match YdlB(memory t)record ExtensionFrame(BranchFrame 0)Ff ltac:(rewrite Mem;exact Fields)with eq_refl=>Logic.I end)]].
2:{ intros Lb _ Ab q[Q| ->]Pb kx lx Kx Lq ax Ax.
- refine(Ydjs s t hp Lb live kinds(Ygy kinds base branch_block)Ab Layout Keep _ q Q Pb kx lx Kx Lq ax Ax).
intros r R;unfold Ygy;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(YkQ(kinds base));lia|reflexivity].
- exfalso;unfold Ygy in Pb;destruct(decide(base=base))as[_|Nb];[destruct Pb as[E|E];discriminate E|exact(Nb eq_refl)]. }
intros q[Q| ->]Pb.
- apply(Ydjm s t hp next live kinds(fun n=>live n \/n=base)(Ygy kinds base branch_block)Paths Layout HAl ltac:(lia)DomR BeR Keep); [intros r[R| ->];[now left|right;lia]|intros r R;try unfold ks;try unfold more;unfold Ygy;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(YkQ(kinds base));lia|reflexivity]|exact Q|exact Pb].
- exfalso;unfold Ygy in Pb;destruct(decide(base=base))as[_|Nb];[destruct Pb as[E|E];discriminate E|exact(Nb eq_refl)]. }
apply(decoded_extras_extend t live kinds base branch_block OldX).
*intro Lb;pose proof(Below base Lb);pose proof(YkQ(kinds base));lia.
*exact BAl.
*apply fresh_cache_domain;[lia|lia|exact BAl].
*rewrite Mem;replace 16 with(8*2)by lia;rewrite Zeros by lia;cbn[theWord];change heapEnd with 33806089704;cbn;lia.
*intros j J;unfold Ylm,slot_address;rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;cbn[theWord];intro E;apply Bnz;symmetry;exact E. }
right;exists(BranchFrame 0),record,hp;split;[exact Answer|split;[now right|]].
split;[change(w2n hp+272<=w2n next);lia|].
split.
+unfold Ycmo,Yrp,descriptor in*;rewrite Mem;exact Record.
+split.
*exists base;split;[right;reflexivity|split;[unfold Ygy;destruct(decide _);congruence|rewrite Mem;exact Link]].
*split;[rewrite Mem;exact Fields|].
intros q[Q| ->].
-- left;rewrite(proj2(fresh_kind_extends hp base kinds live branch_block Layout ltac:(lia)q Q)).
exact(proj1 Layout q Q).
-- right;change(w2n hp+272<=w2n base);exact Size.
Qed.
Import asm.
Local Lemma decode_arm_shape:YRu=DecCall(strlit "d") (Comb[One;One]) (strlit "_decode_step") [Var Local(strlit "db");Var Local(strlit "cur_p");Var Local(strlit "cur_n")]decode_tail.
Proof. reflexivity. Qed.
Local Lemma decoder_step_lookup:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)], (Yh guestFn__decode_step,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma step_same_frame(m:YxU)q f g:YKw m q f ->YKw m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn[YKw];try reflexivity.
- intros A(_&B&_);rewrite A in B;discriminate B.
- intros(_&A&_)B;rewrite A in B;discriminate B.
- intros(I&_&A) (J&_&B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.
Local Lemma install_preserves_word {F}(s t:state 64 F)q top frame name w:name<>YbB ->name<>strlit "slot" ->name<>YeL ->FLOOKUP(locals s)(strlit "d")=Some(Yus q) ->YKw(memory s)q frame ->w2n q+88<=dimword 64 ->Ya s YbB top ->Ya s name w ->evaluate(YaAA,s)=(None,t) ->Ya t name w.
Proof.
intros Top Slot Mode D Fields Fit T0 W Run.
destruct(Ya5 _ _ _ _ Run)as(u&Link&More).
destruct(Ya5 _ _ _ _ More)as(v&PutTop&More').
destruct(Ya5 _ _ _ _ More')as(z&Select&PutMode).
destruct(Ybr _ _ _ _ Link)as(L&_).
destruct(Yc5 _ _ _ _ PutTop)as(value&Value& ->).
cbn[eval]in Value;rewrite L,D in Value;injection Value as<-.
set(entry:=set_var YbB(ValWord q)u)in*.
assert(T:Ya entry YbB q)by apply YaS.
assert(M:forall a,a<>q ->memory entry a=memory s a).
{ intros a Other.
unfold entry;cbn[set_var set_locals memory].
assert(Addr:eval s(Op asm.Add[YaA9;panLang.Const(n2w 0)])=Some(ValWord q)).
{ cbn[YaA9 eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(YbT s u _(Var Local YbB)q top Addr T0 Link))a Other). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
assert(Fields':YKw(memory entry)q frame).
{ destruct frame;cbn[YKw]in*;rewrite ?M by(apply Away;lia);exact Fields. }
rewrite(YaAD entry z q frame T Fields' Select)in PutMode.
destruct(Yc5 _ _ _ _ PutMode)as(value&_& ->).
apply(Yat _ YeL value name w ltac:(congruence)).
apply(Yat _(strlit "slot") (ValWord(YaAC frame))name w ltac:(congruence)).
unfold entry;apply(Yat _ YbB(ValWord q)name w ltac:(congruence)).
unfold Ya in*;rewrite L;exact W.
Qed.
Theorem YdlD {F}(s t:state 64 F) (hp fp sp db originals top input size:word 64)n lo hi frames kinds live:Yro s hp fp sp top frames 1 ->YoM s db originals n lo hi ->w2n originals+16*n<=w2n hp ->active_witness_records s hp lo hi kinds live top frames ->separated_record_arrays(memory s)top frames kinds live ->Ykp s hp lo hi kinds live ->decoded_extras s live kinds ->Yxa s(w2n hp)live kinds ->record_paths s top frames(w2n hp)live kinds ->Ya s(strlit "db")db ->Ya s(strlit "cur_p")input ->Ya s(strlit "cur_n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->evaluate(snd YhK,s)=(None,t) ->exists next scratch top' frames' mode ks more,w2n hp<=w2n next/\Yro t next fp scratch top' frames' mode/\ YoM t db originals n lo hi/\ active_witness_records t next lo hi ks more top' frames' /\ separated_record_arrays(memory t)top' frames' ks more/\ Ykp t next lo hi ks more/\ Ycmx(w2n hp)live more/\YO0 s t hp/\ (forall n0,live n0 ->ks n0=kinds n0) /\ (forall k w,k<>YbB ->k<>YeL ->k<>strlit "result" ->k<>strlit "slot" ->Ya s k w ->Ya t k w) /\ ((mode=0/\exists child,Ya t(strlit "result")child/\YfX more child) \/ (mode=2/\exists f,frames'=f::frames/\ (f=ExtensionFrame \/f=BranchFrame 0) /\Ya t(strlit "slot")(YaAC f))) /\decoded_extras t more ks/\Yxa t(w2n next)more ks/\ record_paths t top' frames'(w2n next)more ks/\ (forall L,L<=w2n hp ->Yx5 s L live kinds ->record_above s top frames L ->Yx5 t L more ks/\record_above t top' frames' L).
Proof.
intros(M&Ptrs&Order&Top&Mode&Chain&Owners&_)Owned Size Rows Separated Forest Extras Paths RecP Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(YaHY s Mode),decode_arm_shape in Run.
destruct(Yhn _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&u&Args&L&Call&Tail&Exit).
rewrite(proj1 M)in L.
destruct(YaHX _ _ _ _(dec_clock s)z hp fp sp top frames val L M Ptrs Order Chain Owners Call)as(next&Grow&Post).
cbn[extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as<-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(callee:=set_locals _(dec_clock s))in Call.
assert(P:Ya callee(strlit "p")input).
{ change(FLOOKUP(FEMPTY|+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input) |+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:Ya callee(strlit "n")size).
{ change(FLOOKUP(FEMPTY|+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input) |+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(KeepOld:forall a,w2n a+8<=w2n hp ->memory z a=memory s a)by(exact(Yb7l callee z hp fp sp input size val M Ptrs Order P N Call)).
destruct(YdlC callee z hp fp sp input size lo hi kinds live val M Ptrs Order P N Low High Cap Forest Extras Paths Call)as(forest_heap&ks&more&Heap&_& (Blocks&Graph&Values) &Extends&NewAbove&Fields&ExtZ&PathZ&CellZ&RecZ).
destruct(Yb7S s t hp fp sp top frames M Ptrs Order Top Mode Chain Owners Whole)as(ScratchKeep&_).
assert(KeepRecords:forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a).
{ intros a A;apply ScratchKeep.
pose proof(Ycmv top frames(memory s)(w2n sp)scratchEnd a Chain ltac:(vm_compute;discriminate)A);lia. }
assert(Map:mapped t)by exact(YI _ _ _ _ Whole M).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Endian&_).
pose proof Order as(_&_&_&_&_&HAl&_).
assert(RecOld:(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->record_paths t top frames(w2n next)more ks).
{ intros Old;apply(Ydjw s t hp next(w2n sp)top frames live kinds more ks Chain RecP HAl Grow Dom Endian Old NewAbove(fun n0 H=>proj2(Extends n0 H)));intros a A _ _ _;exact(ScratchKeep a A). }
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(EntryWord:forall k w,k<>strlit "d" ->Ya s k w ->Ya entry k w).
{ intros k w Diff W;unfold entry;apply Yat;[congruence|exact W]. }
assert(T:Ya entry YbB top)by exact(EntryWord YbB top ltac:(discriminate)Top).
assert(Leave:forall k w,k<>strlit "d" ->Ya u k w ->Ya t k w).
{ intros k w Diff W;rewrite Exit;apply YcJ;[congruence|exact W]. }
match goal with|- ?goal=>assert(Finish:forall scratch new_top new_frames mode,YaH t next fp scratch ->YbD next fp scratch ->Yn z next ->witness_chain(memory t)(w2n scratch)scratchEnd new_top new_frames ->branch_owners(memory t)new_top new_frames(w2n next) ->Ya t YbB new_top ->Ya t YeL(n2w mode) ->YaHr t next new_frames mode -> (forall a,w2n a+8<=w2n next ->memory t a=memory z a) ->active_witness_records t next lo hi ks more top frames/\ separated_record_arrays(memory t)top frames ks more/\ (active_witness_records t next lo hi ks more new_top new_frames ->separated_record_arrays(memory t)new_top new_frames ks more -> (forall k w,k<>YbB ->k<>YeL ->k<>strlit "result" ->k<>strlit "slot" ->Ya s k w ->Ya t k w) -> ((mode=0/\exists child,Ya t(strlit "result")child/\YfX more child) \/ (mode=2/\exists f,new_frames=f::frames/\ (f=ExtensionFrame \/f=BranchFrame 0) /\Ya t(strlit "slot")(YaAC f))) ->record_paths t new_top new_frames(w2n next)more ks -> (forall L,L<=w2n hp ->Yx5 s L live kinds ->record_above s top frames L ->record_above t new_top new_frames L) ->goal))end.
{ intros q top' frames' mode Arena Order' Pointer Chain' Owners' Top' Mode' Ready Keep.
pose proof Order' as(_&_&_&_&_&NextAl&_).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dw&_&Bw&_);destruct(evaluate_invariants _ _ _ _ Call)as(Dc&_&Bc&_).
assert(DomZ:memaddrs t=memaddrs z)by(rewrite Dw,Dc;reflexivity).
assert(BeZ:be t=be z)by(rewrite Bw,Bc;reflexivity).
assert(HeapEq:forest_heap=next).
{ unfold Yn in Heap,Pointer;rewrite Pointer in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fits;rewrite Keep by lia;exact(KeepOld a Fits). }
split;[exact(Ycmt s t hp next lo hi kinds live ks more top frames Rows Grow Extends Old KeepRecords)|].
split;[exact(Ycn0 s t hp lo hi kinds live ks more top frames Rows Separated NewAbove(fun n0 H=>proj2(Extends n0 H))KeepRecords)|].
intros Active Sep Locals Choice RecT RAT.
exists next,q,top',frames',mode,ks,more;split;[exact Grow|].
split;[exact(conj Map(conj Arena(conj Order'(conj Top'(conj Mode'(conj Chain'(conj Owners' Ready)))))))|].
split.
- refine(Yckz s t db originals n lo hi hp Owned(proj1 Ptrs)_ Dom Endian _ _).
+exists next;split;[exact(proj1 Arena)|split;[exact Grow|exact(proj1(proj2 Order'))]].
+intros a _ Fits;exact(Old a Fits).
+refine(Ycl0 s t originals hp n lo hi Size(proj2(Yckw s db originals n lo hi Owned))_).
intros a _ Fits;exact(Old a Fits).
- split;[exact Active|split;[exact Sep|]].
split;[|exact(conj NewAbove(conj Old(conj(fun n0 H=>proj2(Extends n0 H))(conj Locals(conj Choice(conj(decoded_extras_old z t next more ks Blocks ExtZ Keep) (conj(fun q Q Pb=>Ydjm z t next next more ks more ks PathZ Blocks NextAl(N.le_refl _)DomZ BeZ Keep(fun n I=>or_introl I)(fun n I=>eq_refl)q Q Pb) (conj RecT(fun L Le Ab RA=>conj(fun q Q Pb kx lx Kx Lx ax Ax=>Ydjs z t next L more ks ks(CellZ L Le Ab)Blocks Keep(fun _ _=>eq_refl)q Q Pb kx lx Kx Lx ax Ax)(RAT L Le Ab RA))))))))))].
exact(conj Blocks(conj(Ycn1 _ _ next _ _ Blocks Graph Keep) (YcmR _ _ next lo hi _ _ Blocks Values Keep))). }
match goal with|- ?goal=>assert(ReturnChild:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbD next fp sp ->witness_chain(memory z)(w2n sp)scratchEnd top frames ->branch_owners(memory z)top frames(w2n next) ->goal)end.
{ intros child Answer Fit Arena Ord Ch Own;rewrite Answer in D.
pose proof(YaHZ entry u child D Tail)as U.
assert(Mem:memory t=memory z)by(rewrite Exit,U;reflexivity).
assert(End:YaH t next fp sp)by(rewrite Exit,U;exact Arena).
assert(Child:Ya t(strlit "result")child).
{ apply Leave;[discriminate|rewrite U].
apply(Yat _ YeL(ValWord(n2w 0)) (strlit "result")child ltac:(discriminate));apply YaS. }
assert(Result:YfX more child).
{ destruct Fields as[(child' &Ans&In)|(f&rec&arr&Ans&_)];rewrite Answer in Ans;[injection Ans as<-;exact In|unfold Yus in Ans;discriminate Ans]. }
assert(Top':Ya t YbB top).
{ apply Leave;[discriminate|rewrite U].
apply(Yat _ YeL(ValWord(n2w 0))YbB top ltac:(discriminate)).
apply(Yat _(strlit "result") (ValWord child)YbB top ltac:(discriminate));exact T. }
assert(Mode':Ya t YeL(n2w 0))by(apply Leave;[discriminate|rewrite U;apply YaS]).
destruct(Finish sp top frames 0 End Ord(proj1 Arena)ltac:(rewrite Mem;exact Ch)ltac:(rewrite Mem;exact Own)Top' Mode' ltac:(right;left;split;[reflexivity|exists child;auto]) (fun a _=>f_equal(fun m=>m a)Mem))as(Active&Sep&Finish').
apply Finish';[exact Active|exact Sep| |left;split;[reflexivity|exists child;auto]|apply RecOld;intros a A;rewrite Mem;exact(KeepOld a A)|intros L _ _ RA;exact(Ydjt s t(w2n sp)top frames L Chain RA(fun a A _ _ _=>ScratchKeep a A))].
intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
- rewrite Exit;unfold Ya,YcX,res_var;cbn[set_locals locals].
unfold Ya in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
- apply Leave;[exact Diff|rewrite U].
apply(Yat _ YeL(ValWord(n2w 0))k w ltac:(congruence)).
apply(Yat _(strlit "result") (ValWord child)k w ltac:(congruence)).
exact(EntryWord k w Diff W). }
destruct Post as[(V&Arena&Ord&Ch&Own)| [(child&V&Fit&Arena&Ord&Ch&Own)|(f& (q&V&NZ&Floor&Room&Arena&Ord&PhysicalFields&Ch) &Owner)]].
- apply(ReturnChild(n2w 0)V);try assumption.
change(32<=w2n next);pose proof(proj1 Ord)as Lower;change(2701131776<=w2n next)in Lower;lia.
- apply(ReturnChild child V);try assumption;lia.
- destruct Fields as[(child&Ans&_)|(frame&record&arr&Ans&Fresh&Extent&Desc&Branch&Frame&SepNew)].
{ rewrite V in Ans;unfold Yus in Ans;discriminate Ans. }
rewrite V in Ans;unfold Yus in Ans;injection Ans as Same;subst record.
pose proof(step_same_frame(memory z)q f frame PhysicalFields Frame)as FrameEq;subst frame.
destruct Owner as(record&Ans&Own&OldOwn).
rewrite V in Ans;unfold Yus in Ans;injection Ans as Same;subst record.
assert(HeapEq:forest_heap=next).
{ unfold Yn in Heap;rewrite(proj1 Arena)in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
rewrite V in D.
pose proof(YaHa entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_&_&_&_&B&_);exact B).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaAE entry u(ValWord(n2w 1))q top(w2n fp)(w2n sp)scratchEnd frames f D T NZ Floor Room Lim Ceiling PhysicalFields Ch Install)as(Ch' &Top' &Mode' &Slot&G&_).
pose proof(YaHF entry u(ValWord(n2w 1))q top(w2n sp)scratchEnd frames f(w2n next)D T NZ Room Lim Ceiling PhysicalFields Own Ch OldOwn Install)as Own'.
destruct(Yb7R entry u(ValWord(n2w 1))q top D T Install)as(Link&Kept).
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory t a=memory z a).
{ intros a Fits;rewrite Exit;apply Kept.
intros ->;destruct Ord as(_&B&A&C&_);lia. }
assert(End:YaH t next fp q).
{ rewrite Exit;change(YaH u next fp q);unfold YaH;rewrite G;exact Arena. }
assert(TopFinal:Ya t YbB q)by exact(Leave YbB q ltac:(discriminate)Top').
assert(MdFinal:Ya t YeL(n2w 2))by exact(Leave YeL(n2w 2)ltac:(discriminate)Mode').
assert(SlotFinal:Ya t(strlit "slot")(YaAC f))by exact(Leave(strlit "slot") (YaAC f)ltac:(discriminate)Slot).
destruct(Finish q q(f::frames)2 End Ord(proj1 Arena)ltac:(rewrite Exit;exact Ch')ltac:(rewrite Exit;exact Own')TopFinal MdFinal ltac:(left;split;[reflexivity|discriminate])KeepNew)as(Old&SepOld&Finish').
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
apply Finish'.
+change(exists a prev,w2n a+16*YWA f<=w2n next/\ Ycmo t q a(YWA f)lo hi/\ Ycms t ks more q f/\memory t q=panSem.Word prev/\ active_witness_records t next lo hi ks more prev frames).
exists arr,top;split;[exact Extent|].
split.
*destruct Desc as(A&B);split.
-- rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact A.
-- exact(Ycmn z t arr(YWA f)next lo hi KeepNew Extent B).
*split.
-- destruct f;[exact Logic.I|].
destruct Branch as(br&In&K&Field);exists br;split;[exact In|split;[exact K|]].
rewrite Exit;change(memory u(q+n2w 16)%w=panSem.Word br).
rewrite Kept by(apply Away;lia);exact Field.
-- split;[rewrite Exit;exact Link|exact Old].
+exists arr,top;split.
*rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact(proj1 Desc).
*split;[rewrite Exit;exact Link|exact(conj SepNew SepOld)].
+intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
*rewrite Exit;unfold Ya,YcX,res_var;cbn[set_locals locals].
unfold Ya in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
*apply Leave;[exact Diff|].
exact(install_preserves_word entry u q top f k w OtherTop OtherSlot OtherMode D PhysicalFields ltac:(pose proof(w2n_lt sp);lia)T(EntryWord k w Diff W)Install).
+right;split;[reflexivity|exists f;exact(conj eq_refl(conj Fresh SlotFinal))].
+assert(LinkT:memory t q=panSem.Word top)by(rewrite Exit;exact Link).
cbn[record_paths];split.
*intros ->.
destruct(RecZ q V PhysicalFields)as(key&len&K64&K72&Sl&Dj&_).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dw&_&Bw&_);destruct(evaluate_invariants _ _ _ _ Call)as(Dc&_&Bc&_).
pose proof Ord as(_&_&_&_&_&NAl&_).
destruct(Ydjv z t next next key len more ks more ks NAl(N.le_refl _)ltac:(rewrite Dw,Dc;reflexivity)ltac:(rewrite Bw,Bc;reflexivity)KeepNew(fun n I=>or_introl I)(fun n I=>eq_refl)Sl Dj)as(Sl' &Dj').
exists key,len;split;[|split;[|exact(conj Sl' Dj')]];rewrite Exit;cbn[YcX set_locals memory];rewrite Kept by(apply Away;lia);[exact K64|exact K72].
*rewrite LinkT;cbn[theWord];apply RecOld;intros a A;rewrite KeepNew by lia;exact(KeepOld a A).
+intros L LeL Ab RA.
assert(LinkT:memory t q=panSem.Word top)by(rewrite Exit;exact Link).
cbn[record_above];split.
*intros ->kx lx Kx Lx ax Ax.
destruct(RecZ q V PhysicalFields)as(key&len&K64&K72&_&_&Up).
rewrite Exit in Kx,Lx;cbn[YcX set_locals memory]in Kx,Lx;rewrite Kept in Kx,Lx by(apply Away;lia).
assert(E1:panSem.Word kx=panSem.Word key)by(rewrite<-Kx,<-K64;reflexivity);injection E1 as ->.
assert(E2:panSem.Word lx=panSem.Word len)by(rewrite<-Lx,<-K72;reflexivity);injection E2 as ->.
pose proof(Up ax Ax);lia.
*rewrite LinkT;cbn[theWord];exact(Ydjt s t(w2n sp)top frames L Chain RA(fun a A _ _ _=>ScratchKeep a A)).
Qed.
End QamU.
Module QamV.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaWd QaWt QaWc QaWu QaVs QaWb Qa1I QcL Qa0X Q53 QgX Q7F Qar Qa0m QAr Qr9 QU Qbg QQ Qa72 QbC QaZ.
Import Qam3 QWU.
Open Scope N_scope.
Import QaX5 Qalt QamL QamO Qalz QamK Qalf QaSw Qa6w QaWd QaWt QaWc QaWu QaVs QaWb Qa1I QcL Qa0X Q53 QgX Q7F Qar Qa0m QAr Qr9 QU Qbg QQ Qa72 QbC QaZ.
Import Ast.
Import Qa0X QcL Q7F QaWd Qar Q53 QgX QaWu QaVs QaWc QaWb QAr Qr9 QT QU QQ QdH QaZ Qg2 Qa1 QaX5 Qa1I Qalt QamP Qalf QamS QamU Qam4 QZs QamO.
Open Scope N_scope.
Local Opaque evaluate.
Definition YdlE {F}(s:state 64 F)db arr end_db n lo hi fp(L:N):Prop:=exists hp sp top frames mode kinds live,witness_assembly s db arr end_db n lo hi fp hp sp top frames mode kinds live/\asm_extras s top frames mode live kinds hi/\ Yxa s(w2n hp)live kinds/\record_paths s top frames(w2n hp)live kinds/\ L<=w2n hp/\Yx5 s L live kinds/\record_above s top frames L.
Definition YdlF {F}(s:state 64 F)(end_db fp:word 64)lo hi(L:N):Prop:=exists hp sp kinds live root,YaH s hp fp sp/\YbD hp fp sp/\ Ykp s hp lo hi kinds live/\ YEj 0(w2n end_db)kinds live/\ Ya s go_key(n2w 0) /\Ya s(strlit "result")root/\YfX live root/\decoded_extras s live kinds/\ Yxa s(w2n hp)live kinds/\Yx5 s L live kinds.
Local Lemma witness_database_rows_fit {F}(s:state 64 F)db arr n lo hi end_db:YCL s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_&_&_&_&_&_&_&Fit&_);exact Fit. Qed.
Lemma YdlG {F}(s t:state 64 F)top frames floor live kinds:floor<dimword 64 ->memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->record_paths s top frames floor live kinds ->record_paths t top frames floor live kinds.
Proof.
intros Cap Mem D Be;revert top;induction frames as[|f rest IH];intros top RP;[exact Logic.I|].
destruct RP as(Head&RR);cbn[record_paths];rewrite Mem;split;[|exact(IH _ RR)].
intros E;destruct(Head E)as(key&len&P&L&Sl&Dj);exists key,len;split;[exact P|split;[exact L|split;[|exact Dj]]].
apply(Ydjz s t key len floor live kinds Cap D Be);[intros a Ch;exfalso;apply Ch;rewrite Mem;reflexivity|exact Sl|exact Dj].
Qed.
Theorem YdlH {F}(s t:state 64 F)db arr end_db n lo hi fp Lf:YdlE s db arr end_db n lo hi fp Lf ->hi<=heapEnd ->sourceBase<=w2n end_db ->evaluate(snd YhK,s)=(None,t) ->YdlE t db arr end_db n lo hi fp Lf \/YdlF t end_db fp lo hi Lf.
Proof.
intros(hp&sp&top&frames&mode&kinds&live& [M Arena Ord Top Mode Go DbWord Chain Forest Records Ranges Db DbRange End Cap Payload] &Asm&Paths&RecP&LeL&CA&RA)HiE Base Run.
pose proof Ord as(_&_&_&_&_&HAl&_).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR&_&BeR&_).
assert(NZ:forall q,live q ->q<>n2w 0).
{ intros q L Z;subst q;destruct(DbRange _ L)as[X|X];[pose proof(YkQ(kinds(n2w 0)));lia|change(w2n(n2w 0:word 64))with 0 in X;change sourceBase with 2701131776 in Base;lia]. }
pose proof(record_brs_live s hp lo hi kinds live top frames Records)as BrsLive.
assert(Fresh:forall c,w2n hp<=w2n c ->~List.In c(record_brs(memory s)top frames)).
{ intros c C I;pose proof(BrsLive c I)as L;pose proof(proj1(proj1 Forest)c L);pose proof(YkQ(kinds c));lia. }
pose proof Asm as(X&RecS&DupS&ResS).
assert(Map:mapped t)by exact(YI _ _ _ _ Run M).
assert(DbFit:w2n arr+16*n<=w2n hp)by(pose proof(witness_database_rows_fit _ _ _ _ _ _ _ Db);lia).
assert(Owned:YoM s db arr n lo hi).
{ apply(Ycnn _ _ _ _ _ _ _ Db).
exists hp;split;[exact(proj1 Arena)|split;[exact End|exact(proj1(proj2 Ord))]]. }
assert(KeepDb:YO0 s t hp ->YCL t db arr n lo hi end_db).
{ intros Kept;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(Ycno s t db arr n lo hi end_db Db Dom Endian).
intros a Below;apply Kept;lia. }
destruct Payload as[(-> &child&Result&Live)|[(-> &p&length&P&N&Lo&Hi)|(-> &frame&rest& -> &Slot)]].
- destruct frames as[|frame rest].
+change(top=n2w 0)in Chain;subst top.
rewrite(YaA7 s Mode Top)in Run.
destruct(Yc5 _ _ _ _ Run)as(value& [= <-] & ->).
right;exists hp,sp,kinds,live,child.
split;[exact Arena|split;[exact Ord|split;[exact Forest|split;[exact DbRange|split;[apply YaS|]]]]].
split;[exact(Yat _ go_key(ValWord(n2w 0))(strlit "result")child ltac:(discriminate)Result)|split;[exact Live|split;[exact X|split;[exact Paths|exact CA]]]].
+destruct(Ydl7 s t hp fp sp top child db arr end_db n lo hi frame rest kinds live M Arena Ord Top Mode Result Live DbWord Go Chain Forest Records Ranges Db DbRange Cap End Asm NZ HiE Paths RecP Run)as(next&parent&frames&mode&ks&more&Rise&P&O&T&Md&D&G&Ch&Trees&Rs&S&Database&Sep&Choice&XT&PT&RT&CT).
left;exists next,sp,parent,frames,mode,ks,more.
split;[|assert(LeN:Lf<=w2n next)by lia;destruct(CT Lf LeL CA RA)as(CA' &RA');exact(conj XT(conj PT(conj RT(conj LeN(conj CA' RA')))))].
constructor;try assumption;try lia.
destruct Choice as[Stop|Next];[now left|right;now right].
- assert(Config:Yro s hp fp sp top frames 1).
{ split;[exact M|split;[exact Arena|split;[exact Ord|split;[exact Top|split;[exact Mode|split;[exact Chain|]]]]]].
split;[exact(Ycnk s hp lo hi kinds live top frames Records(proj1 Forest))|].
right;right;reflexivity. }
destruct(YdlD s t hp fp sp db arr top p length n lo hi frames kinds live Config Owned DbFit Records Ranges Forest X Paths RecP DbWord P N Lo Hi Cap Run)as(next&scratch&parent&frames' &mode&ks&more&Rise& (_&Ptr&Ord' &T&Md&Ch&_&_) &_&Rs&S&Trees&Added&Old&Same&Locals&Choice&XT&PT&RT&CT).
destruct(decode_iteration_new s t hp fp sp db top p length lo hi frames Config DbWord P N Lo Hi Cap Run)as(New0&New2).
destruct(Yb7S s t hp fp sp top frames M Arena Ord Top Mode Chain(Ycnk s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(Above&_).
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top frames Chain(fun a A _ _ _=>Above a A))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT&BrsEq).
left;exists next,scratch,parent,frames',mode,ks,more.
split.
2:{ split;[|assert(LeN:Lf<=w2n next)by lia;destruct(CT Lf LeL CA RA)as(CA' &RA');exact(conj PT(conj RT(conj LeN(conj CA' RA'))))].
split;[exact XT|].
destruct Choice as[(-> &child&Child&_)|(-> &f& -> &Shape&_)].
- assert(parent=top)as ->.
{ destruct(Yb7S s t hp fp sp top frames M Arena Ord Top Mode Chain(Ycnk s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(_& [(_&Tt)|(q&Tq&M2&_)]).
- unfold Ya in T,Tt;rewrite Tt in T;injection T as<-;reflexivity.
- unfold Ya in Md,M2;rewrite Md in M2;injection M2 as M2;discriminate M2. }
assert(frames'=frames)as ->.
{ apply(witness_chain_unique(memory t)(w2n scratch)(w2n sp)scratchEnd top);[exact Ch|].
apply(YGZ frames(memory s)(memory t)(w2n sp)(w2n sp)scratchEnd top(N.le_refl _)ltac:(vm_compute;discriminate));[|exact Chain].
intros a(A&_);exact(Above a A). }
split;[exact RecT|split;[rewrite BrsEq;exact DupS|]].
intros _ r R;destruct(New0 r Md R)as[Z|Hi'];[now left|right;rewrite BrsEq;exact(Fresh r Hi')].
- destruct(New2 parent T Md)as(L56&B16).
destruct(Yb7S s t hp fp sp top frames M Arena Ord Top Mode Chain(Ycnk s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(_& [(M0&_)|(q&Tq&M2&Lq&Room&_)]).
{ unfold Ya in Md,M0;rewrite Md in M0;injection M0 as M0;discriminate M0. }
assert(q=parent)as ->by(unfold Ya in T,Tq;rewrite T in Tq;injection Tq as ->;reflexivity).
split;[split;[exists length;split;[exact L56|lia]|rewrite Lq;exact RecT]|].
split;[|intro E;discriminate E].
cbn[record_brs];rewrite Lq;cbn[theWord];rewrite BrsEq.
destruct Shape as[->| ->];[exact DupS|].
pose proof Ch as(_&_&_& (_&T8&_) &_).
destruct(memory t(parent+n2w 16)%w)as[br]eqn:B;cbn[theWord app].
apply NoDup_cons;[exact(Fresh br(B16 T8 br eq_refl))|exact DupS]. }
constructor;try assumption;try lia.
+exact(Locals go_key(n2w 1)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Go).
+exact(Locals(strlit "db")db ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)DbWord).
+exact(KeepDb Old).
+exact(Ycmy 0(w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+destruct Choice as[Child|(-> &f&Frames&Shape&Slot)];[now left|right;right].
split;[reflexivity|exists f,frames;split;[exact Frames|]].
destruct Shape as[->| ->];exact Slot.
- destruct(Ydl6 s t hp fp sp db arr top n lo hi frame rest kinds live M Arena Ord Owned DbFit Chain Records Ranges Forest X Paths Top Mode DbWord Slot Run)as(next&ks&more&descends&Rise&P&O&T&Md&Ch&Rs&S&_&Trees&NewPayload&Added&Old&Same&DbWord' &Go' &XT&PT&CT).
destruct(resolve_iteration_new s t hp fp sp db arr top n lo hi frame rest kinds live M Arena Ord Owned DbFit Chain Records Ranges Forest Top Mode DbWord Slot Run)as(KeepR&New0).
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top(frame::rest)Chain(fun a A _ _ N80=>KeepR a A N80))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT&BrsEq).
left;exists next,sp,top,(frame::rest),(YaCa descends),ks,more.
split.
2:{ split;[|split;[exact PT|]].
2:{ split;[apply(Ydjw s t hp next(w2n sp)top(frame::rest)live kinds more ks Chain RecP HAl Rise DomR BeR Old Added Same);intros a A _ _ N80;exact(KeepR a A N80)|].
split;[lia|split;[exact(CT Lf CA)|exact(Ydjt s t(w2n sp)top(frame::rest)Lf Chain RA(fun a A _ _ N80=>KeepR a A N80))]]. }
split;[exact XT|split;[exact RecT|split;[rewrite BrsEq;exact DupS|]]].
intros Z r R;destruct(New0 r ltac:(rewrite<-Z;exact Md)R)as[Zr|Hi'];[now left|right;rewrite BrsEq;exact(Fresh r Hi')]. }
constructor;try assumption;try lia.
+exact(Go' _ Go).
+exact(KeepDb Old).
+exact(Ycmy 0(w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+destruct descends.
*right;left;exact(conj eq_refl NewPayload).
*left;exact(conj eq_refl NewPayload).
Qed.
Lemma YdlI {F}(s t:state 64 F)top frames L:memory t=memory s ->record_above s top frames L ->record_above t top frames L.
Proof.
intros Mem;revert top;induction frames as[|f rest IH];intros top RA;[exact Logic.I|].
destruct RA as(H&R);cbn[record_above];rewrite Mem;split;[exact H|exact(IH _ R)].
Qed.
Lemma YdlJ {F}(s:state 64 F)db arr end_db n lo hi fp L:YdlE s db arr end_db n lo hi fp L ->YdlE(dec_clock s)db arr end_db n lo hi fp L.
Proof.
intros(hp&sp&top&frames&mode&kinds&live&Inv&Asm&Paths&RecP&Tail).
exists hp,sp,top,frames,mode,kinds,live.
destruct Tail as(LeL&CA&RA).
split;[|exact(conj Asm(conj Paths(conj(YdlG s(dec_clock s)top frames(w2n hp)live kinds(w2n_lt hp)eq_refl eq_refl eq_refl RecP)(conj LeL(conj CA(YdlI s(dec_clock s)top frames L eq_refl RA))))))].
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(Ycmt s(dec_clock s)hp hp lo hi kinds live kinds live top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.
Theorem YdlK {F}(s t:state 64 F)db arr end_db n lo hi fp L:YdlE s db arr end_db n lo hi fp L ->hi<=heapEnd ->sourceBase<=w2n end_db ->evaluate(witness_scan,s)=(None,t) ->YdlF t end_db fp lo hi L.
Proof.
remember(clock s)as ticks eqn:Tick;revert s t Tick.
induction ticks as[ticks IH]using(well_founded_induction N.lt_wf_0).
intros s t Clock Build HiE Base Run.
pose proof Build as(_&_&_&_&_&_&_& [_ _ _ _ _ Go _ _ _ _ _ _ _ _ _ _] &_).
unfold witness_scan in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Guard:eval s(fst YhK)=Some(ValWord(n2w 1))).
{ change(eval s(Cmp asm.NotEqual(Var Local go_key)(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn[eval];rewrite Go;reflexivity. }
rewrite Guard in Run;cbn[ValWord]in Run.
assert(Yes:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by reflexivity.
rewrite Yes in Run.
destruct(clock s=?0)eqn:ClockZero;[discriminate Run|].
apply N.eqb_neq in ClockZero.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(snd YhK,dec_clock s))as[[exit|]u]eqn:Body.
- pose proof(YaUJ _ _ _ Body)as Ordinary.
destruct exit;try contradiction;discriminate Run.
- destruct(YdlH(dec_clock s)u db arr end_db n lo hi fp L(YdlJ _ _ _ _ _ _ _ _ _ Build)HiE Base Body)as[Next|Finished].
+pose proof(evaluate_clock _ _ _ _ Body)as Used.
cbn[dec_clock set_clock clock]in Used.
exact(IH(clock u)ltac:(lia)u t eq_refl Next HiE Base Run).
+destruct Finished as(hp&sp&ks&more&root&Arena&Ord&Forest&Sep&Stop&R&Live&XT&PT&CA).
change(evaluate(witness_scan,u)=(None,t))in Run.
rewrite(YaA8 u Stop)in Run;injection Run as<-.
exists hp,sp,ks,more,root;exact(conj Arena(conj Ord(conj Forest(conj Sep(conj Stop(conj R(conj Live(conj XT(conj PT CA))))))))).
Qed.
Definition YdlL {F}(s:state 64 F)program(initial fp:word 64)lo hi:Prop:=forall ret t,evaluate(program,s)=(Some(panSem.Return ret),t) ->exists hp sp kinds live root,ret=ValWord root/\YaH t hp fp sp/\YbD hp fp sp/\ Ykp t hp lo hi kinds live/\YEj 0(w2n initial)kinds live/\YfX live root/\ decoded_extras t live kinds/\Yxa t(w2n hp)live kinds/\Yx5 t(w2n initial)live kinds.
Local Lemma YdlM {F} p(s:state 64 F)initial fp lo hi:after_declarations s p(fun u=>YdlL u(drop_declarations p)initial fp lo hi) ->YdlL s p initial fp lo hi.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations].
intros H ret t Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(arg&u&V&Eval& ->).
exact(IH p _(H _ V)ret u Eval).
Qed.
Theorem YdlN {F}(s:state 64 F) (hp fp sp db arr input size:word 64)n lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->YdlL s(Yh guestFn__decode_witness_node_body)hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap.
apply YdlM.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold YdlL.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp PV curn NV mode[= <-]slot[= <-]go[= <-].
cbn[eval set_var set_locals locals]in PV,NV.
rewrite !FLOOKUP_UPDATE,P in PV;injection PV as<-.
rewrite !FLOOKUP_UPDATE,N in NV;injection NV as<-.
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(T:Ya entry YbB(n2w 0)).
{ unfold entry,Ya,YbB;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mode:Ya entry YeL(n2w 1)).
{ unfold entry,Ya,YeL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Build:YdlE entry db arr hp n lo hi fp(w2n hp)).
{ exists hp,sp,(n2w 0),[],1,(fun _=>hashed_block),(fun _=>False).
split.
2:{ split;[split;[split;[intros q[]|intros q[]]|split;[exact Logic.I|split;[constructor|intro E;discriminate E]]]|split;[intros q[]|split;[exact Logic.I|split;[lia|split;[intros q[]|exact Logic.I]]]]]. }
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
- apply(Ycno s entry db arr n lo hi hp(Ycnm s db arr n lo hi hp Db(proj1 Arena)Extent));reflexivity.
- intros node[].
- reflexivity.
- exact Cap.
- right;left;split;[reflexivity|exists input,size].
unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
exact(conj eq_refl(conj eq_refl(conj Low High))). }
intros ret t Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:Loop.
- injection Run as Eq _;subst res.
assert(Rank:Y4O entry(Yph(w2n sp-w2n fp)[]1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yro;split;[exact M|split;[exact Arena|split;[exact Order|]]].
split;[exact T|split;[exact Mode|split;[reflexivity|split;[exact Logic.I|right;right;reflexivity]]]]. }
assert(Frame:YaUH entry fp)by(exists hp,sp;split;assumption).
destruct(witness_scan_frame _ entry fp Rank Frame _ _ Loop Logic.I)as(Bad&_);discriminate Bad.
- destruct(YdlK entry u db arr hp n lo hi fp(w2n hp)Build ltac:(destruct Order as(_&HC&_);change heapEnd with 33806089704;change scratchStart with 2952790016 in HC;lia)(proj1 Order)Loop)as(next&scratch&kinds&live&root&Pointers&ArenaOrder&Forest&Sep&_&Result&Live&XT&PT&CA).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Result in Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run].
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Pointers(conj ArenaOrder(conj Forest(conj Sep(conj Live(conj XT(conj PT CA)))))))).
Qed.
End QamV.
Module QamW.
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
Import QaWi QaWd Qa7N QgX Qar Qad QaO QaK Qae Qax QU QT QN QaZ QaC Qbg QaB Qbj QJ Qab Qr7 Qeu Qbe QAr Qr9 QaQ QaS.
Import panSem.
Import QaWi Qar Qad QaVs QaWm QtU QaWd QAr Qr9 QaQ QaWc QQ QT QU QaS QaNY Qae QaX8 QamR Qalf Qam2 QafN Qsr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition root_hash_copy:prog 64:=Call(Some(None,None))(strlit "memcpy") [Var Local(strlit "h");Var Local(strlit "root_hash");Const(n2w 32)].
Local Definition root_hash_bind:prog 64:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)] (Seq root_hash_copy(Store(increment(strlit "nd")(n2w 24))(Var Local(strlit "h")))).
Local Definition root_hash_guard:exp 64:=Cmp NotEqual(Var Local(strlit "nd"))(Const(n2w 0)).
Local Lemma witness_suffix_shape:YcnD=Seq(If root_hash_guard root_hash_bind Skip) (panLang.Return(Var Local(strlit "nd"))).
Proof. reflexivity. Qed.
Local Lemma witness_hash_copy_frame {F}(s t:state 64 F)dst src:code s=Yi ->Ya s(strlit "h")dst ->Ya s(strlit "root_hash")src ->w2n dst+32<=dimword 64 ->evaluate(root_hash_copy,s)=(None,t) ->locals t=locals s/\globals t=globals s/\Yeh s t(w2n dst)32.
Proof.
intros C D H Space Run.
destruct(Ydh s t None _ _ Run)as(b&ls&rt&rv&z& (args&A&L&_) &Call&Frame&Locals).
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
pose proof(YYC callee z dst 32 rv Destination Count Fits Space Call)as Keep.
split;[exact Locals|split].
- change(globals(Yj t)=globals(Yj callee));rewrite Frame.
exact(YOW callee z _ C Call).
- intros a Away;change(memory(Yj t)a=memory s a);rewrite Frame;exact(Keep a Away).
Qed.
Theorem root_hash_suffix_extras {F}(s t:state 64 F) (hp node hash:word 64)lo hi kinds live ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "nd")node ->Ya s(strlit "root_hash")hash ->YfX live node ->Ykp s hp lo hi kinds live ->decoded_extras s live kinds ->evaluate(YcnD,s)=(Some(panSem.Return ret),t) ->decoded_extras t live kinds.
Proof.
intros C Hp Limit Nd Hash Live Forest XS Run.
rewrite witness_suffix_shape in Run.
destruct(YaG(If root_hash_guard root_hash_bind Skip) (panLang.Return(Var Local(strlit "nd")))s t ret eq_refl Run)as(u&Cache&Return).
assert(G:eval s root_hash_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1))).
{ unfold root_hash_guard;cbn[eval];rewrite Nd;cbn[ValWord word_cmp].
destruct(bool_decide(node=n2w 0));reflexivity. }
destruct(bool_decide(node=n2w 0))eqn:IsZero.
- rewrite Ynk in Cache by exact G.
rewrite(evaluate_eqn Skip)in Cache;injection Cache as<-.
destruct(Yb8m s t(strlit "nd")node ret Nd Return)as(-> & ->).
exact XS.
- rewrite Yrw in Cache by exact G.
assert(In:live node).
{ destruct Live as[Eq|In];[|exact In].
apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(Yhn _ _ _ _ _ _ _ Cache)as(args&b&ls&rt&v&z&finish&A&L&Alloc&Tail& ->).
injection A as<-.
unfold lookup_code in L;rewrite C,Yey in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Bytes:Ya callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Yd8 callee z(n2w 32)v C Bytes Alloc)as(allocated&Old&Room&Top& -> &Mem&Global).
change(Yn s allocated)in Old;unfold Yn in Old,Hp;rewrite Hp in Old;injection Old as Eq;subst allocated.
specialize(Room Limit);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt(Yac hp(n2w 32)))as WordLimit.
set(entry:=set_var(strlit "h")(ValWord hp)(set_locals(locals s)z))in Tail.
assert(H:Ya entry(strlit "h")hp)by apply YaS.
assert(Hs:Ya entry(strlit "root_hash")hash)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hash).
assert(Node:Ya entry(strlit "nd")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Cs:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
destruct(Ya5 _ _ _ _ Tail)as(copied&Copy&Put).
destruct(witness_hash_copy_frame entry copied hp hash Cs H Hs ltac:(lia)Copy)as(Loc&CopyG&Keep).
assert(Nc:Ya copied(strlit "nd")node)by(unfold Ya;rewrite Loc;exact Node).
assert(Who:Ya copied(strlit "h")hp)by(unfold Ya;rewrite Loc;exact H).
destruct(YbT copied finish _(Var Local(strlit "h"))_ hp(Ybj copied _ _(n2w 24)Nc)Who Put)as(_&_&Write).
unfold increment in Write.
destruct(Ybr _ _ _ _ Put)as(Same&StoreG).
assert(Ret:Ya(YcX s finish(strlit "h"))(strlit "nd")node).
{ apply YcJ;[discriminate|unfold Ya;rewrite Same;exact Nc]. }
destruct(Yb8m _ t(strlit "nd")node ret Ret Return)as(-> & ->).
destruct Forest as(Layout&Graph&Values).
assert(OldHeap:forall a,w2n a+8<=w2n hp ->memory copied a=memory s a).
{ intros a Below;rewrite Keep;[change(memory z a=memory s a);rewrite Mem;reflexivity|now left]. }
pose proof(decoded_extras_old s copied hp live kinds Layout XS OldHeap)as Xc.
apply(extras_hash_writes copied finish hp live kinds Layout Xc).
intros a Changed;exists node;split;[exact In|].
destruct(decide(a=(node+n2w 24)%w))as[E|E];[exact E|exfalso;apply Changed;apply Write;exact E].
Qed.
Theorem decoded_witness_root_extras {F}(s t:state 64 F) (hp fp sp db hash arr:word 64)n lo hi ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->hi<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->exists bound kinds live root,ret=ValWord root/\YaJ(w2n bound)(globals t) /\ Ykp t bound lo hi kinds live/\YEj 0(w2n hp)kinds live/\YfX live root/\ decoded_extras t live kinds.
Proof.
intros M Arena Order Db Extent Cap D Hash Run.
destruct(decide(ret=ValWord(n2w 0)))as[->|Nonzero].
- exists hp,(fun _=>hashed_block),(fun _=>False),(n2w 0).
split;[reflexivity|split;[exact(YcRa s t hp fp sp _ M Arena Order Run)|]].
split;[|split;[intros node[]|split;[now left|split;[intros node[]|intros node[]]]]].
split;[split;[intros node[]|intros a b[]]|split;[intros node[]|intros node off[]]].
- destruct(YcnF s t db hash arr n lo hi ret(proj1 M)D Hash(Yckw s db arr n lo hi Db)Run Nonzero)as(en&decoded&p&length&child&post&closed&_&DbWord&P&N&Low&High&Decode&Frame&Nd&H&C&Mem&G&Tail&Memory&GlobalEnd).
pose proof(Frame hp fp sp M Arena Order)as Entry.
assert(Dbc:YoM en db arr n lo hi).
{ exact(YcnL s en hp fp sp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent Db Entry). }
destruct Entry as(Map&Ord&Pointers&_&_).
destruct(witness_node_extras en decoded hp fp sp db arr p length n lo hi child Map Pointers Ord Dbc Extent DbWord P N Low High Cap Decode)as(next&kinds&live&root& -> &Ptrs&O&Forest&Sep&In&XT).
assert(Heap:Yn post next)by(unfold Yn;rewrite G;exact(proj1 Ptrs)).
assert(AtPost:Ykp post next lo hi kinds live)by(unfold Ykp;rewrite Mem;exact Forest).
assert(XP:decoded_extras post live kinds)by(unfold decoded_extras,witness_edges,Ylm in*;rewrite Mem;exact XT).
pose proof(root_hash_suffix_extras post closed next root hash lo hi kinds live ret C Heap(proj1(proj2 O))Nd H In AtPost XP Tail)as XC.
destruct(YcoM post closed next root hash lo hi kinds live ret C Heap(proj1(proj2 O))Nd H In AtPost Tail)as(-> &End&Alloc).
exists next,kinds,live,root;split;[reflexivity|split;[rewrite GlobalEnd;exact Alloc|]].
split;[|split;[exact Sep|split;[exact In|unfold decoded_extras,witness_edges,Ylm in*;rewrite Memory;exact XC]]].
unfold Ykp;rewrite Memory;exact End.
Qed.
End QamW.
Module QamX.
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
Import QN QT Qbe Qaa Qan QaZ Qad QaIw QAr Qae.
Import Parameters.
Import QAr QaM.
Import alignment.
Import Qlc.
Import ProtectedGlobal.
Import QgL QaSw QAT QdH QaM QaQ QAr Qae.
Import finite_map alist.
Import QN QT QJ Qad QaZ QaQ Qaa QoR QgM QaX QAT Qan QbX QaT.
Import SourceSemantics.
Import QaSw QgL QAr QaQ Qae.
Import panSem.
Import asm.
Import Qae QaWd QaWc Qbe Qan QgL QAr QaQ QT QiF Qad QN Qa7 QaM QJ QaZ Qaa.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbY Qbe Qr7 Qg2 QN QT QbX QJ Qad QaZ Qan Qaa QoR QgM QaX QAT QaSw QgL QAr QaQ Qae.
Import Base.
Import QgL QAr QaQ QT QN Qae QaVZ.
Import alignment.
Import Parameters SourceSemantics.
Import QaSw QgL QHE QaVZ.
Open Scope N_scope.
Import QFA Qalf.
Local Opaque evaluate Yi.
Theorem YdlO {F}(s:state 64 F)(ws hp:word64)lo hi kinds live:w2n YG<=lo ->hi<=w2n ws ->aligned 3 ws ->w2n ws<=w2n hp ->w2n hp<=w2n Yy -> (forall n,live n ->w2n ws<=w2n n) ->(forall n,live n ->YU3(kinds n)<>None ->sourceBase<=w2n n/\aligned 3 n/\w2n n+Yc6(kinds n)<=w2n Yy) ->holds(YMN lo hi kinds live)(memory s) ->holds(YdPv hp kinds live)(memory s).
Proof.
intros Low Top Al Room Cap High Nodes Slices n off In Key.
pose proof(Nodes n In ltac:(rewrite Key;discriminate))as(Base&Aln&Fit).
assert(Fields:w2n n+off+16<=w2n Yy/\off mod 8=0).
{ destruct(kinds n);cbn[YU3 Yc6]in Key,Fit;try discriminate;injection Key as<-;split;[lia|reflexivity|lia|reflexivity]. }
assert(Dom:forall o,o mod 8=0 ->w2n n+o+8<=w2n Yy ->ordinaryDomain(n+n2w o)%w).
{ intros o Om Ob;assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply Yq;change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in Ob;lia).
apply Y7L;[rewrite P;lia|rewrite P;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Ob;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Aln;change(w2n n mod 8=0)in Aln.
change((w2n n+o)mod 8=0);rewrite N.add_mod by discriminate;rewrite Aln,Om;reflexivity. }
split;[apply Dom;lia|split;[apply Dom;[rewrite N.add_mod by discriminate;rewrite(proj2 Fields);reflexivity|lia]|]].
pose proof(Slices n off In Key)as Span;cbn[holds YMN]in Span.
set(ptr:=theWord(memory s(n+n2w off)%w))in*;set(len:=theWord(memory s(n+n2w(off+8))%w))in*.
apply aligned_iff in Al;change(w2n ws mod 8=0)in Al.
destruct Span as[(O& ->)|(L&H)].
- split;[change heapEnd with 33806089704;cbn;lia|intro Pos;discriminate Pos].
- split;[change heapEnd with 33806089704;change(w2n Yy)with 2952790016 in Cap;lia|intros Pos].
pose proof(YdPz ptr len(w2n ws)ltac:(lia)Al)as E.
assert(A:w2n(byte_align ptr)<=w2n ptr)by(rewrite YdPw;pose proof(N.mul_div_le(w2n ptr)8 ltac:(discriminate));lia).
assert(Sa:w2n YG<=w2n(byte_align ptr)).
{ rewrite YdPw;change(w2n YG)with 2701132496 in*.
assert(T:2701132496/8*8<=w2n ptr/8*8)by(apply N.mul_le_mono_r,N.div_le_mono;lia);exact T. }
split;[|split;[exact Sa|split;[lia|intros m Im;left;pose proof(High m Im);lia]]].
apply Y7L;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Sa;lia|pose proof(High n In);pose proof(YdPy ptr len Pos);change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Fit;lia|unfold byte_align;apply aligned_align].
Qed.
  Theorem YdlP {F}(t:state 64 F)(floor bound hp:word64)lo hi kinds live:Ykp t bound lo hi kinds live ->YEj 0(w2n floor)kinds live ->decoded_extras t live kinds ->Yn t hp ->w2n bound<=w2n hp ->w2n floor<=w2n hp ->w2n hp<=w2n Yy ->w2n YG<=lo ->hi<=w2n floor ->w2n YG+16<=w2n floor ->aligned 3 floor ->YM2 t hp live kinds.
Proof.
intros(Blocks&Graph&Slices)Sep(Cache&Edges)Hp Grow Room Cap Low Top Floor Al.
assert(High:forall n,live n ->w2n floor<=w2n n).
{ intros n In;destruct(Sep n In)as[Z|Z];[pose proof(YkQ(kinds n));lia|exact Z]. }
split;[exact Hp|split;[split;[intros n In;pose proof(proj1 Blocks n In);lia|exact(proj2 Blocks)]|split;[exact Graph|]]].
split;[intros n In;pose proof(High n In);lia|split;[|split;[exact Cache|exact Edges]]].
apply(YdlO t floor hp lo hi kinds live Low Top Al Room Cap High);[|exact Slices].
intros n In _;pose proof(High n In);pose proof(proj1 Blocks n In);split;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Floor;lia|split;[exact(proj1(Cache n In))|lia]].
Qed.
  End QamX.
Module QamY.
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
Import QaWi QaWd Qa7N QgX Qar Qad Qaa QaO QaK Qae Qa1 Qax QU QT QN QaZ QaC Qbg QaB Qbj QJ Qab Qr7 Qeu Qbe QAr Qr9 QaQ QaS.
Import panSem.
Import QaWi QaWm QtU QAr QaQ QaS QaX8 Qa7N Qar Qad QaVs QaVt QaWc Qae QaWd Qa1 QaZ QU QT QN QQ Qbg Qaa QaC QaA Qr9 Qax.
Import QaX7 Qalf QafN Qsr QamV Qam4 QZs QamW QamR QFA QAT QlV Qalt QaSw QaNY.
Import alignment.
Import QWU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma returning_cleanup_arguments {F} dst f args eid key cleanup cleanup_args tail(s t:state 64 F)out:evaluate(Seq(panLang.Call(Some(Some(Local,dst),Some(eid,(key,YaCn eid key cleanup cleanup_args))))f args)tail,s)=(Some(panSem.Return out),t) ->exists vs pc ls rt v z,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(pc,(ls,rt)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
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
lazymatch type of Run with context[evaluate(YaCn _ _ _ _,?entry)]=>set(handler:=entry)in*end.
destruct(evaluate(YaCn _ _ _ _,handler))as[[r|]u]eqn:H;[injection Run as -> ->|].
all:exfalso;eapply YaCo;[exact H|exact Logic.I].
Qed.
Local Lemma witness_database_same_frame {F}(s t:state 64 F)hp db arr n lo hi:Yn s hp ->w2n hp<=w2n Yy ->w2n arr+16*n<=w2n hp ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YoM s db arr n lo hi ->YoM t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(Yckz s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(Ycl0 s t arr hp n lo hi Fits(proj2(Yckw s db arr n lo hi Db)) (fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
Local Definition root_hash_copy:prog 64:=Call(Some(None,None))(strlit "memcpy") [Var Local(strlit "h");Var Local(strlit "root_hash");Const(n2w 32)].
Local Definition root_hash_bind:prog 64:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)] (Seq root_hash_copy(Store(increment(strlit "nd")(n2w 24))(Var Local(strlit "h")))).
Local Definition root_hash_guard:exp 64:=Cmp NotEqual(Var Local(strlit "nd"))(Const(n2w 0)).
Local Lemma witness_suffix_shape:YcnD=Seq(If root_hash_guard root_hash_bind Skip) (panLang.Return(Var Local(strlit "nd"))).
Proof. reflexivity. Qed.
Local Lemma witness_hash_copy_frame {F}(s t:state 64 F)dst src:code s=Yi ->Ya s(strlit "h")dst ->Ya s(strlit "root_hash")src ->w2n dst+32<=dimword 64 ->evaluate(root_hash_copy,s)=(None,t) ->locals t=locals s/\globals t=globals s/\Yeh s t(w2n dst)32.
Proof.
intros C D H Space Run.
destruct(Ydh s t None _ _ Run)as(b&ls&rt&rv&z& (args&A&L&_) &Call&Frame&Locals).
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
pose proof(YYC callee z dst 32 rv Destination Count Fits Space Call)as Keep.
split;[exact Locals|split].
- change(globals(Yj t)=globals(Yj callee));rewrite Frame.
exact(YOW callee z _ C Call).
- intros a Away;change(memory(Yj t)a=memory s a);rewrite Frame;exact(Keep a Away).
Qed.
Local Lemma YdlQ {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R as[|q u b v Visit IH Edge];[reflexivity|rewrite<-IH].
destruct Edge;try reflexivity;match goal with Run:evaluate(_,_)=_|- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))end.
Qed.
Lemma YdlR {F}(s:state 64 F)f1 f2 live kinds:f1<=f2 ->Yxa s f1 live kinds ->Yxa s f2 live kinds.
Proof.
intros Le Sep n In Pb;destruct(Sep n In Pb)as(key&len&P&L&Sl&Dj);exists key,len.
split;[exact P|split;[exact L|split;[destruct Sl as[Z|(Kf&Pre)];[now left|right;split;[lia|exact Pre]]|exact Dj]]].
Qed.
  Lemma YdlS {F}(s t:state 64 F)(hp:word 64)live kinds:YjO(w2n hp)live kinds ->aligned 3 hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->exists node,live node/\a=(node+n2w 24)%w) ->Yxa s(w2n hp)live kinds ->Yxa t(w2n hp)live kinds.
Proof.
intros Blocks Al D Be W Sep n In Pb;pose proof(w2n_lt hp)as HpL.
assert(Keep:forall m o,live m ->o+8<=Yc6(kinds m) ->o<>24 ->memory t(m+n2w o)%w=memory s(m+n2w o)%w).
{ intros m o Im Fit O;pose proof(proj1 Blocks m Im)as MF.
destruct(decide(memory t(m+n2w o)%w=memory s(m+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
assert(Lo:w2n(m+n2w o)%w+8<=w2n hp)by(rewrite Yq by lia;lia).
destruct(W _ Lo Ch)as(k&Ik&Eq);destruct(decide(m=k))as[->|Ne].
- pose proof(YkQ(kinds k));apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- exact(block_words_differ hp m k live kinds o 24 Blocks Im Ik Ne Fit ltac:(pose proof(YkQ(kinds k));lia)Eq). }
destruct(Sep n In Pb)as(key&len&P&L&Sl&Dj).
assert(R:48<=Yc6(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
exists key,len;rewrite !Keep by first[exact In|lia];split;[exact P|split;[exact L|split;[|exact Dj]]].
destruct Sl as[Z|(Kf&Pre)];[now left|right;split;[exact Kf|]].
intros j J;destruct(Pre j J)as(w&Lb&Sm);exists w;split;[|exact Sm].
unfold Yio,mem_load_byte in*;rewrite D,Be.
assert(A:w2n(byte_align(key+n2w j)%w)+8<=w2n hp).
{ rewrite YdPw.
assert(Pk:w2n(key+n2w j)%w=w2n key+j)by(apply Yq;lia).
rewrite Pk;apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
assert(Bd:w2n hp=w2n hp/8*8)by(pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia).
assert(Q:(w2n key+j)/8<w2n hp/8)by(apply N.div_lt_upper_bound;[discriminate|lia]).
lia. }
destruct(decide(memory t(byte_align(key+n2w j)%w)=memory s(byte_align(key+n2w j)%w)))as[Same|Ch];[rewrite Same;exact Lb|exfalso].
destruct(W _ A Ch)as(m&Im&Eq).
apply(Dj(byte_align(key+n2w j)%w));[exists j;split;[exact J|reflexivity]|exists m;split;[exact Im|]].
rewrite Eq;pose proof(proj1 Blocks m Im);pose proof(YkQ(kinds m));rewrite Yq by lia;lia.
Qed.
Lemma YdlT {F}(s t:state 64 F)(hp:word 64)lo live kinds:YjO(w2n hp)live kinds -> (forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->exists node,live node/\a=(node+n2w 24)%w) ->Yx5 s lo live kinds ->Yx5 t lo live kinds.
Proof.
intros Blocks W Ab n In Pb kx lx Kx Lx;pose proof(w2n_lt hp)as HpL.
assert(Keep:forall m o,live m ->o+8<=Yc6(kinds m) ->o<>24 ->memory t(m+n2w o)%w=memory s(m+n2w o)%w).
{ intros m o Im Fit O;pose proof(proj1 Blocks m Im)as MF.
destruct(decide(memory t(m+n2w o)%w=memory s(m+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
assert(Lo:w2n(m+n2w o)%w+8<=w2n hp)by(rewrite Yq by lia;lia).
destruct(W _ Lo Ch)as(k&Ik&Eq);destruct(decide(m=k))as[->|Ne].
- pose proof(YkQ(kinds k));apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- exact(block_words_differ hp m k live kinds o 24 Blocks Im Ik Ne Fit ltac:(pose proof(YkQ(kinds k));lia)Eq). }
assert(R:48<=Yc6(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
rewrite Keep in Kx,Lx by first[exact In|lia].
exact(Ab n In Pb kx lx Kx Lx).
Qed.
Theorem YdlU {F}(s t:state 64 F) (hp node hash:word 64)live ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "nd")node ->Ya s(strlit "root_hash")hash ->YfX live node ->evaluate(YcnD,s)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->live node/\a=(node+n2w 24)%w.
Proof.
intros C Hp Limit Nd Hash Live Run.
rewrite witness_suffix_shape in Run.
destruct(YaG(If root_hash_guard root_hash_bind Skip) (panLang.Return(Var Local(strlit "nd")))s t ret eq_refl Run)as(u&Cache&Return).
assert(G:eval s root_hash_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1))).
{ unfold root_hash_guard;cbn[eval];rewrite Nd;cbn[ValWord word_cmp].
destruct(bool_decide(node=n2w 0));reflexivity. }
destruct(bool_decide(node=n2w 0))eqn:IsZero.
- rewrite Ynk in Cache by exact G.
rewrite(evaluate_eqn Skip)in Cache;injection Cache as<-.
destruct(Yb8m s t(strlit "nd")node ret Nd Return)as(-> & ->).
intros a _ Ch;exfalso;apply Ch;reflexivity.
- rewrite Yrw in Cache by exact G.
assert(In:live node).
{ destruct Live as[Eq|In];[|exact In].
apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(Yhn _ _ _ _ _ _ _ Cache)as(args&b&ls&rt&v&z&finish&A&L&Alloc&Tail& ->).
injection A as<-.
unfold lookup_code in L;rewrite C,Yey in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Bytes:Ya callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Yd8 callee z(n2w 32)v C Bytes Alloc)as(allocated&Old&Room&Top& -> &Mem&Global).
change(Yn s allocated)in Old;unfold Yn in Old,Hp;rewrite Hp in Old;injection Old as Eq;subst allocated.
specialize(Room Limit);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt(Yac hp(n2w 32)))as WordLimit.
set(entry:=set_var(strlit "h")(ValWord hp)(set_locals(locals s)z))in Tail.
assert(H:Ya entry(strlit "h")hp)by apply YaS.
assert(Hs:Ya entry(strlit "root_hash")hash)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hash).
assert(Node:Ya entry(strlit "nd")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Cs:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
destruct(Ya5 _ _ _ _ Tail)as(copied&Copy&Put).
destruct(witness_hash_copy_frame entry copied hp hash Cs H Hs ltac:(lia)Copy)as(Loc&CopyG&Keep).
assert(Nc:Ya copied(strlit "nd")node)by(unfold Ya;rewrite Loc;exact Node).
assert(Who:Ya copied(strlit "h")hp)by(unfold Ya;rewrite Loc;exact H).
destruct(YbT copied finish _(Var Local(strlit "h"))_ hp(Ybj copied _ _(n2w 24)Nc)Who Put)as(_&_&Write).
unfold increment in Write.
destruct(Ybr _ _ _ _ Put)as(Same&StoreG).
assert(Ret:Ya(YcX s finish(strlit "h"))(strlit "nd")node).
{ apply YcJ;[discriminate|unfold Ya;rewrite Same;exact Nc]. }
destruct(Yb8m _ t(strlit "nd")node ret Ret Return)as(-> & ->).
intros a Below Ch;split;[exact In|].
destruct(decide(a=(node+n2w 24)%w))as[E|E];[exact E|exfalso;apply Ch].
change(memory finish a=memory s a);rewrite Write by exact E.
rewrite Keep;[change(memory z a=memory s a);rewrite Mem;reflexivity|now left].
Qed.
Theorem YdlV {F}(s:state 64 F) (hp fp sp db arr input size:word 64)n lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->YdlL s(Yh guestFn__decode_witness_node_mpt)hp fp lo hi.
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
assert(Dbc:YoM callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent);try reflexivity;exact Db. }
assert(W:Ya callee(strlit "db")db/\Ya callee(strlit "p")input/\Ya callee(strlit "n")size).
{ unfold callee,Ya;cbn[set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(YdlN callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap value mid Call)as(next&scratch&kinds&live&root& -> &Ptrs&Ord&Forest&Sep&In&XT&PT&CA).
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in*end.
assert(Ret:Ya returning(strlit "nd")root)by(unfold returning,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yb8m returning z(strlit "nd")root ret Ret Finish)as(-> & ->).
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Ptrs(conj Ord(conj Forest(conj Sep(conj In(conj XT(conj PT CA)))))))).
Qed.
Theorem YdlW {F}(s t:state 64 F) (hp fp sp db arr input size:word 64)n lo hi ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return ret),t) ->exists next kinds live root,ret=ValWord root/\YaH t next fp sp/\YbD next fp sp/\ Ykp t next lo hi kinds live/\YEj 0(w2n hp)kinds live/\YfX live root/\ decoded_extras t live kinds/\Yxa t(w2n next)live kinds/\Yx5 t(w2n hp)live kinds.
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
assert(Dbc:YoM callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent);try reflexivity;exact Db. }
assert(W:Ya callee(strlit "db")db/\Ya callee(strlit "p")input/\Ya callee(strlit "n")size).
{ unfold callee,Ya;cbn[set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(YdlV callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap item parsed Parse)as(next&scratch&kinds&live&root& -> &Ptrs&Ord&Forest&Sep&In&XT&PT&CA).
assert(NoReturn:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "mark")],a)<> (Some(panSem.Return w),b)).
{ intros a b w H.
destruct(YbP _ _ _ _ _ H Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_).
discriminate Bad. }
destruct(YdO _ _ _ _ _ NoReturn After)as(released&Rel&Finish).
destruct(YbP _ _ _ _ _ Rel Logic.I)as(args' &pc' &ls' &rt' &value&done0&Args' &Look' &Ran&_& ->).
set(before:=set_var(strlit "nd")(ValWord root)(set_locals(locals start)parsed))in*.
assert(Mark:Ya before(strlit "mark")sp).
{ unfold before,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval before)[Var Local(strlit "mark")]=Some args')in Args'.
cbn[extra.OPT_MMAP eval]in Args';rewrite Mark in Args';injection Args' as<-.
unfold before in Look';cbn[set_var set_locals code]in Look'.
rewrite(proj1(YI _ _ _ _ Parse M))in Look'.
destruct(YaCq _ _ _ _ _ _ _ Look' Ran)as[G Mem].
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in*end.
assert(R:Ya returning(strlit "nd")root).
{ unfold returning,before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Yb8m returning exit(strlit "nd")root ret R Finish)as(-> & ->).
exists next,kinds,live,root;split;[reflexivity|split;[|split]].
- change(YaH done0 next fp sp).
destruct Ptrs as(Hp&Fp&_);unfold YaH;rewrite G,!FLOOKUP_UPDATE;exact(conj Hp(conj Fp eq_refl)).
- destruct Ord as(Base&Limit&_&_&_&Al&_).
destruct Order as(_&_&Floor&Between&High' &_&Fp&Sp).
exact(conj Base(conj Limit(conj Floor(conj Between(conj High'(conj Al(conj Fp Sp))))))).
- split;[|split;[exact Sep|split;[exact In|]]].
+change(Ykp done0 next lo hi kinds live);unfold Ykp in*.
rewrite Mem;exact Forest.
+split;[change(decoded_extras done0 live kinds);unfold decoded_extras,witness_edges,Ylm in*;rewrite Mem;exact XT|].
destruct(evaluate_invariants _ _ _ _ Ran)as(Dr&_&Br&_).
split;[apply(Ydk0 parsed done0(w2n next)live kinds(w2n_lt next)); [rewrite Dr;reflexivity|rewrite Br;reflexivity|intros a Ch;exfalso;apply Ch;rewrite Mem;reflexivity|intros;rewrite Mem;split;reflexivity|exact PT]|].
change(Yx5 done0(w2n hp)live kinds);unfold Yx5 in*;rewrite Mem;exact CA.
Qed.
Theorem YdlX {F}(s t:state 64 F) (hp fp sp db hash arr:word 64)n lo hi ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->hi<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->exists bound kinds live root,ret=ValWord root/\YaJ(w2n bound)(globals t) /\ Ykp t bound lo hi kinds live/\YEj 0(w2n hp)kinds live/\YfX live root/\ decoded_extras t live kinds/\Yxa t(w2n bound)live kinds/\Yx5 t(w2n hp)live kinds.
Proof.
intros M Arena Order Db Extent Cap D Hash Run.
destruct(decide(ret=ValWord(n2w 0)))as[->|Nonzero].
- exists hp,(fun _=>hashed_block),(fun _=>False),(n2w 0).
split;[reflexivity|split;[exact(YcRa s t hp fp sp _ M Arena Order Run)|]].
split;[|split;[intros node[]|split;[now left|split;[split;[intros node[]|intros node[]]|split;[intros node[]|intros node[]]]]]].
split;[split;[intros node[]|intros a b[]]|split;[intros node[]|intros node off[]]].
- destruct(YcnF s t db hash arr n lo hi ret(proj1 M)D Hash(Yckw s db arr n lo hi Db)Run Nonzero)as(en&decoded&p&length&child&post&closed&Reach&DbWord&P&N&Low&High&Decode&Frame&Nd&H&C&Mem&G&Tail&Memory&GlobalEnd).
pose proof(Frame hp fp sp M Arena Order)as Entry.
assert(Dbc:YoM en db arr n lo hi).
{ exact(YcnL s en hp fp sp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent Db Entry). }
destruct Entry as(Map&Ord&Pointers&_&_).
destruct(YdlW en decoded hp fp sp db arr p length n lo hi child Map Pointers Ord Dbc Extent DbWord P N Low High Cap Decode)as(next&kinds&live&root& -> &Ptrs&O&Forest&Sep&In&XT&PT&CA).
assert(Heap:Yn post next)by(unfold Yn;rewrite G;exact(proj1 Ptrs)).
assert(AtPost:Ykp post next lo hi kinds live)by(unfold Ykp;rewrite Mem;exact Forest).
assert(XP:decoded_extras post live kinds)by(unfold decoded_extras,witness_edges,Ylm in*;rewrite Mem;exact XT).
pose proof(root_hash_suffix_extras post closed next root hash lo hi kinds live ret C Heap(proj1(proj2 O))Nd H In AtPost XP Tail)as XC.
destruct(YcoM post closed next root hash lo hi kinds live ret C Heap(proj1(proj2 O))Nd H In AtPost Tail)as(-> &End&Alloc).
exists next,kinds,live,root;split;[reflexivity|split;[rewrite GlobalEnd;exact Alloc|]].
split;[|split;[exact Sep|split;[exact In|split;[unfold decoded_extras,witness_edges,Ylm in*;rewrite Memory;exact XC|]]]].
2:{ destruct(evaluate_invariants _ _ _ _ Run)as(DomRun&_&BeRun&_);destruct(evaluate_invariants _ _ _ _ Decode)as(Dd&_&Bd0&_).
pose proof(YdlU post closed next root hash live _ C Heap(proj1(proj2 O))Nd H In Tail)as SF.
pose proof O as(_&_&_&_&_&NAl&_).
split;[|apply(YdlT decoded t next(w2n hp)live kinds(proj1 Forest));[|exact CA];intros a A Ch;rewrite Memory,<-Mem in Ch;destruct(SF a A Ch)as(Il&E);exists root;exact(conj Il E)].
apply(YdlS decoded t next live kinds(proj1 Forest)NAl); [rewrite DomRun,Dd,(proj2 M),(proj2 Map);reflexivity|rewrite BeRun,Bd0,(YdlQ _ _ _ _ Reach);reflexivity|intros a A Ch;rewrite Memory,<-Mem in Ch;destruct(SF a A Ch)as(Il&E);exists root;exact(conj Il E)|exact PT]. }
unfold Ykp;rewrite Memory;exact End.
Qed.
End QamY.
Module QamZ.
Import Base.
Import words.
Import panSem.
Import QamA QWU Qalj QZs Q84 QaQ QamY.
Open Scope N_scope.
Theorem YdlY {F}(s:state 64 F) (hp handle:word 64)lo end_ live kinds:w2n handle<=w2n hp ->Yxa s(w2n handle)live kinds ->Yx5 s lo live kinds ->YhG s(w2n hp)(OutsideInterval lo(w2n handle)end_)live kinds.
Proof.
intros Room Paths Above;split;[exact(YdlR s _ _ live kinds Room Paths)|].
intros n In K key len P L a Cell;split;[exact(Above n In K key len P L a Cell)|left].
destruct(Paths n In K)as(k&l&P' &L' &Sl&_).
rewrite P in P';injection P' as<-;rewrite L in L';injection L' as<-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i&Bound&_);change(i<0)in Bound;lia|].
exact(YcFw key len _ a Fit(w2n_lt handle)Cell).
Qed.
Lemma YdlZ {F}(s:state 64 F)floor lo left_edge right_edge live kinds a:YhG s floor(OutsideInterval lo left_edge right_edge)live kinds ->Ydig s live kinds a ->lo<=w2n a/\(w2n a<left_edge \/right_edge<=w2n a).
Proof. intros(_&Zone)(n&k&l&In&K&P&L&Cell);exact(Zone n In K k l P L a Cell). Qed.
End QamZ.
Module Qama.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qali QamI QamA QamH Qalh Qalj QZs QJ QG QQ QKX QvA QaX QU QT QaLx.
Open Scope N_scope.
Lemma Ydla {F}(s t:state 64 F)floor next(hp:word 64)region live kinds more ks:YhG s floor region live kinds ->YUF region<=w2n hp ->Ydkv s t hp live kinds more ks ->Yxa t next more ks ->YhG t next region more ks.
Proof.
intros(_&Before)Limit Origin Sep;split;[exact Sep|].
intros n In K key len P L a Cell.
assert(End:Ydig t more ks a)by(exists n,key,len;auto).
destruct(Origin a End)as[(old&k&l&Was&Kind&Ptr&Len&At)|Fresh].
- exact(Before old Was Kind k l Ptr Len a At).
- apply YdkW;lia.
Qed.
Theorem Ydlb {F}(start st before:state 64 F)handle hp out root sec live kinds vp vn region:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")handle ->YnN st handle hp out root sec live kinds ->YB1 hp handle kinds live vp vn ->YhG st(w2n hp)region live kinds ->YUF region<=w2n hp ->child_run setter_body st YQ2 before ->Ya before(strlit "m")handle/\exists next len,YnN before handle next out root sec live kinds/\ YB1 next handle kinds live vp vn/\ FLOOKUP(locals before)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len]) /\ YUF region<=w2n hp/\aligned 3 hp/\YcKX before(w2n next)live kinds hp len/\ w2n hp<=w2n next/\YhG before(w2n next)region live kinds.
Proof.
intros M B Visit H G V Paths Room Child.
destruct(Ydkw start st before handle hp out root sec live kinds vp vn M B Visit H G V Child)as(Handle&next&len&End&Value&Key&_&Al&Buf&Grow&Origins).
split;[exact Handle|];exists next,len;split;[exact End|split;[exact Value|split;[exact Key|split;[exact Room|split;[exact Al|split;[exact Buf|]]]]]].
split;[exact Grow|];apply(Ydla st before _ _ hp region live kinds live kinds Paths Room Origins).
destruct End as(_&_&_&_&_&_&_&_&_&_&_&Sep&_);exact Sep.
Qed.
End Qama.
Module Qamb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QVU QlV.
Import alignment.
Import Qam7 QIh QAT QVU QlV Qae Qwu QaL9.
  Lemma Ydlc {F}(s:state 64 F)(key len pl:word 64)floor:floor<dimword 64 ->(len=n2w 0 \/YzV s key len floor) ->w2n pl<=w2n len ->(len-pl)%w<>n2w 0 ->exists i,i<16/\w2n(byte_align(key+pl)%w)<floor/\eval s(LoadByte(panLang.Const(key+pl)%w))=Some(ValWord(n2w i)).
Proof.
intros Cap[Z|(Fit&Bytes)]Le Nz.
- subst len;exfalso;apply Nz;change(w2n(n2w 0:word 64))with 0 in Le;assert(pl=n2w 0)by(rewrite<-(n2w_w2n pl);f_equal;lia);subst pl;word_ring.
- assert(Lt:w2n pl<w2n len).
{ destruct(N.eq_dec(w2n pl)(w2n len))as[E|E];[exfalso;apply Nz;assert(pl=len)by(rewrite<-(n2w_w2n pl),<-(n2w_w2n len),E;reflexivity);subst;word_ring|lia]. }
pose proof(Bytes(w2n pl)Lt)as B;rewrite n2w_w2n in B.
destruct(Ybp6 s _ B)as(i&I&R);exists i;split;[exact I|split;[|exact R]].
unfold byte_align;rewrite w2n_align;change(w2n(key+pl)%w/8*8<floor).
assert(P:w2n(key+pl)%w=w2n key+w2n pl)by(rewrite<-(n2w_w2n pl);rewrite Yq by lia;rewrite n2w_w2n;reflexivity).
rewrite P;pose proof(N.mul_div_le(w2n key+w2n pl)8 ltac:(lia));lia.
Qed.
Lemma Ydld {F}(s t:state 64 F)h hp out sec live kinds:memory t=memory s ->globals t=globals s ->YnO s h hp out sec live kinds ->YnO t h hp out sec live kinds.
Proof. intros Mem G P;unfold YnO,Yn in*;rewrite Mem,G;exact P. Qed.
Lemma Ydle {F}(s t:state 64 F)key len floor:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->(len=n2w 0 \/YzV s key len floor) ->(len=n2w 0 \/YzV t key len floor).
Proof. intros Mem D Be;unfold YzV,YzC,Ybp4,Yio;rewrite Mem,D,Be;auto. Qed.
  Lemma Ydlf:YQI=If(Cmp asm.Equal(Var Local(strlit "el"))(Var Local(strlit "rl"))) (DecCall(strlit "eq")One(strlit "memeq")[Var Local(strlit "ek");Var Local(strlit "rk");Var Local(strlit "el")] (If(Cmp asm.NotEqual(Var Local(strlit "eq"))(panLang.Const(n2w 0)))YcIw panLang.Skip))panLang.Skip.
Proof. vm_compute;reflexivity. Qed.
  End Qamb.
Module Qamc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qbg QaC QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ QyY.
Import Parameters.
Import QoR QgX QaC Qmh QaK QgM.
Import QaX QAT QbX Q0W QAr QaKX QaKY QaKW QaKV QLW QaB QaKa.
Import alignment.
Import Qalh Qam7 QyY Qae QaSw QaZ Qam8 QamA Qam4 Qaf.
  Theorem Ydlg {F}(s t:state 64 F)h hp out sec live kinds node v vl vp vn lo:YnO s h hp out sec live kinds ->live node ->kinds node=branch_block ->Ya s(strlit "br")node ->Ya s v vp ->Ya s vl vn ->YhG s(w2n hp)lo live kinds ->evaluate(YcEM(strlit "br")v vl,s)=(None,t) ->YhG t(w2n hp)lo live kinds.
Proof.
intros Pool In Kn N Vp Vn Paths Run;pose proof Pool as(_&_&_&_&_&_&Blocks&_).
unfold YcEM in Run;destruct(Ya5 _ _ _ _ Run)as(u&W1&W2).
destruct(header_store s u(strlit "br")node 160(Var Local v)vp N Vp W1)as(Lu&Gu&S1).
assert(Nu:Ya u(strlit "br")node)by(unfold Ya;rewrite Lu;exact N).
assert(Vu:Ya u vl vn)by(unfold Ya;rewrite Lu;exact Vn).
destruct(header_store u t(strlit "br")node 168(Var Local vl)vn Nu Vu W2)as(Lt&Gt&S2).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
apply(Ydki s t hp node lo live kinds[160;168]Blocks In);[|exact D|exact Be| |exact Paths].
- intros o[<-|[<-|[]]];rewrite Kn;split;[cbn[Yc6];lia|intros[E|E];discriminate E|cbn[Yc6];lia|intros[E|E];discriminate E].
- intros a Ch;rewrite S2,S1 in Ch;destruct(decide _)as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|].
destruct(decide _)as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction].
Qed.
Theorem Ydlh {F}(start s t:state 64 F)h hp out sec live kinds node lf k l v vl key len vp vn i lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YcEL lf k l v vl)s ->YnO s h hp out sec live kinds ->live node ->kinds node=branch_block ->YB1 hp h kinds live vp vn ->Ya s(strlit "br")node ->Ya s k key ->Ya s l len ->Ya s v vp ->Ya s vl vn ->lf<>strlit "br" ->lf<>k ->w2n(byte_align key)<w2n hp ->i<16 ->eval s(LoadByte(panLang.Const key))=Some(ValWord(n2w i)) ->YhG s(w2n hp)lo live kinds ->YrH s(w2n hp)lo live kinds(key+n2w 1)%w(len-n2w 1)%w ->evaluate(YcEL lf k l v vl,s)=(None,t) ->YhG t(w2n(Yac hp(n2w 64)))lo(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block).
Proof.
intros M B At Pool In Kn V Br K L Vp Vn FB FK KeyLow I Byte Paths Ks Run.
pose proof(YHU _ _ _ _ _ _ _ Run)as Ck.
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&ret&z&u&Args&Look&Alloc&Write& ->).
assert(Enter:QJ.entry_call s(strlit "node_new_leaf")(YcEK k l v vl)b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtLeaf.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn[YcEK extra.OPT_MMAP eval]in Args;rewrite K,L,Vp,Vn in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Pc:YnO callee h hp out sec live kinds)by exact Pool.
assert(Hc:Ya callee(strlit "nib")(key+n2w 1)%w/\Ya callee(strlit "nlen")(len-n2w 1)%w/\ Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vn).
{ unfold callee,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4).
assert(Pac:YhG callee(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:YrH callee(w2n hp)lo live kinds(key+n2w 1)%w(len-n2w 1)%w)by exact Ks.
pose proof(Ydkf start callee z h hp out sec live kinds _ _ vp vn ret lo M B AtLeaf Pc V H1 H2 H3 H4 Pac Ksc Alloc)as Pz.
destruct(YdkL start callee z h hp out sec live kinds _ _ vp vn ret M B AtLeaf Pc V H1 H2 H3 H4 Alloc)as(-> &G&Below&Pool').
set(entry:=set_var lf(ValWord hp)(set_locals(locals s)z))in Write.
assert(Nb:Ya entry(strlit "br")node)by(unfold entry;apply Yat;[congruence|exact Br]).
assert(Kk:Ya entry k key)by(unfold entry;apply Yat;[congruence|exact K]).
assert(Leaf:Ya entry lf hp)by apply YaS.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz&_&Bz&_).
assert(KeyByte:eval entry(LoadByte(panLang.Const key))=Some(ValWord(n2w i))).
{ rewrite(YcEJ s entry key Dz Bz);[exact Byte|change(memory z(byte_align key)=memory s(byte_align key));apply Below;exact KeyLow]. }
pose proof(YcEI entry _ _ node key i Nb Kk KeyByte)as Addr.
destruct(YbT _ _ _(Var Local lf)_ _ Addr Leaf Write)as(_&Cell&Away).
destruct(evaluate_invariants _ _ _ _ Write)as(Dw&_&Bw&_).
pose proof Pool' as(_&_&_&_&_&_&Blocks' &_).
assert(KsN:Ygy kinds hp leaf_block node=branch_block).
{ pose proof Pool as(_&_&_&_&_&_&Blocks&_);pose proof(proj1 Blocks node In)as NF;pose proof(w2n_lt hp).
unfold Ygy;destruct(decide(node=hp))as[->|_];[rewrite Kn in NF;cbn in NF;lia|exact Kn]. }
change(YhG u(w2n(Yac hp(n2w 64)))lo(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block)).
assert(Pe:YhG entry(w2n(Yac hp(n2w 64)))lo(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block))by exact Pz.
apply(Ydki entry u(Yac hp(n2w 64))node lo _ _[32+i*8]Blocks'(or_introl In));[|exact Dw|exact Bw| |exact Pe].
- intros o[<-|[]];rewrite KsN;split;[cbn[Yc6];lia|intros[E|E];discriminate E].
- intros a Ch;destruct(decide(a=slot_address node i))as[->|Ne];[exists(32+i*8);split;[cbn;tauto|reflexivity]|exfalso;exact(Ch(Away a Ne))].
Qed.
Lemma Ydli(len:word 64):len<>n2w 0 ->(len-n2w 1)%w=n2w(w2n len-1).
Proof.
intros Nz;assert(P:1<=w2n len).
{ destruct(N.eq_dec(w2n len)0)as[E|E];[exfalso;apply Nz;rewrite<-(n2w_w2n len),E;reflexivity|lia]. }
assert(E:len=(n2w(w2n len-1)+n2w 1)%w)by(rewrite word_add_n2w;replace(w2n len-1+1)with(w2n len)by lia;rewrite n2w_w2n;reflexivity).
rewrite E at 1;word_ring.
Qed.
Definition Ydlj {F}(s:state 64 F)floor lo live kinds k l:=exists key len,Ya s k key/\Ya s l len/\YrH s floor lo live kinds key len.
  Theorem Ydlk {F}(start s t:state 64 F)(h kb hp out sec:word 64)live kinds node lf k l v vl lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YZx lf k l v vl)s ->YnO s h hp out sec live kinds ->live node ->kinds node=branch_block ->Ya s(strlit "br")node ->lf<>strlit "br" ->lf<>k ->YdkO s h kb hp live kinds k l v vl ->w2n kb<=w2n hp ->YhG s(w2n hp)lo live kinds ->Ydlj s(w2n hp)lo live kinds k l ->evaluate(YZx lf k l v vl,s)=(None,t) ->exists next more ks,YnO t h next out sec more ks/\w2n hp<=w2n next/\ (forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\ locals t=locals s/\memaddrs t=memaddrs s/\be t=be s/\(forall a,w2n a<w2n node ->memory t a=memory s a) /\ YhG t(w2n next)lo more ks.
Proof.
intros M B At Pool In Kn Br FB FK(key&len&vp&vn&K&L&Vp&Vn&V&Key)KbHp Paths(key' &len' &K' &L' &Ks)Run.
assert(key'=key)as ->by(unfold Ya in K,K';rewrite K in K';injection K' as E;exact(eq_sym E)).
assert(len'=len)as ->by(unfold Ya in L,L';rewrite L in L';injection L' as E;exact(eq_sym E)).
pose proof(QgX.branch_guard s l len(n2w 0)L)as G.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as AtB.
unfold YZx in Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite Yrw in Run by exact G.
destruct(YdkQ s t h hp out sec live kinds node v vl vp vn Pool In Kn V Br Vp Vn Run)as(P&Lt&D&Be&Fr).
pose proof(Ydlg s t h hp out sec live kinds node v vl vp vn lo Pool In Kn Br Vp Vn Paths Run)as PT.
exists hp,live,kinds;split;[exact P|split;[lia|split;[intros n I;now left|split;[intros n I;auto|]]]].
exact(conj Lt(conj D(conj Be(conj Fr PT)))).
- rewrite Ynk in Run by exact G.
assert(Z1:len<>n2w 0)by(intro E1;apply(proj2(bool_decide_spec _))in E1;congruence).
destruct(Key Z1)as(i&I&Low&Byte).
cbn in AtB.
pose proof(w2n_lt hp)as HpL.
assert(Ks1:YrH s(w2n hp)lo live kinds(key+n2w 1)%w(len-n2w 1)%w).
{ rewrite(Ydli len Z1).
apply Ydkc;[exact HpL|exact Ks|].
destruct(N.eq_dec(w2n len)0)as[E|E];[exfalso;apply Z1;rewrite<-(n2w_w2n len),E;reflexivity|lia]. }
destruct(YdkR start s t h hp out sec live kinds node lf k l v vl key len vp vn i M B AtB Pool In Kn V Br K L Vp Vn FB FK(N.lt_le_trans _ _ _ Low KbHp)I Byte Run)as(P&Lt&D&Be&Fr).
pose proof(Ydlh start s t h hp out sec live kinds node lf k l v vl key len vp vn i lo M B AtB Pool In Kn V Br K L Vp Vn FB FK(N.lt_le_trans _ _ _ Low KbHp)I Byte Paths Ks1 Run)as PT.
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Ygy kinds hp leaf_block).
split;[exact P|split;[pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P)))))))hp(or_intror eq_refl));lia|]].
split;[intros n[I'| ->];[now left|right;lia]|].
split;[intros n I';split;[now left|unfold Ygy;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I');pose proof(YkQ(kinds hp));lia|reflexivity]]|].
exact(conj Lt(conj D(conj Be(conj Fr PT)))).
Qed.
Theorem Ydll {F}(start s t:state 64 F)h hp out sec live kinds ret lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->YnO s h hp out sec live kinds ->YdkO s h hp hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->YdkO s h hp hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->YhG s(w2n hp)lo live kinds ->Ydlj s(w2n hp)lo live kinds(strlit "k1")(strlit "l1") ->Ydlj s(w2n hp)lo live kinds(strlit "k2")(strlit "l2") ->evaluate(split_body,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\exists next more ks,YnO t h next out sec more ks/\more hp/\ks hp=branch_block/\ w2n hp<=w2n next/\(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\ (forall a,w2n a<w2n hp ->memory t a=memory s a) /\YhG t(w2n next)lo more ks.
Proof.
intros M B At Pool First Second Paths(key1&len1&Kk1&Ll1&Sk1)(key2&len2&Kk2&Ll2&Sk2)Run.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Alloc&_&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Pe:YnO en h hp out sec live kinds)by exact Pool.
assert(Pa:YhG en(w2n hp)lo live kinds)by exact Paths.
destruct(YN3 start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(hq&Ptr&_&_&HAl0).
pose proof Pool as(Hp0&_);unfold Yn in Hp0;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp))in Hp0;rewrite Ptr in Hp0;injection Hp0 as Eq;subst hq.
pose proof(Ydkg start en z h hp out sec live kinds val lo M B Enter Pe Pa Alloc)as PathsZ.
destruct(YdkM start en z h hp out sec live kinds val M B Enter Pe Alloc)as(-> &G0&Below0&Slots&Pool0).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz&_&Bz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Loc:forall name w,name<>strlit "br" ->Ya s name w ->Ya entry name w).
{ intros name w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:Ya entry(strlit "br")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=YZx(strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=YZx(strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u))in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))))entry)in Site.
destruct(YaG one _ entry u ret eq_refl Tail)as(x&A&T1).
destruct(YaG two _ x u ret eq_refl T1)as(y&B2&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _))as At2.
set(h0:=Yac hp(n2w 176))in*;set(live0:=fun n=>live n \/n=hp);set(ks0:=Ygy kinds hp branch_block).
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof Pool0 as(_&_&_&_&_&_&Blocks0&_).
assert(Room0:w2n hp+176<=w2n h0)by(pose proof(proj1 Blocks0 hp(or_intror eq_refl))as X;unfold ks0,Ygy in X;destruct(decide _)as[_|No];[exact X|contradiction]).
assert(R0:live0 hp)by(right;reflexivity).
assert(T0:ks0 hp=branch_block)by(unfold ks0,Ygy;destruct(decide _);congruence).
assert(Grow0:forall n,live0 n ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
assert(Same0:forall n,live n ->ks0 n=kinds n).
{ intros n I;unfold ks0,Ygy;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YkQ(kinds hp));lia|reflexivity]. }
assert(MemE:forall a,w2n a<w2n hp ->memory entry a=memory s a)by(intros a Lo;exact(Below0 a Lo)).
assert(F1:YdkO entry h hp h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ apply(YdkP s entry h hp hp h0 live kinds live0 ks0 _ _ _ _ First); [intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate|exact Dz|exact Bz|exact MemE|lia|exact Grow0|exact Same0]. }
assert(F2:YdkO entry h hp h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ apply(YdkP s entry h hp hp h0 live kinds live0 ks0 _ _ _ _ Second); [intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate|exact Dz|exact Bz|exact MemE|lia|exact Grow0|exact Same0]. }
assert(KS1:Ydlj entry(w2n h0)lo live0 ks0(strlit "k1")(strlit "l1")).
{ exists key1,len1;split;[apply Loc;[discriminate|exact Kk1]|split;[apply Loc;[discriminate|exact Ll1]|]].
apply(Ydka s entry hp h0 lo live kinds live0 ks0 key1 len1 HAl0 ltac:(lia)Dz Bz);[intros a A0;apply MemE;lia|exact Grow0|exact Same0|exact Sk1]. }
assert(PE:YhG entry(w2n h0)lo live0 ks0)by exact PathsZ.
destruct(Ydlk start entry x h hp h0 out sec live0 ks0 hp _ _ _ _ _ lo M B At1 Pool0 R0 T0 Br ltac:(discriminate)ltac:(discriminate)F1 ltac:(lia)PE KS1 A)as(h1&live1&ks1&P1&G1&Grow1&Old1&L1&D1&Be1&Fr1&PX).
assert(Bx:Ya x(strlit "br")hp)by(unfold Ya;rewrite L1;exact Br).
assert(X2:YdkO x h hp h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ apply(YdkP entry x h hp h0 h1 live0 ks0 live1 ks1 _ _ _ _ F2); [intros name w _ W;unfold Ya;rewrite L1;exact W|exact D1|exact Be1|exact Fr1|exact G1|exact Grow1|intros n I;exact(proj2(Old1 n I))]. }
destruct(Old1 hp R0)as(R1&T1').
assert(Grow01:forall n,live1 n ->live n \/w2n hp<=w2n n).
{ intros n I;destruct(Grow1 n I)as[I0|U];[destruct(Grow0 n I0)as[I1|U'];[now left|right;lia]|right;lia]. }
assert(Same01:forall n,live n ->ks1 n=kinds n)by(intros n I;rewrite(proj2(Old1 n(or_introl I)));exact(Same0 n I)).
assert(KS2:Ydlj x(w2n h1)lo live1 ks1(strlit "k2")(strlit "l2")).
{ exists key2,len2;split;[unfold Ya;rewrite L1;apply Loc;[discriminate|exact Kk2]|split;[unfold Ya;rewrite L1;apply Loc;[discriminate|exact Ll2]|]].
apply(Ydka s x hp h1 lo live kinds live1 ks1 key2 len2 HAl0 ltac:(lia)); [rewrite D1;exact Dz|rewrite Be1;exact Bz|intros a A0;rewrite Fr1 by lia;apply MemE;lia|exact Grow01|exact Same01|exact Sk2]. }
destruct(Ydlk start x y h hp h1 out sec live1 ks1 hp _ _ _ _ _ lo M B At2 P1 R1 ltac:(rewrite T1';exact T0)Bx ltac:(discriminate)ltac:(discriminate)X2 ltac:(lia)PX KS2 B2)as(h2&live2&ks2&P2&G2&Grow2&Old2&L2&D2&Be2&Fr2&PY).
assert(By:Ya y(strlit "br")hp)by(unfold Ya;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite By in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[reflexivity|exists h2,live2,ks2].
destruct(Old2 hp R1)as(R2&T2).
split;[exact P2|split;[exact R2|split;[rewrite T2,T1';exact T0|split;[lia|split]]]].
- intros n I;destruct(Grow2 n I)as[I1|U];[destruct(Grow1 n I1)as[I0|U];[destruct I0 as[I0| ->];[now left|right;lia]|right;lia]|right;lia].
- split.
+intros n I;destruct(Old2 n(proj1(Old1 n(or_introl I))))as(J&K2);split;[exact J|rewrite K2,(proj2(Old1 n(or_introl I)));exact(Same0 n I)].
+split;[intros a Lo;change(memory y a=memory s a);rewrite Fr2 by exact Lo;rewrite Fr1 by exact Lo;exact(MemE a Lo)|exact PY].
Qed.
End Qamc.
Module Qamd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QIh Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Quu Qs0 QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR Qmh QgM.
Import QaX QAT QbX Qax QAr QWU QZs QVU QLW QaB QaKa QaLc QaLb QaMQ Qa6H Qa6G QlV.
Import alignment.
Import QIh QAT QVU QlV QaMQ Qa6G Qa6H Qs0 QLW Qwu QaMX QB3 Quu QZs QaL9 Qamb Qamc QamA Qam4 QWU Qaf QaLa Qa7R QaLb Qax Qgh QaLc QaKa QdR Qac Qa7 Qam9 Qam8 Qam7 QaSw Qalh Qam5 Qam6 Qae.
Definition Ydlm {F}(t:state 64 F)(h hp out sec:word 64)live kinds r lo:=exists hp' more ks,YnO t h hp' out sec more ks/\YfX more r/\w2n hp<=w2n hp' /\ (forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\YhG t(w2n hp')lo more ks.
Lemma Ydln {F}(t:state 64 F)h hp out sec live kinds r lo:YnO t h hp out sec live kinds ->YfX live r ->YhG t(w2n hp)lo live kinds ->Ydlm t h hp out sec live kinds r lo.
Proof. intros P R W;exists hp,live,kinds;split;[exact P|split;[exact R|split;[lia|split;[intros;now left|split;[intros;auto|exact W]]]]]. Qed.
Lemma Ydlo {F}(t:state 64 F)h hp hp1 out sec live kinds live1 kinds1 r lo:w2n hp<=w2n hp1 ->(forall n,live1 n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->live1 n/\kinds1 n=kinds n) ->Ydlm t h hp1 out sec live1 kinds1 r lo ->Ydlm t h hp out sec live kinds r lo.
Proof.
intros G1 Up1 Old1(hp' &more&ks&P&R&G&Up&Old&W);exists hp',more,ks;split;[exact P|split;[exact R|split;[lia|split]]].
- intros n Mn;destruct(Up n Mn)as[I|U];[destruct(Up1 n I)as[J|U'];[now left|right;lia]|right;lia].
- split;[|exact W].
intros n I;destruct(Old1 n I)as(I1&K1);destruct(Old n I1)as(I2&K2);split;[exact I2|rewrite K2,K1;reflexivity].
Qed.
Lemma Ydlp {F}(s t:state 64 F)floor lo live kinds:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YhG s floor lo live kinds ->YhG t floor lo live kinds.
Proof. intros Mem D Be;unfold YhG,Yxa,Yx5,YzV,YzC,Ybp4,Yio;rewrite Mem,D,Be;auto. Qed.
Lemma Ydlq {F}(s t:state 64 F)floor lo live kinds key len:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YrH s floor lo live kinds key len ->YrH t floor lo live kinds key len.
Proof. intros Mem D Be;unfold YrH,YzV,YzC,Ybp4,Yio;rewrite Mem,D,Be;auto. Qed.
Lemma Ydlr(a b:word 64):w2n b<=w2n a ->(a-b)%w=n2w(w2n a-w2n b).
Proof.
intros Le;assert(E:a=(n2w(w2n a-w2n b)+b)%w)by(rewrite<-(n2w_w2n b)at 2;rewrite word_add_n2w;replace(w2n a-w2n b+w2n b)with(w2n a)by lia;rewrite n2w_w2n;reflexivity).
rewrite E at 1;word_ring.
Qed.
Theorem Ydls {F}(start s t:state 64 F)h hp out sec live kinds x y z nib len child ret lo:let call:=panLang.Call None(strlit "node_new_ext")[x;y;z]in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->YnO s h hp out sec live kinds ->YfX live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->YhG s(w2n hp)lo live kinds ->YrH s(w2n hp)lo live kinds nib len ->evaluate(call,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\w2n hp<=w2n r/\Ydlm t h hp out sec live kinds r lo.
Proof.
intros call M B At Pool Ch X Y Z Paths Ks E.
destruct(evaluate_invariants _ _ _ _ E)as(DE&_&BeE&_).
destruct(YcJx s t _ _ ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Cn).
assert(Pe:YnO entry h hp out sec live kinds)by exact Pool.
assert(Pa:YhG entry(w2n hp)lo live kinds)by exact Paths.
assert(Ka:YrH entry(w2n hp)lo live kinds nib len)by exact Ks.
pose proof(Ydkh start entry u h hp out sec live kinds nib len child ret lo M B Site Pe Ch N Len Cn Pa Ka Run)as PU.
destruct(evaluate_invariants _ _ _ _ Run)as(DR&_&BeR&_).
destruct(YdkT start entry u h hp out sec live kinds nib len child ret M B Site Pe Ch N Len Cn Run)as(-> &_&_&Pu).
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
exists hp;split;[reflexivity|split;[lia|]].
exists(Yac hp(n2w 56)),(fun x=>live x \/x=hp),(Ygy kinds hp extension_block).
split;[unfold YnO,Yn in*;rewrite(f_equal fst MG:memory t=memory u),(f_equal snd MG:globals t=globals u);exact Pu|].
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pu)))))))hp(or_intror eq_refl))as Fit.
split;[right;right;reflexivity|split;[lia|split;[intros n[I| ->];[now left|right;lia]|]]].
split;[intros n I;split;[now left|unfold Ygy;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YkQ(kinds hp));lia|reflexivity]]|].
apply(Ydlp u t _ _ _ _(f_equal fst MG:memory t=memory u));[rewrite DE,DR;reflexivity|rewrite BeE,BeR;reflexivity|exact PU].
Qed.
Theorem Ydlt {F}(start s t:state 64 F)h hp out sec live kinds nib pl br ret lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y0h s ->YnO s h hp out sec live kinds ->live br ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->YhG s(w2n hp)lo live kinds ->YrH s(w2n hp)lo live kinds nib pl ->evaluate(Y0h,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\(r=br \/w2n hp<=w2n r) /\Ydlm t h hp out sec live kinds r lo.
Proof.
intros M B At Pool In X Y Z Paths Ks E.
let p:=eval hnf in Y0h in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\(r=br \/w2n hp<=w2n r) /\Ydlm t h hp out sec live kinds r lo).
{ intro R;destruct(YmR s t(Var Local(strlit "br"))br ret Z R)as(-> & ->);exists br;split;[reflexivity|split;[now left|]].
apply Ydln;[exact Pool|now right|exact Paths]. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb9O s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
destruct(Ydls start s t h hp out sec live kinds _ _ _ nib pl br ret lo M B Side Pool(or_intror In)X Y Z Paths Ks Tail)as(r&Rr&Hr&Gr);exists r;exact(conj Rr(conj(or_intror Hr)Gr)).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
Theorem Ydlu {F}(start s t:state 64 F)h hp out sec live kinds node ek el rk rl pl vp vn ret lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJz s ->YnO s h hp out sec live kinds ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->YB1 hp h kinds live vp vn -> ((el-pl)%w<>n2w 0 ->exists i,i<16/\w2n(byte_align(ek+pl)%w)<w2n hp/\eval s(LoadByte(panLang.Const(ek+pl)%w))=Some(ValWord(n2w i))) -> ((rl-pl)%w<>n2w 0 ->exists i,i<16/\w2n(byte_align(rk+pl)%w)<w2n hp/\eval s(LoadByte(panLang.Const(rk+pl)%w))=Some(ValWord(n2w i))) ->aligned 3 hp ->YhG s(w2n hp)lo live kinds ->YrH s(w2n hp)lo live kinds ek el ->YrH s(w2n hp)lo live kinds rk rl ->w2n pl<=w2n el ->w2n pl<=w2n rl ->evaluate(YcJz,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\w2n hp<=w2n r/\Ydlm t h hp out sec live kinds r lo.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Pl Vp Vn V Key1 Key2 HAl Paths KsE KsR Le1 Le2 E.
pose proof(w2n_lt hp)as HpL.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
pose proof Mem as((_&Values&_) &_).
destruct(Values node 48 In ltac:(rewrite Kn;reflexivity))as(D48&D56&_).
pose proof(YdkF h hp kinds live(memory s)node 48 Mem In ltac:(rewrite Kn;reflexivity))as V1.
let p:=eval hnf in YcJz in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y0h,s)=(Some(panSem.Return ret),t))in E.
pose proof(Y2h _ _ _ _ _ _ _ _ E)as Tick.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&Args&L&Run&End& ->).
assert(Enter:QJ.entry_call s(strlit "_create_branch_from_two_leaves")es pc ls rt)by(exists vs;split;[exact Args|split;[exact L|lia]]).
assert(AtB:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Enter]).
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
assert(L48:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]))=Some(ValWord(theWord(memory s(node+n2w 48)%w))))by(apply YdkU;[exact N|rewrite(proj2 Ms);exact D48]).
assert(L56:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 56)]))=Some(ValWord(theWord(memory s(node+n2w 56)%w))))by(apply YdkU;[exact N|rewrite(proj2 Ms);exact D56]).
unfold es in Args;cbn[extra.OPT_MMAP]in Args;rewrite L48,L56 in Args;cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Pc:YnO callee h hp out sec live kinds)by exact Pool.
assert(I1:YdkO callee h hp hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,(theWord(memory s(node+n2w 48)%w)),(theWord(memory s(node+n2w 56)%w)).
unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[change(56)with(48+8);exact V1|exact Key1]. }
assert(I2:YdkO callee h hp hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,vp,vn.
unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[exact V|exact Key2]. }
assert(SK1:Ydlj callee(w2n hp)lo live kinds(strlit "k1")(strlit "l1")).
{ exists(ek+pl)%w,(el-pl)%w;split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(Ydlr el pl Le1);rewrite<-(n2w_w2n pl)at 1;exact(Ydkc s _ lo live kinds ek el(w2n pl)HpL KsE Le1). }
assert(SK2:Ydlj callee(w2n hp)lo live kinds(strlit "k2")(strlit "l2")).
{ exists(rk+pl)%w,(rl-pl)%w;split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,Ya;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(Ydlr rl pl Le2);rewrite<-(n2w_w2n pl)at 1;exact(Ydkc s _ lo live kinds rk rl(w2n pl)HpL KsR Le2). }
assert(Pac:YhG callee(w2n hp)lo live kinds)by exact Paths.
destruct(Ydll start callee z h hp out sec live kinds v lo M B AtB Pc I1 I2 Pac SK1 SK2 Run)as(-> &next&more&ks&P&R&T&G&Up&Old&Frz&PZ).
destruct(evaluate_invariants _ _ _ _ Run)as(DZ&_&BZ&_).
lazymatch type of End with evaluate(_,?state)=_=>set(en:=state)in*end.
assert(Site:reached QG.entry_call start Y0h en).
{ eapply reached_child;[exact At|eapply continuation_run;[exact Enter|exact Run|reflexivity|reflexivity]]. }
assert(Ls:Ya en(strlit "ek")ek/\Ya en(strlit "pl")pl/\Ya en(strlit "br")hp).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Ls as(A&Pq&C).
assert(Pen:YnO en h next out sec more ks)by exact P.
assert(PE:YhG en(w2n next)lo more ks)by exact PZ.
assert(KE:YrH en(w2n next)lo more ks ek pl).
{ change(YrH z(w2n next)lo more ks ek pl).
apply(Ydka callee z hp next lo live kinds more ks ek pl HAl G DZ BZ); [intros a A0;apply Frz;lia|exact Up|intros n I;exact(proj2(Old n I))|exact(Ydkd s _ lo live kinds ek el pl KsE Le1)]. }
destruct(Ydlt start en u h next out sec more ks ek pl hp ret lo M B Site Pen R A Pq C PE KE End)as(r& -> &Fr&Gr).
exists r;split;[reflexivity|split;[destruct Fr as[->|Fr];lia|]].
exact(Ydlo u h hp next out sec live kinds more ks r lo G Up Old Gr).
Qed.
Theorem Ydlv {F}(start s t:state 64 F)h hp out sec live kinds node ek el rk rl vp vn ret lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y3A s ->YnO s h hp out sec live kinds ->live node ->kinds node=leaf_block ->Ya s(strlit "node")node ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->YB1 hp h kinds live vp vn ->aligned 3 hp ->YhG s(w2n hp)lo live kinds ->YrH s(w2n hp)lo live kinds ek el ->YrH s(w2n hp)lo live kinds rk rl ->evaluate(Y3A,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\w2n hp<=w2n r/\Ydlm t h hp out sec live kinds r lo.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Vp Vn V HAl Paths KsE KsR E.
pose proof KsE as(Old&_);pose proof KsR as(Incoming&_).
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YPG(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Qa6H.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")el/\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb1O en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl& -> &B1&B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
assert(Mem:memory after=memory s)by exact(f_equal fst Obs).
assert(G:globals after=globals s)by exact(f_equal snd Obs).
assert(Pa:YnO after h hp out sec live kinds)by exact(Ydld s after h hp out sec live kinds Mem G Pool).
pose proof(Ydle s after ek el(w2n hp)Mem D BE Old)as OldA.
pose proof(Ydle s after rk rl(w2n hp)Mem D BE Incoming)as IncA.
pose proof(w2n_lt hp)as HpL.
assert(Lw:forall k w,k<>strlit "pl" ->Ya s k w ->Ya after k w).
{ intros k w Ne W;unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W. }
pose proof(Ydlp s after _ _ _ _ Mem D BE Paths)as PA.
pose proof(Ydlq s after _ _ _ _ _ _ Mem D BE KsE)as KA.
pose proof(Ydlq s after _ _ _ _ _ _ Mem D BE KsR)as RA.
apply(Ydlu start after u h hp out sec live kinds node ek el rk rl pl vp vn ret lo M B Site Pa In Kn);try(apply Lw;[discriminate 1|assumption]).
- unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact V.
- intros Nz;exact(Ydlc after ek el pl(w2n hp)HpL OldA B1 Nz).
- intros Nz;exact(Ydlc after rk rl pl(w2n hp)HpL IncA B2 Nz).
- exact HAl.
- exact PA.
- exact KA.
- exact RA.
- exact B1.
- exact B2.
- exact End.
Qed.
Lemma Ydlw {F}(s t:state 64 F)n ptr len ret:Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YcIw,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s/\be t=be s/\forall a,memory t a<>memory s a ->a=(n+n2w 48)%w \/a=(n+n2w 56)%w.
Proof.
intros N P L E;destruct(evaluate_invariants _ _ _ _ E)as(D&_&Be&_);split;[exact D|split;[exact Be|]].
unfold YcIw in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q s t ret eq_refl E)as(u&W1&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q u t ret eq_refl Rest)as(v&W2&End)end.
destruct(header_store s u(strlit "node")n 48(Var Local(strlit "vptr"))ptr N P W1)as(Loc1&G1&S1).
assert(Nu:Ya u(strlit "node")n)by(unfold Ya;rewrite Loc1;exact N).
assert(Lu:Ya u(strlit "vlen")len)by(unfold Ya;rewrite Loc1;exact L).
destruct(header_store u v(strlit "node")n 56(Var Local(strlit "vlen"))len Nu Lu W2)as(Loc2&G2&S2).
assert(Nv:Ya v(strlit "node")n)by(unfold Ya;rewrite Loc2;exact Nu).
destruct(YmR v _(Var Local(strlit "node"))n ret Nv End)as(-> & ->).
intros a Ch;change(memory v a<>memory s a)in Ch;rewrite S2,S1 in Ch.
destruct(decide(a=(n+n2w 56)%w))as[->|_];[now right|];destruct(decide(a=(n+n2w 48)%w))as[->|_];[now left|contradiction].
Qed.
Theorem Ydlx {F}(start s t:state 64 F)h hp out sec live kinds node rk rl ptr len ret lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->Ydk9 s h ptr len hp out sec live kinds ->live node ->kinds node=leaf_block ->aligned 3 hp ->YhG s(w2n hp)lo live kinds ->YrH s(w2n hp)lo live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\(r=node \/w2n hp<=w2n r) /\Ydlm t h hp out sec live kinds r lo.
Proof.
intros M B At St In Kn HAl WP KsR N Rk Rl P L E.
pose proof(proj1(YdkJ s h ptr len hp out sec live kinds)St)as(Pool&V).
destruct(YdkX s(w2n hp)lo live kinds node WP In ltac:(left;exact Kn))as(ek&el&K&Lk&KsE).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(YxK s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(YxK a node 40 el v Na Lk A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&Pv&Ln).
change(evaluate(Seq YQI Y3A,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YQI Y3A)en)in Site.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
assert(Sen:Ydk9 en h ptr len hp out sec live kinds)by exact St.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YQI,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-.
rewrite Ydlf in Probe;apply YcJ2 in Probe.
destruct(Ybd _ _ _ _ _ _ _ _ Probe)as(vs&pc&ls&rt&vq&z' &u' &Args&Look&Compare&Tail& ->).
apply YcJ2 in Tail;rewrite C in Look.
pose proof(YPG(strlit "memeq")eq_refl vs pc ls rt Look(set_locals ls(dec_clock en))z' _ C Compare)as Obs.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Wl:forall k w,k<>strlit "eq" ->Ya en k w ->Ya entry k w).
{ intros k w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Se:Ydk9 entry h ptr len hp out sec live kinds).
{ unfold Ydk9,Yn in*;rewrite(f_equal fst Obs:memory entry=memory en),(f_equal snd Obs:globals entry=globals en);exact Sen. }
assert(WN:Ya entry(strlit "node")node)by(apply Wl;[discriminate|exact Nd]).
assert(WPv:Ya entry(strlit "vptr")ptr)by(apply Wl;[discriminate|exact Pv]).
assert(WL:Ya entry(strlit "vlen")len)by(apply Wl;[discriminate|exact Ln]).
destruct(Ydlw entry u' node ptr len ret WN WPv WL Tail)as(Dt&Bt&Wt).
destruct(YdkD entry u' h ptr len hp out sec live kinds node ret Se In Kn WN WPv WL Tail)as(-> &Su&_).
exists node;split;[reflexivity|split;[now left|]].
apply Ydln;[exact(proj1(proj1(YdkJ _ h ptr len hp out sec live kinds)Su))|now right|].
destruct(evaluate_invariants _ _ _ _ Compare)as(Dc&_&Bc&_).
pose proof St as(_&_&_&_&_&_&Blocks&_).
assert(PEn:YhG entry(w2n hp)lo live kinds).
{ apply(Ydlp en entry _ _ _ _(f_equal fst Obs:memory entry=memory en));[exact Dc|exact Bc|exact WP]. }
apply(Ydki entry u' hp node lo live kinds[48;56]Blocks In);[|exact Dt|exact Bt| |exact PEn].
+intros o[<-|[<-|[]]];rewrite Kn;split;cbn[Yc6];try lia;intros _;split;discriminate.
+intros a0 Ch;destruct(Wt a0 Ch)as[->| ->];[exists 48|exists 56];split;cbn;tauto.
- destruct(YcLx en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Pm:YnO mid h hp out sec live kinds)by(apply(Ydld en mid h hp out sec live kinds Mem G);exact Pool).
refine(match Ydlv start mid z h hp out sec live kinds node ek el rk rl ptr len ret lo M B Next Pm In Kn _ _ _ _ _ _ _ _ _ _ _ _ _ with ex_intro _ r(conj Rr(conj Hr Gr))=>ex_intro _ r(conj Rr(conj(or_intror Hr)Gr))end);try(unfold Ya;rewrite Loc;assumption).
+exact V.
+exact HAl.
+exact(Ydlp en mid _ _ _ _ Mem D BE WP).
+exact(Ydlq en mid _ _ _ _ _ _ Mem D BE KsE).
+exact(Ydlq en mid _ _ _ _ _ _ Mem D BE KsR).
+exact Run.
Qed.
End Qamd.
Module Qame.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qbg QaC QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY Qaa.
Import Parameters.
Import Qr9 QoR QgX QaC QaK QgM.
Import QaX QAT QaO QbX QAr QaKX QaKV QLW QaB.
Import alignment.
Import QAT QLW QB3 Quu Qamb QamA Qam4 Qaf Qgh Qa7 Qam9 Qam8 Qam7 QaSw Qalh Qam5 Qam6 Qamd QaKV QZH Qamc.
  Definition slot_expr(brn:mlstring)(ie:exp 64):exp 64:=Op asm.Add[Var Local brn;panLang.Const(n2w 32);Panop Mul[ie;panLang.Const(n2w 8)]].
Lemma Ydly {F}(s:state 64 F)brn ie node i:Ya s brn node ->eval s ie=Some(ValWord(n2w i)) ->eval s(slot_expr brn ie)=Some(ValWord(slot_address node i)).
Proof.
intros B R;unfold slot_expr;cbn[eval extra.OPT_MMAP];rewrite B,R.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Theorem Ydlz {F}(s t:state 64 F)h hp out sec live kinds node brn ie cn c i lo:YnO s h hp out sec live kinds ->live node ->kinds node=branch_block ->i<16 ->Ya s brn node ->eval s ie=Some(ValWord(n2w i)) ->Ya s cn c ->YfX live c ->c<>node ->YhG s(w2n hp)lo live kinds ->evaluate(panLang.Store(slot_expr brn ie)(Var Local cn),s)=(None,t) ->YnO t h hp out sec live kinds/\YhG t(w2n hp)lo live kinds/\locals t=locals s/\ memaddrs t=memaddrs s/\be t=be s/\(forall a,a<>slot_address node i ->memory t a=memory s a).
Proof.
intros Pool In Kn I Br Ie Cn Ch Ne Paths Run.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
pose proof(Ydly s brn ie node i Br Ie)as Addr.
destruct(YbT _ _ _(Var Local cn)_ _ Addr Cn Run)as(_&Cell&Away).
destruct(Ybr _ _ _ _ Run)as(Loc&Gl).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Yc6]in NF;pose proof(w2n_lt hp)as HpL.
assert(MemT:forall a,memory t a=if decide(a=slot_address node i)then panSem.Word c else memory s a).
{ intros a;destruct(decide _)as[->|Na];[exact Cell|exact(Away a Na)]. }
split;[|split;[|split;[exact Loc|split;[exact D|split;[exact Be|intros a Na;exact(Away a Na)]]]]].
- apply(YdkN s t h hp out sec live kinds Pool Gl).
+exact(YdkI h hp kinds live node i c(memory s)(memory t)Blocks In Kn I Ch Ne Mem MemT).
+apply Away;unfold slot_address;intro E;apply(YdkB h hp node kinds live(32+i*8)Blocks In(Ap node In)Room); [rewrite Kn;cbn[Yc6];lia|exact E].
- apply(Ydki s t hp node lo live kinds[32+i*8]Blocks In);[|exact D|exact Be| |exact Paths].
+intros o[<-|[]];rewrite Kn;split;[cbn[Yc6];lia|intros[E|E];discriminate E].
+intros a Chg;rewrite MemT in Chg;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction].
Qed.
Lemma Ydm0 {F}(s:state 64 F)a b x y:Ya s a x ->Ya s b y ->eval s(LoadByte(Op asm.Add[Var Local a;Var Local b]))=eval s(LoadByte(panLang.Const(x+y)%w)).
Proof. intros X Y;cbn[eval extra.OPT_MMAP];rewrite X,Y;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Definition Ydm1(ie:exp 64)(cn:string):prog 64:=panLang.Store(slot_expr(strlit "br")ie)(Var Local(strlit cn)).
Definition ext_A:prog 64:=If(Cmp asm.Equal(Var Local(strlit "sal"))(panLang.Const(n2w 1))) (Ydm1(LoadByte(Op asm.Add[Var Local(strlit "seg");Var Local(strlit "pl")]))"child")panLang.Skip.
Definition ext_B:prog 64:=If(Cmp asm.Lower(panLang.Const(n2w 1))(Var Local(strlit "sal"))) (DecCall(strlit "ex")One(strlit "node_new_ext")[Op asm.Add[Var Local(strlit "seg");Var Local(strlit "pl");panLang.Const(n2w 1)];Op asm.Sub[Var Local(strlit "sal");panLang.Const(n2w 1)];Var Local(strlit "child")] (Ydm1(LoadByte(Op asm.Add[Var Local(strlit "seg");Var Local(strlit "pl")]))"ex"))panLang.Skip.
Definition Ydm2:prog 64:=DecCall(strlit "lf")One(strlit "node_new_leaf")[Op asm.Add[Var Local(strlit "rk");Var Local(strlit "pl");panLang.Const(n2w 1)];Op asm.Sub[Var Local(strlit "kal");panLang.Const(n2w 1)];Var Local(strlit "vptr");Var Local(strlit "vlen")](Ydm1(Var Local(strlit "idx"))"lf").
Definition Ydm3:prog 64:=If(Cmp asm.NotEqual(panLang.Load One(slot_expr(strlit "br")(Var Local(strlit "idx"))))(panLang.Const(n2w 0))) (panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 11)])panLang.Skip.
Definition ext_C:prog 64:=If(Cmp asm.Equal(Var Local(strlit "kal"))(panLang.Const(n2w 0)))(YcEM(strlit "br")(strlit "vptr")(strlit "vlen")) (Dec(strlit "idx")One(LoadByte(Op asm.Add[Var Local(strlit "rk");Var Local(strlit "pl")]))(Seq Ydm3 Ydm2)).
Definition Ydm4:prog 64:=Dec(strlit "kal")One(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])(Seq ext_C(panLang.Return(Var Local(strlit "br")))).
Definition Ydm5:prog 64:=Dec(strlit "sal")One(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])(Seq ext_A(Seq ext_B Ydm4)).
Definition Ydm6:prog 64:=Dec(strlit "seg")One(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32)])) (Dec(strlit "sl")One(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 40)])) (Dec(strlit "child")One(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)])) (DecCall(strlit "br")One(strlit "node_new_branch")[]Ydm5))).
Lemma Ydm7:Yh guestFn__split_extension=Ydm6.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydm8(rk pl rl:word 64):w2n pl<w2n rl -> (rk+(pl+n2w 1))%w=(rk+n2w(w2n pl+1))%w/\((rl-pl)-n2w 1)%w=n2w(w2n rl-(w2n pl+1)).
Proof.
intros Lt;split;[rewrite<-(n2w_w2n pl)at 1;rewrite word_add_n2w;reflexivity|].
rewrite(Ydlr rl pl ltac:(lia)).
rewrite(Ydlr(n2w(w2n rl-w2n pl))(n2w 1));rewrite !w2n_n2w,!N.mod_small;try(pose proof(w2n_lt rl);change(dimword 64)with 18446744073709551616 in*;lia).
f_equal;lia.
Qed.
  Theorem witness_ext_C {F}(start s t:state 64 F)h hp out sec live kinds br rk rl pl vp vn lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ext_C s ->YnO s h hp out sec live kinds ->live br ->kinds br=branch_block ->YB1 hp h kinds live vp vn ->Ya s(strlit "br")br ->Ya s(strlit "rk")rk ->Ya s(strlit "pl")pl ->Ya s(strlit "kal")(rl-pl)%w ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->w2n pl<=w2n rl ->YhG s(w2n hp)lo live kinds ->YrH s(w2n hp)lo live kinds rk rl ->evaluate(ext_C,s)=(None,t) ->exists next more ks,YnO t h next out sec more ks/\w2n hp<=w2n next/\ (forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\YhG t(w2n next)lo more ks/\ (forall k w,k<>strlit "idx" ->k<>strlit "lf" ->Ya s k w ->Ya t k w) /\ memaddrs t=memaddrs s/\be t=be s/\(forall a,w2n a<w2n br ->memory t a=memory s a).
Proof.
intros M B At Pool In Kn V Br Rk Pl Kal Vp Vn Le Paths Ks Run.
pose proof(QgX.branch_guard s _ _(n2w 0)Kal)as G.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as AtB.
pose proof(w2n_lt hp)as HpL.
unfold ext_C in Run.
destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Z.
- rewrite Yrw in Run by exact G.
destruct(YdkQ s t h hp out sec live kinds br _ _ vp vn Pool In Kn V Br Vp Vn Run)as(P&Lt&D&Be&FrT).
pose proof(Ydlg s t h hp out sec live kinds br _ _ vp vn lo Pool In Kn Br Vp Vn Paths Run)as PT.
exists hp,live,kinds;split;[exact P|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact PT|]]]]].
split;[intros k w _ _ W;unfold Ya;rewrite Lt;exact W|exact(conj D(conj Be FrT))].
- rewrite Ynk in Run by exact G.
cbn in AtB.
assert(Z1:(rl-pl)%w<>n2w 0)by(intro E1;apply(proj2(bool_decide_spec _))in E1;congruence).
assert(Lt:w2n pl<w2n rl).
{ destruct(N.eq_dec(w2n pl)(w2n rl))as[E|E];[exfalso;apply Z1;assert(pl=rl)as ->by(rewrite<-(n2w_w2n pl),<-(n2w_w2n rl),E;reflexivity);word_ring|lia]. }
pose proof Ks as(Sl&_).
destruct(Ydlc s rk rl pl(w2n hp)HpL Sl Le Z1)as(i&I&Low&Byte).
destruct(Yd3 _ _ _ _ _ _ Run)as(vi&u&Vi&Body& ->).
rewrite(Ydm0 s _ _ rk pl Rk Pl),Byte in Vi;injection Vi as<-.
set(s1:=set_var(strlit "idx")(ValWord(n2w i))s)in Body.
pose proof(reached_child _ _ _ _ _ _ AtB(dec_run _ _ _ _ s _ ltac:(rewrite(Ydm0 s _ _ rk pl Rk Pl);exact Byte)eq_refl))as At1.
destruct(Ya5 _ _ _ _ Body)as(u1&Guard&Leaf).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(YIy _ _ s1 u1 C Guard)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Guard))as AtL.
assert(W1:forall k w,k<>strlit "idx" ->Ya s k w ->Ya s1 k w)by(intros k w Ne W;unfold s1;apply Yat;[congruence|exact W]).
pose proof(YHU _ _ _ _ _ _ _ Leaf)as Ck.
destruct(Yhn _ _ _ _ _ _ _ Leaf)as(vs&b&ls&sh&ret&z&u2&Args&Look&Alloc&Write& ->).
assert(Enter:QJ.entry_call s1(strlit "node_new_leaf")_ b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ AtL(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtLeaf.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
assert(Rk1:Ya s1(strlit "rk")rk)by(apply W1;[discriminate|exact Rk]).
assert(Pl1:Ya s1(strlit "pl")pl)by(apply W1;[discriminate|exact Pl]).
assert(Kal1:Ya s1(strlit "kal")(rl-pl)%w)by(apply W1;[discriminate|exact Kal]).
assert(Vp1:Ya s1(strlit "vptr")vp)by(apply W1;[discriminate|exact Vp]).
assert(Vn1:Ya s1(strlit "vlen")vn)by(apply W1;[discriminate|exact Vn]).
cbn[extra.OPT_MMAP eval]in Args;rewrite Rk1,Pl1,Kal1,Vp1,Vn1 in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in Look;change(code s1)with(code s)in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in*end.
destruct(Ydm8 rk pl rl Lt)as(E1&E2).
assert(Hc:Ya callee(strlit "nib")(rk+(pl+n2w 1))%w/\Ya callee(strlit "nlen")((rl-pl)-n2w 1)%w/\ Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vn).
{ unfold callee,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4).
assert(Pc:YnO callee h hp out sec live kinds)by exact Pool.
assert(Pac:YhG callee(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:YrH callee(w2n hp)lo live kinds(rk+(pl+n2w 1))%w((rl-pl)-n2w 1)%w).
{ rewrite E1,E2;change(YrH s(w2n hp)lo live kinds(rk+n2w(w2n pl+1))%w(n2w(w2n rl-(w2n pl+1)))).
apply Ydkc;[exact HpL|exact Ks|lia]. }
pose proof(Ydkf start callee z h hp out sec live kinds _ _ vp vn ret lo M B AtLeaf Pc V H1 H2 H3 H4 Pac Ksc Alloc)as Pz.
destruct(YdkL start callee z h hp out sec live kinds _ _ vp vn ret M B AtLeaf Pc V H1 H2 H3 H4 Alloc)as(-> &G0&Below&Pool').
set(entry:=set_var(strlit "lf")(ValWord hp)(set_locals(locals s1)z))in Write.
assert(Pe:YnO entry h(Yac hp(n2w 64))out sec(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block))by exact Pool'.
assert(PE:YhG entry(w2n(Yac hp(n2w 64)))lo(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block))by exact Pz.
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks br In)as BF;rewrite Kn in BF;cbn[Yc6]in BF.
assert(KsB:Ygy kinds hp leaf_block br=branch_block)by(unfold Ygy;destruct(decide(br=hp))as[->|_];[lia|exact Kn]).
assert(Be:Ya entry(strlit "br")br)by(unfold entry;apply Yat;[discriminate|apply W1;[discriminate|exact Br]]).
assert(Ie:eval entry(Var Local(strlit "idx"))=Some(ValWord(n2w i)))by(cbn[eval];unfold entry;change(Ya(set_var(strlit "lf")(ValWord hp)(set_locals(locals s1)z))(strlit "idx")(n2w i));apply Yat;[discriminate|change(Ya s1(strlit "idx")(n2w i));apply YaS]).
assert(Lf:Ya entry(strlit "lf")hp)by apply YaS.
destruct(Ydlz entry u2 h _ out sec _ _ br _ _ _ hp i lo Pe(or_introl In)KsB I Be Ie Lf(or_intror(or_intror eq_refl))ltac:(intro E;subst br;lia)PE Write)as(Pu&PathU&Lu&Du&Bu&FrS).
exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Ygy kinds hp leaf_block).
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pool')))))))hp(or_intror eq_refl))as Fit.
split;[exact Pu|split;[lia|split;[intros n[I'| ->];[now left|right;lia]|split]]].
+intros n I';split;[now left|unfold Ygy;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I');pose proof(YkQ(kinds hp));lia|reflexivity]].
+split;[exact PathU|split].
*intros k w N1 N2 W.
apply YcJ;[congruence|].
apply YcJ;[congruence|].
unfold Ya;rewrite Lu;unfold entry;apply Yat;[congruence|apply W1;[exact N1|exact W]].
*destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz&_&Bz&_).
split;[change(memaddrs u2=memaddrs s);rewrite Du;exact Dz|split;[change(be u2=be s);rewrite Bu;exact Bz|]].
intros a A;change(memory u2 a=memory s a);rewrite FrS;[apply Below;lia|].
intro E0;subst a;unfold slot_address in A;rewrite Yq in A by lia;lia.
Qed.
Lemma Ydm9 {F}(s:state 64 F)g p q t: (exists w,eval s g=Some(ValWord w)) ->evaluate(If g p q,s)=(None,t) ->exists w,eval s g=Some(ValWord w) /\evaluate((if negb(bool_decide(w=n2w 0))then p else q),s)=(None,t).
Proof.
intros(w&G)E;exists w;split;[exact G|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord]in E;destruct(negb _);exact E.
Qed.
Lemma YdmA {F}(s:state 64 F)c k w e:Ya s k w ->(e=Var Local k) ->forall x,(x=Cmp c e(panLang.Const(n2w 1)) \/x=Cmp c(panLang.Const(n2w 1))e) ->exists v,eval s x=Some(ValWord v).
Proof. intros H ->x[->| ->];cbn[eval];rewrite H;eexists;reflexivity. Qed.
  Theorem witness_ext_A {F}(s t:state 64 F)h hp out sec live kinds br seg pl child sal i lo:YnO s h hp out sec live kinds ->live br ->kinds br=branch_block ->i<16 ->Ya s(strlit "br")br ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "sal")sal ->Ya s(strlit "child")child ->YfX live child ->child<>br ->eval s(LoadByte(panLang.Const(seg+pl)%w))=Some(ValWord(n2w i)) ->YhG s(w2n hp)lo live kinds ->evaluate(ext_A,s)=(None,t) ->YnO t h hp out sec live kinds/\YhG t(w2n hp)lo live kinds/\locals t=locals s/\ memaddrs t=memaddrs s/\be t=be s/\(forall a,w2n a<w2n br ->memory t a=memory s a).
Proof.
intros Pool In Kn I Br Seg Pl Sal Ch Lc Ne Byte Paths Run.
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks br In)as BF;rewrite Kn in BF;cbn[Yc6]in BF;pose proof(w2n_lt hp).
unfold ext_A in Run;destruct(Ydm9 s _ _ _ t(YdmA s _ _ _ _ Sal eq_refl _(or_introl eq_refl))Run)as(w&_&R).
destruct(negb _).
- destruct(Ydlz s t h hp out sec live kinds br _ _ _ child i lo Pool In Kn I Br ltac:(rewrite(Ydm0 s _ _ seg pl Seg Pl);exact Byte)Ch Lc Ne Paths R)as(P&Pt&L&D&Be&Fr).
split;[exact P|split;[exact Pt|split;[exact L|split;[exact D|split;[exact Be|]]]]].
intros a A;apply Fr;intro E;subst a;unfold slot_address in A;rewrite Yq in A by lia;lia.
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;injection R as<-.
split;[exact Pool|split;[exact Paths|split;[reflexivity|split;[reflexivity|split;[reflexivity|reflexivity]]]]].
Qed.
  Theorem witness_ext_B {F}(start s t:state 64 F)h hp out sec live kinds br seg sl pl child i lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ext_B s ->YnO s h hp out sec live kinds ->live br ->kinds br=branch_block ->i<16 ->Ya s(strlit "br")br ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "sal")(sl-pl)%w ->Ya s(strlit "child")child ->YfX live child ->w2n pl<w2n sl ->w2n(byte_align(seg+pl)%w)<w2n hp ->eval s(LoadByte(panLang.Const(seg+pl)%w))=Some(ValWord(n2w i)) ->YhG s(w2n hp)lo live kinds ->YrH s(w2n hp)lo live kinds seg sl ->evaluate(ext_B,s)=(None,t) ->exists next more ks,YnO t h next out sec more ks/\w2n hp<=w2n next/\ (forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\YhG t(w2n next)lo more ks/\ (forall k w,k<>strlit "ex" ->Ya s k w ->Ya t k w) /\memaddrs t=memaddrs s/\be t=be s/\ (forall a,w2n a<w2n br ->memory t a=memory s a).
Proof.
intros M B At Pool In Kn I Br Seg Pl Sal Ch Lc Lt KeyLow Byte Paths Ks Run.
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks br In)as BF;rewrite Kn in BF;cbn[Yc6]in BF;pose proof(w2n_lt hp)as HpL.
pose proof(YN _ _(proj1 M)_ _ At)as C.
unfold ext_B in Run;destruct(Ydm9 s _ _ _ t(YdmA s _ _ _ _ Sal eq_refl _(or_intror eq_refl))Run)as(w&G&R).
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as AtB.
destruct(negb _).
2:{ rewrite evaluate_eqn in R;cbn[evaluate_body]in R;injection R as<-.
exists hp,live,kinds;split;[exact Pool|split;[lia|split;[intros n I';now left|split;[intros n I';auto|split;[exact Paths|]]]]].
split;[intros;assumption|split;[reflexivity|split;[reflexivity|reflexivity]]]. }
pose proof(YHU _ _ _ _ _ _ _ R)as Ck.
destruct(Yhn _ _ _ _ _ _ _ R)as(vs&b&ls&sh&ret&z&u&Args&Look&Alloc&Write& ->).
assert(Enter:QJ.entry_call s(strlit "node_new_ext")_ b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ AtB(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtExt.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in*end.
destruct(Ydm8 seg pl sl Lt)as(E1&E2).
assert(Hc:Ya callee(strlit "nib")(seg+(pl+n2w 1))%w/\Ya callee(strlit "nlen")((sl-pl)-n2w 1)%w/\Ya callee(strlit "child")child).
{ unfold callee,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3).
assert(Pc:YnO callee h hp out sec live kinds)by exact Pool.
assert(Pac:YhG callee(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:YrH callee(w2n hp)lo live kinds(seg+(pl+n2w 1))%w((sl-pl)-n2w 1)%w).
{ rewrite E1,E2;change(YrH s(w2n hp)lo live kinds(seg+n2w(w2n pl+1))%w(n2w(w2n sl-(w2n pl+1)))).
apply Ydkc;[exact HpL|exact Ks|lia]. }
pose proof(Ydkh start callee z h hp out sec live kinds _ _ child ret lo M B AtExt Pc Lc H1 H2 H3 Pac Ksc Alloc)as Pz.
destruct(YdkT start callee z h hp out sec live kinds _ _ child ret M B AtExt Pc Lc H1 H2 H3 Alloc)as(-> &G0&Below&Pool').
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz&_&Bz&_).
set(entry:=set_var(strlit "ex")(ValWord hp)(set_locals(locals s)z))in Write.
assert(Pe:YnO entry h(Yac hp(n2w 56))out sec(fun x=>live x \/x=hp)(Ygy kinds hp extension_block))by exact Pool'.
assert(PE:YhG entry(w2n(Yac hp(n2w 56)))lo(fun x=>live x \/x=hp)(Ygy kinds hp extension_block))by exact Pz.
assert(KsB:Ygy kinds hp extension_block br=branch_block)by(unfold Ygy;destruct(decide(br=hp))as[->|_];[lia|exact Kn]).
assert(We:forall k w0,k<>strlit "ex" ->Ya s k w0 ->Ya entry k w0)by(intros k w0 Nk W;unfold entry;apply Yat;[congruence|exact W]).
assert(SegE:Ya entry(strlit "seg")seg)by(apply We;[discriminate|exact Seg]).
assert(PlE:Ya entry(strlit "pl")pl)by(apply We;[discriminate|exact Pl]).
assert(BrE:Ya entry(strlit "br")br)by(apply We;[discriminate|exact Br]).
assert(Ie:eval entry(LoadByte(Op asm.Add[Var Local(strlit "seg");Var Local(strlit "pl")]))=Some(ValWord(n2w i))).
{ rewrite(Ydm0 entry _ _ seg pl SegE PlE).
rewrite(YcEJ s entry _ Dz Bz);[exact Byte|change(memory z(byte_align(seg+pl)%w)=memory s(byte_align(seg+pl)%w));apply Below;exact KeyLow]. }
assert(Ex:Ya entry(strlit "ex")hp)by apply YaS.
destruct(Ydlz entry u h _ out sec _ _ br _ _ _ hp i lo Pe(or_introl In)KsB I BrE Ie Ex(or_intror(or_intror eq_refl))ltac:(intro E;subst br;lia)PE Write)as(Pu&PathU&Lu&Du&Bu&Fu).
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pool')))))))hp(or_intror eq_refl))as Fit.
exists(Yac hp(n2w 56)),(fun x=>live x \/x=hp),(Ygy kinds hp extension_block).
split;[exact Pu|split;[lia|split;[intros n[I'| ->];[now left|right;lia]|split]]].
- intros n I';split;[now left|unfold Ygy;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I');pose proof(YkQ(kinds hp));lia|reflexivity]].
- split;[exact PathU|split;[|split;[change(memaddrs u=memaddrs s);rewrite Du;exact Dz|split;[change(be u=be s);rewrite Bu;exact Bz|]]]].
+intros k w0 Nk W;apply YcJ;[congruence|];unfold Ya;rewrite Lu;exact(We k w0 Nk W).
+intros a A;change(memory u a=memory s a);rewrite Fu;[apply Below;lia|].
intro E;subst a;unfold slot_address in A;rewrite Yq in A by lia;lia.
Qed.
  Theorem YdmB {F}(start s t:state 64 F)h hp out sec live kinds node rk rl pl vp vn ret lo:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__split_extension)s ->YnO s h hp out sec live kinds ->aligned 3 hp ->live node ->kinds node=extension_block ->YB1 hp h kinds live vp vn ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->YhG s(w2n hp)lo live kinds ->YrH s(w2n hp)lo live kinds rk rl ->w2n pl<=w2n rl -> (forall key len,memory s(node+n2w 32)%w=panSem.Word key ->memory s(node+n2w 40)%w=panSem.Word len ->w2n pl<w2n len) ->evaluate(Yh guestFn__split_extension,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\Ydlm t h hp out sec live kinds hp lo/\ memaddrs t=memaddrs s/\be t=be s/\(forall a,w2n a<w2n hp ->memory t a=memory s a).
Proof.
intros M B At Pool HAl In Kn V N Rk Rl Pl Vp Vn Paths KsR LeR LtL E.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
destruct(YdkX s(w2n hp)lo live kinds node Paths In ltac:(right;exact Kn))as(seg&sl&K32&K40&KsS).
pose proof(LtL seg sl K32 K40)as LtS.
destruct(memory s(node+n2w 48)%w)as[child]eqn:K48.
assert(Lc:YfX live child).
{ destruct Mem as((Graph&_) &_);destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YET]in Ed;rewrite K48 in Ed;exact Ed. }
pose proof KsS as(SlS&_).
assert(Z1:(sl-pl)%w<>n2w 0).
{ intro E0;rewrite(Ydlr sl pl ltac:(lia))in E0;apply(f_equal w2n)in E0.
rewrite w2n_n2w,N.mod_small in E0 by(pose proof(w2n_lt sl);lia);change(w2n(n2w 0:word 64))with 0 in E0;lia. }
destruct(Ydlc s seg sl pl(w2n hp)HpL SlS ltac:(lia)Z1)as(i&I&KeyLow&Byte).
rewrite Ydm7 in At,E;unfold Ydm6 in At,E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v1&u1&A1&_&At1&E1& ->).
pose proof(YxK s node 32 seg v1 N K32 A1)as ->.
set(a1:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(N1:Ya a1(strlit "node")node)by(unfold a1;apply Yat;[discriminate|exact N]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v2&u2&A2&_&At2&E2& ->).
pose proof(YxK a1 node 40 sl v2 N1 K40 A2)as ->.
set(a2:=set_var(strlit "sl")(ValWord sl)a1)in*.
assert(N2:Ya a2(strlit "node")node)by(unfold a2;apply Yat;[discriminate|exact N1]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 E2)as(v3&u3&A3&_&At3&E3& ->).
pose proof(YxK a2 node 48 child v3 N2 K48 A3)as ->.
set(a3:=set_var(strlit "child")(ValWord child)a2)in*.
assert(W3:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "child" ->Ya s k w ->Ya a3 k w).
{ intros k w X Y Z W;unfold a3,a2,a1;apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]. }
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At3 E3)as(vs&pc&ls&rt&val&z&u4&Args&Look&Enter&Alloc&_&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
pose proof(YN _ _(proj1 M)_ _ At)as C.
change(lookup_code(code a3)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;change(code a3)with(code s)in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Pe:YnO en h hp out sec live kinds)by exact Pool.
assert(Pa:YhG en(w2n hp)lo live kinds)by exact Paths.
pose proof(Ydkg start en z h hp out sec live kinds val lo M B Enter Pe Pa Alloc)as PathsZ.
destruct(YdkM start en z h hp out sec live kinds val M B Enter Pe Alloc)as(-> &G0&Below0&Slots&Pool0).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz&_&Bz&_).
set(h0:=Yac hp(n2w 176))in*;set(live0:=fun n=>live n \/n=hp);set(ks0:=Ygy kinds hp branch_block).
pose proof Pool0 as(_&_&_&_&_&_&Blocks0&_).
assert(Room0:w2n hp+176<=w2n h0)by(pose proof(proj1 Blocks0 hp(or_intror eq_refl))as X;unfold ks0,Ygy in X;destruct(decide _)as[_|No];[exact X|contradiction]).
assert(T0:ks0 hp=branch_block)by(unfold ks0,Ygy;destruct(decide _);congruence).
assert(Grow0:forall n,live0 n ->live n \/w2n hp<=w2n n)by(intros n[I0| ->];[now left|right;lia]).
assert(Same0:forall n,live n ->ks0 n=kinds n).
{ intros n I0;unfold ks0,Ygy;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I0);pose proof(YkQ(kinds hp));lia|reflexivity]. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(e4:=st)in*end.
assert(W4:forall k w,k<>strlit "br" ->Ya a3 k w ->Ya e4 k w).
{ intros k w X W;unfold e4,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W. }
assert(Br4:Ya e4(strlit "br")hp)by(unfold e4,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Sl4:Ya e4(strlit "sl")sl)by(apply W4;[discriminate|unfold a3;apply Yat;[discriminate|apply YaS]]).
assert(Pl4:Ya e4(strlit "pl")pl)by(apply W4;[discriminate|apply W3;[discriminate..|exact Pl]]).
unfold Ydm5 in Site,Tail.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Tail)as(v5&u5&A5&_&At5&E5& ->).
cbn[eval extra.OPT_MMAP]in A5;rewrite Sl4,Pl4 in A5;cbn in A5;injection A5 as<-.
set(a5:=set_var(strlit "sal")(ValWord(sl-pl)%w)e4)in*.
assert(W5:forall k w,k<>strlit "sal" ->Ya e4 k w ->Ya a5 k w)by(intros k w X W;unfold a5;apply Yat;[congruence|exact W]).
destruct(YaG ext_A _ a5 u5 ret eq_refl E5)as(u6&RA&T6).
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ RA))as Rest6.
destruct(YaG ext_B _ u6 u5 ret eq_refl T6)as(u7&RB&T7).
pose proof(reached_child _ _ _ _ _ _ Rest6(seq_left_run _ _ _))as AtB.
pose proof(reached_child _ _ _ _ _ _ Rest6(seq_right_run _ _ _ _ RB))as AtT.
assert(Seg5:Ya a5(strlit "seg")seg)by(apply W5;[discriminate|apply W4;[discriminate|unfold a3,a2;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]]]).
assert(Pl5:Ya a5(strlit "pl")pl)by(apply W5;[discriminate|exact Pl4]).
assert(Br5:Ya a5(strlit "br")hp)by(apply W5;[discriminate|exact Br4]).
assert(Sal5:Ya a5(strlit "sal")(sl-pl)%w)by apply YaS.
assert(Ch5:Ya a5(strlit "child")child)by(apply W5;[discriminate|apply W4;[discriminate|apply YaS]]).
assert(Byte5:eval a5(LoadByte(panLang.Const(seg+pl)%w))=Some(ValWord(n2w i))).
{ rewrite(YcEJ s a5 _ Dz Bz);[exact Byte|change(memory z(byte_align(seg+pl)%w)=memory s(byte_align(seg+pl)%w));apply Below0;exact KeyLow]. }
assert(Lc0:YfX live0 child)by(destruct Lc as[Z|I0];[now left|right;left;exact I0]).
assert(ChNe:child<>hp).
{ intro E0;subst child;destruct Lc as[Z|I0]; [pose proof Pool as(_&_&Rm&_);rewrite Z in Rm;change(w2n(n2w 0:word 64))with 0 in Rm;lia|pose proof(proj1 Blocks hp I0);pose proof(YkQ(kinds hp));lia]. }
assert(P5:YnO a5 h h0 out sec live0 ks0)by exact Pool0.
assert(Q5:YhG a5(w2n h0)lo live0 ks0)by exact PathsZ.
destruct(witness_ext_A a5 u6 h h0 out sec live0 ks0 hp seg pl child(sl-pl)%w i lo P5(or_intror eq_refl)T0 I Br5 Seg5 Pl5 Sal5 Ch5 Lc0 ChNe Byte5 Q5 RA)as(P6&Q6&L6&D6&B6&F6).
assert(W6:forall k w,Ya a5 k w ->Ya u6 k w)by(intros k w W;unfold Ya;rewrite L6;exact W).
assert(Byte6:eval u6(LoadByte(panLang.Const(seg+pl)%w))=Some(ValWord(n2w i))).
{ rewrite(YcEJ a5 u6 _ D6 B6);[exact Byte5|apply F6;exact KeyLow]. }
assert(Mem6:forall a,w2n a<w2n hp ->memory u6 a=memory s a).
{ intros a A0;rewrite F6 by exact A0;change(memory z a=memory s a);exact(Below0 a A0). }
assert(Dm6:memaddrs u6=memaddrs s)by(rewrite D6;exact Dz).
assert(Be6:be u6=be s)by(rewrite B6;exact Bz).
assert(KS6:YrH u6(w2n h0)lo live0 ks0 seg sl).
{ apply(Ydka s u6 hp h0 lo live kinds live0 ks0 seg sl HAl ltac:(lia)Dm6 Be6);[intros a A0;apply Mem6;lia|exact Grow0|exact Same0|exact KsS]. }
destruct(witness_ext_B start u6 u7 h h0 out sec live0 ks0 hp seg sl pl child i lo M B AtB P6(or_intror eq_refl)T0 I(W6 _ _ Br5)(W6 _ _ Seg5)(W6 _ _ Pl5)(W6 _ _ Sal5)(W6 _ _ Ch5)Lc0 LtS ltac:(lia)Byte6 Q6 KS6 RB)as(h1&live1&ks1&P7&G7&Up7&Old7&Q7&W7&D7&B7&F7).
destruct(Old7 hp(or_intror eq_refl))as(R7&T7').
unfold Ydm4 in AtT,T7.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ AtT T7)as(v8&u8&A8&_&At8&E8& ->).
assert(Rl7:Ya u7(strlit "rl")rl)by(apply W7;[discriminate|apply W6,W5;[discriminate|apply W4;[discriminate|apply W3;[discriminate..|exact Rl]]]]).
assert(Pl7:Ya u7(strlit "pl")pl)by(apply W7;[discriminate|apply W6;exact Pl5]).
cbn[eval extra.OPT_MMAP]in A8;rewrite Rl7,Pl7 in A8;cbn in A8;injection A8 as<-.
set(a8:=set_var(strlit "kal")(ValWord(rl-pl)%w)u7)in*.
assert(W8:forall k w,k<>strlit "kal" ->Ya u7 k w ->Ya a8 k w)by(intros k w X W;unfold a8;apply Yat;[congruence|exact W]).
destruct(YaG ext_C _ a8 u8 ret eq_refl E8)as(u9&RC&T9).
pose proof(reached_child _ _ _ _ _ _ At8(seq_left_run _ _ _))as AtC.
assert(Grow07:forall n,live1 n ->live n \/w2n hp<=w2n n).
{ intros n I0;destruct(Up7 n I0)as[J|U];[destruct(Grow0 n J)as[J'|U'];[now left|right;lia]|right;lia]. }
assert(Same07:forall n,live n ->ks1 n=kinds n)by(intros n I0;rewrite(proj2(Old7 n(or_introl I0)));exact(Same0 n I0)).
assert(Mem8:forall a,w2n a<w2n hp ->memory a8 a=memory s a).
{ intros a A0;change(memory u7 a=memory s a);rewrite F7 by exact A0;exact(Mem6 a A0). }
assert(Dm8:memaddrs a8=memaddrs s)by(change(memaddrs u7=memaddrs s);rewrite D7;exact Dm6).
assert(Be8:be a8=be s)by(change(be u7=be s);rewrite B7;exact Be6).
assert(KR8:YrH a8(w2n h1)lo live1 ks1 rk rl).
{ apply(Ydka s a8 hp h1 lo live kinds live1 ks1 rk rl HAl ltac:(lia)Dm8 Be8);[intros a A0;apply Mem8;lia|exact Grow07|exact Same07|exact KsR]. }
assert(V8:YB1 h1 h ks1 live1 vp vn)by exact(YdkE hp h1 h kinds ks1 live live1 vp vn V ltac:(lia)Grow07 Same07).
assert(Has8:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "child" ->k<>strlit "br" ->k<>strlit "sal" ->k<>strlit "ex" ->k<>strlit "kal" ->Ya s k w ->Ya a8 k w).
{ intros k w X1 X2 X3 X4 X5 X6 X7 W;apply W8;[exact X7|apply W7;[exact X6|apply W6,W5;[exact X5|apply W4;[exact X4|apply W3;[exact X1|exact X2|exact X3|exact W]]]]]. }
assert(Br8:Ya a8(strlit "br")hp)by(apply W8;[discriminate|apply W7;[discriminate|apply W6;exact Br5]]).
assert(Rk8:Ya a8(strlit "rk")rk)by(apply Has8;[discriminate..|exact Rk]).
assert(Pl8:Ya a8(strlit "pl")pl)by(apply W8;[discriminate|exact Pl7]).
assert(Kal8:Ya a8(strlit "kal")(rl-pl)%w)by apply YaS.
assert(Vp8:Ya a8(strlit "vptr")vp)by(apply Has8;[discriminate..|exact Vp]).
assert(Vn8:Ya a8(strlit "vlen")vn)by(apply Has8;[discriminate..|exact Vn]).
destruct(witness_ext_C start a8 u9 h h1 out sec live1 ks1 hp rk rl pl vp vn lo M B AtC P7 R7 ltac:(rewrite T7';exact T0)V8 Br8 Rk8 Pl8 Kal8 Vp8 Vn8 LeR Q7 KR8 RC)as(h2&live2&ks2&P9&G9&Up9&Old9&Q9&W9&D9&B9&F9).
assert(Br9:Ya u9(strlit "br")hp)by(apply W9;[discriminate|discriminate|apply W8;[discriminate|apply W7;[discriminate|apply W6;exact Br5]]]).
destruct(YmR u9 _(Var Local(strlit "br"))hp ret Br9 T9)as(-> & ->).
split;[reflexivity|split].
- exists h2,live2,ks2;split;[exact P9|split;[right;apply(proj1(Old9 hp R7))|split;[lia|split]]].
+intros n I0;destruct(Up9 n I0)as[J|U];[exact(Grow07 n J)|right;lia].
+split;[|exact Q9].
intros n I0;destruct(Old9 n(proj1(Old7 n(or_introl I0))))as(J&K9);split;[exact J|rewrite K9;exact(Same07 n I0)].
- split;[change(memaddrs u9=memaddrs s);rewrite D9;exact Dm8|split;[change(be u9=be s);rewrite B9;exact Be8|]].
intros a A0;change(memory u9 a=memory s a);rewrite F9 by exact A0;exact(Mem8 a A0).
Qed.
End Qame.
Module Qamf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY.
Import Parameters.
Import Qr9 QoR QgX QI2 QaK QgM.
Import QaX QAT QaO QbX QAr.
Import alignment.
Import QAT Qam4 Qa7 QZH QI2 Qa0L QgM Qame QaFj Qsr QyY QAr QaT0 QaUK QaSw Qr9 Qam6 Qam5 Qalg Qam7 Qam8 QamA QaK QgX.
  Theorem YdmC h hp kinds live n c(m m':YxU):YjO(w2n hp)live kinds ->live n ->kinds n=extension_block ->YfX live c ->c<>n ->holds(YQk h hp kinds live)m -> (forall a,m' a=if decide(a=(n+n2w 48)%w)then panSem.Word c else m a) ->holds(YQk h hp kinds live)m'.
Proof.
intros Blocks In Kn Child Ne((G&V&C&E&B) &A)Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[48] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide _)as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[48] ->o+8<=Yc6(kinds n))by(intros o Io;rewrite Kn;cbn[Yc6];destruct Io as[<-|[]];lia).
pose proof(Ydk5 hp n live kinds[48]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[Yc6]in NF;pose proof(w2n_lt hp)as HpL.
assert(Out:forall o,o<>48 ->~List.In o[48])by(intros o O[E'|[]];lia).
assert(N48:m'(n+n2w 48)%w=panSem.Word c)by(rewrite Mem;destruct(decide _)as[_|No];[reflexivity|exfalso;apply No;reflexivity]).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- intros k Ik;destruct(G k Ik)as(Tag&Ed).
assert(T0:m' k=m k).
{ pose proof(Field k 0 Ik ltac:(pose proof(YkQ(kinds k));lia))as X.
rewrite(proj1 WORD_ADD_0 k)in X;apply X;destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left]. }
rewrite T0;split;[exact Tag|].
destruct(kinds k)eqn:K;cbn[YET]in Ed|-*;try exact Ed.
+destruct(decide(k=n))as[->|Nk];[rewrite N48;exact Child|].
rewrite Field;[exact Ed|exact Ik|try rewrite K;cbn[Yc6];lia|now left].
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
intros j J;unfold Ylm,slot_address;rewrite Field;[exact(Ed j J)|exact Ik|try rewrite K;cbn[Yc6];lia|now left].
- apply(holds_local _ m m');[|exact V].
intros a Cell;destruct(YcfG _ _ _ Cell)as(k&off&Ik& -> &Fit&O).
apply Field;[exact Ik|exact Fit|destruct(decide(k=n))as[->|Nk];[right;apply Out;destruct O as[(K&_)|(K&_)];rewrite Kn in K;discriminate K|now left]].
- intros k Ik;destruct(C k Ik)as(Al&D&Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(YkQ(kinds k));lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+destruct(decide(k=n))as[->|Nk];[rewrite N48;cbn[theWord];exact Ne|].
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[Yc6];lia|now left].
+assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
intros j J;unfold Ylm,slot_address;rewrite Field;[exact(Ek j J)|exact Ik|try rewrite K;cbn[Yc6];lia|now left].
- intros k off Ik Key;pose proof(Ycgz _ _ Key)as R.
assert(Ok:forall o,o=off \/o=off+8 ->m'(k+n2w o)%w=m(k+n2w o)%w).
{ intros o Oo;apply Field;[exact Ik|destruct Oo as[->| ->];lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;rewrite Kn in Key;discriminate Key|now left]. }
rewrite(Ok off(or_introl eq_refl)),(Ok(off+8)(or_intror eq_refl));exact(A k off Ik Key).
Qed.
    Theorem YdmD {F}(s t:state 64 F)h hp out sec live kinds slot r lo:YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->YfX live r -> (slot<>n2w 0 ->exists parent,live parent/\((kinds parent=extension_block/\slot=(parent+n2w 48)%w) \/ (kinds parent=branch_block/\exists i,i<16/\slot=slot_address parent i)) /\r<>parent) ->evaluate(Y02,s)=(None,t) ->YnO t h hp out sec live kinds/\YhG t(w2n hp)lo live kinds/\ memaddrs t=memaddrs s/\be t=be s/\ ((slot=n2w 0/\locals t=locals s|+ (strlit "result",ValWord r)) \/(slot<>n2w 0/\locals t=locals s/\memory t slot=panSem.Word r)).
Proof.
intros Pool Paths Sl R Lr Parent Run.
pose proof(QgX.branch_guard s _ _(n2w 0)Sl)as G.
unfold Y02 in Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
destruct(bool_decide(slot=n2w 0))eqn:Z.
- rewrite Yrw in Run by exact G.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite R in Run.
destruct(is_valid_value _ _ _ _)eqn:Vv in Run;[|discriminate Run];injection Run as<-.
split;[exact Pool|split;[exact Paths|split;[reflexivity|split;[reflexivity|left]]]].
split;[apply(proj1(bool_decide_spec _));exact Z|reflexivity].
- rewrite Ynk in Run by exact G.
assert(Nz:slot<>n2w 0)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
destruct(Parent Nz)as(p&Ip&Pk&Ne).
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
pose proof(proj1 Blocks p Ip)as PF;pose proof(w2n_lt hp)as HpL.
destruct(YbT _ _(Var Local(strlit "slot"))(Var Local(strlit "r"))slot r Sl R Run)as(_&Cell&Away).
destruct(Ybr _ _ _ _ Run)as(Loc&Gl).
assert(MemT:forall a,memory t a=if decide(a=slot)then panSem.Word r else memory s a).
{ intros a;destruct(decide _)as[->|Na];[exact Cell|exact(Away a Na)]. }
destruct Pk as[(Kp& ->)|(Kp&i&I& ->)].
+assert(Np:r<>p)by exact Ne.
split;[|split;[|split;[exact D|split;[exact Be|right;split;[exact Nz|split;[exact Loc|exact Cell]]]]]].
*apply(YdkN s t h hp out sec live kinds Pool Gl).
-- exact(YdmC h hp kinds live p r(memory s)(memory t)Blocks Ip Kp Lr Np Mem MemT).
-- apply Away;intro E0;apply(YdkB h hp p kinds live 48 Blocks Ip(Ap p Ip)Room);[rewrite Kp;cbn[Yc6];lia|exact E0].
*apply(Ydki s t hp p lo live kinds[48]Blocks Ip);[|exact D|exact Be| |exact Paths].
-- intros o[<-|[]];rewrite Kp;split;[cbn[Yc6];lia|intros _;split;discriminate].
-- intros a Chg;rewrite MemT in Chg;destruct(decide _)as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction].
+assert(Np:r<>p)by exact Ne.
split;[|split;[|split;[exact D|split;[exact Be|right;split;[exact Nz|split;[exact Loc|exact Cell]]]]]].
*apply(YdkN s t h hp out sec live kinds Pool Gl).
-- exact(YdkI h hp kinds live p i r(memory s)(memory t)Blocks Ip Kp I Lr Np Mem MemT).
-- apply Away;unfold slot_address;intro E0;apply(YdkB h hp p kinds live(32+i*8)Blocks Ip(Ap p Ip)Room);[rewrite Kp;cbn[Yc6];lia|exact E0].
*apply(Ydki s t hp p lo live kinds[32+i*8]Blocks Ip);[|exact D|exact Be| |exact Paths].
-- intros o[<-|[]];rewrite Kp;split;[cbn[Yc6];lia|intros[E0|E0];discriminate E0].
-- intros a Chg;rewrite MemT in Chg;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction].
Qed.
Definition lv(n:string):exp 64:=Var Local(strlit n).
Definition key_at:exp 64:=Op asm.Add[lv "key";lv "level"].
Definition key_rest:exp 64:=Op asm.Sub[lv "klen";lv "level"].
Definition YdmE(f:string)(args:list(exp 64)):prog 64:=panLang.Call(Some(Some(Local,strlit "r"),None))(strlit f)args.
Definition YdmF:prog 64:=YdmE "node_new_leaf"[key_at;key_rest;lv "vptr";lv "vlen"].
Definition YdmG:prog 64:=YdmE "_insert_into_leaf"[lv "node";key_at;key_rest;lv "vptr";lv "vlen"].
Definition YdmH:prog 64:=Seq(Assign Local(strlit "r")(lv "node")) (Seq(Assign Local(strlit "next_node")(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 48)]))) (Seq(Assign Local(strlit "next_slot")(Op asm.Add[lv "node";panLang.Const(n2w 48)])) (Seq(Assign Local(strlit "next_level")(Op asm.Add[lv "level";lv "pl"]))(Assign Local(strlit "go")(panLang.Const(n2w 1)))))).
Definition YdmI:prog 64:=DecCall(strlit "br")One(strlit "_split_extension")[lv "node";key_at;key_rest;lv "vptr";lv "vlen";lv "pl"] (If(Cmp asm.Lower(panLang.Const(n2w 0))(lv "pl"))(YdmE "node_new_ext"[lv "seg";lv "pl";lv "br"])(Assign Local(strlit "r")(lv "br"))).
Definition YdmJ:prog 64:=Dec(strlit "seg")One(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 32)])) (Dec(strlit "sl")One(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 40)])) (DecCall(strlit "pl")One(strlit "common_prefix_length")[lv "seg";lv "sl";key_at;key_rest] (If(Cmp asm.Equal(lv "pl")(lv "sl"))YdmH YdmI))).
Definition YdmK:prog 64:=Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 160)])(lv "vptr")) (Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 168)])(lv "vlen"))(Assign Local(strlit "r")(lv "node"))).
Definition YdmL:prog 64:=Dec(strlit "idx")One(LoadByte key_at) (Seq(Assign Local(strlit "r")(lv "node")) (Seq(Assign Local(strlit "next_node")(panLang.Load One(slot_expr(strlit "node")(lv "idx")))) (Seq(Assign Local(strlit "next_slot")(slot_expr(strlit "node")(lv "idx"))) (Seq(Assign Local(strlit "next_level")(Op asm.Add[lv "level";panLang.Const(n2w 1)]))(Assign Local(strlit "go")(panLang.Const(n2w 1))))))).
Definition YdmM:prog 64:=If(Cmp asm.Equal(lv "level")(lv "klen"))YdmK YdmL.
Definition YdmN:prog 64:=Dec(strlit "k")One(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 0)])) (Seq(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip) (Seq Y0c(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))YdmG(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))YdmJ YdmM)))).
Definition YdmO:prog 64:=If(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))YdmF YdmN.
  Lemma YdmP {F} g args(s t:state 64 F)w:code s=Yi ->eval s g=Some(ValWord w) ->w<>n2w 0 ->evaluate(If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip,s)<>(None,t).
Proof.
intros C G Nz E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord]in E.
assert(Ne:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide _)eqn:B;[apply(proj1(bool_decide_spec _))in B;contradiction|reflexivity]).
rewrite Ne in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];rewrite C in E;unfold lookup_code in E.
rewrite mpt_fail_lookup in E;destruct(_&&_)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate _)as[[r|]z]eqn:B;[destruct r|];try discriminate E.
eapply Ya7w;exact B.
Qed.
End Qamf.
Module Qamg.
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
Import QaM Qwt Qav Qbs Qmo QG QcW Qlc QaI Qci QhB Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaI Qav Qae QQm.
Import alignment.
  Definition YdmQ(p:prog 64):bool:=match p with|If(Cmp _(Var Local k)_)(panLang.Call(Some(Some(Local,r),None))f _)_=>bool_decide(k=strlit "node") &&bool_decide(f=strlit "node_new_leaf") |_=>false end.
Example choice_writers_exclusion:forallb(YaD YdmQ writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example choice_init_exclusion:forallb(YaD YdmQ Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdmR {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YdmQ p=true ->reached QG.entry_call s p u ->YgZ u.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p u)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaR YdmQ Ykd choice_init_exclusion YgO(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgO,?st)=(None,?a) |- _=>pose proof(Yzy st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgZ a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YXK Ypq a 0)by(apply(Yb2p Ypq a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLe Ypq a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybdm Ypq a 0 C B Rel YdmQ choice_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Theorem YdmS {F}(start s:state 64 F)p heap:mapped start ->base_addr start=n2w sourceBase ->YdmQ p=true ->reached QG.entry_call start p s ->Yn s heap ->aligned 3 heap/\sourceBase<=w2n heap.
Proof.
intros M Base Mark Path Hp;destruct(YdmR start s p M Base Mark Path)as(q&Ptr&Lo&_&A).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-;exact(conj A Lo).
Qed.
End Qamg.
Module Qamh.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qbg QaC QQ.
Import lemmas.
Import Quu Qs0 QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY Qaa.
Import Parameters.
Import Qr9 QoR QgX QaC QI2 QOv Qmh QgM.
Import QaX QAT QbX QAr QZs Qa6H Qa6G.
Import alignment.
Import QAT QZs Qam4 Qaf Qa7 Qam9 QZH QI2 QgM Qame Qsr QyY QAr QaSw Qr9 Qam6 Qam5 Qam7 Qam8 QamA QaC QgX Qamf Qamd Qamb QbC Qmh QEV QaZ Qa6G Qa6H Qs0 Quu QU Qalh QaA QOv.
Definition Y7d {F}(s:state 64 F)(h hp out sec:word 64)live kinds lo(key klen level vp vn node:word 64):=YnO s h hp out sec live kinds/\YhG s(w2n hp)lo live kinds/\YB1 hp h kinds live vp vn/\ YrH s(w2n hp)lo live kinds key klen/\w2n level<=w2n klen/\ Ya s(strlit "key")key/\Ya s(strlit "klen")klen/\Ya s(strlit "level")level/\ Ya s(strlit "vptr")vp/\Ya s(strlit "vlen")vn/\Ya s(strlit "node")node/\YfX live node.
Definition YdmT {F}(t:state 64 F)(more:word 64->Prop)ks(ns nn node:word 64):=more node/\((ks node=extension_block/\ns=(node+n2w 48)%w) \/(ks node=branch_block/\exists i,i<16/\ns=slot_address node i)) /\ memory t ns=panSem.Word nn/\YfX more nn/\nn<>node.
Definition YdmU {F}(s t:state 64 F)(h hp out sec:word 64)live kinds lo(key klen level vp vn node:word 64):=exists hp' more ks r,YnO t h hp' out sec more ks/\YhG t(w2n hp')lo more ks/\w2n hp<=w2n hp' /\ (forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\ Ya t(strlit "r")r/\YfX more r/\(r=node \/w2n hp<=w2n r) /\ (forall k w,(k=strlit "slot" \/k=strlit "result") ->Ya s k w ->Ya t k w) /\ ((Ya t(strlit "go")(n2w 0)) \/ (Ya t(strlit "go")(n2w 1) /\exists nn ns nl,Ya t(strlit "next_node")nn/\Ya t(strlit "next_slot")ns/\ Ya t(strlit "next_level")nl/\r=node/\YdmT t more ks ns nn node/\w2n nl<=w2n klen/\ YrH t(w2n hp')lo more ks key klen/\YB1 hp' h ks more vp vn/\ (forall k w,(k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen") ->Ya s k w ->Ya t k w))).
  Theorem YdmV {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YdmF s ->Y7d s h hp out sec live kinds lo key klen level vp vn(n2w 0) ->Ya s(strlit "go")(n2w 0) ->evaluate(YdmF,s)=(None,t) ->YdmU s t h hp out sec live kinds lo key klen level vp vn(n2w 0).
Proof.
intros M B At(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&_&_)Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(YqI _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Ck:clock s<>0).
{ intro Z;unfold YdmF,YdmE in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "node_new_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
pose proof(YN _ _(proj1 M)_ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hc:Ya callee(strlit "nib")(key+level)%w/\Ya callee(strlit "nlen")(klen-level)%w/\ Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vn).
{ unfold callee,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4).
assert(Pc:YnO callee h hp out sec live kinds)by exact Pool.
assert(Pac:YhG callee(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:YrH callee(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(Ydlr klen level Le);rewrite<-(n2w_w2n level)at 1.
change(YrH s(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(Ydkc s _ lo live kinds key klen(w2n level)HpL Ks Le). }
pose proof(Ydkf start callee z h hp out sec live kinds _ _ vp vn v lo M B AtL Pc V H1 H2 H3 H4 Pac Ksc Call)as Pz.
destruct(YdkL start callee z h hp out sec live kinds _ _ vp vn v M B AtL Pc V H1 H2 H3 H4 Call)as(-> &_&_&Pool').
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pool')))))))hp(or_intror eq_refl))as Fit.
exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Ygy kinds hp leaf_block),hp.
split;[exact Pool'|split;[exact Pz|split;[lia|split;[intros n[I| ->];[now left|right;lia]|split]]]].
- intros n I;split;[now left|unfold Ygy;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YkQ(kinds hp));lia|reflexivity]].
- split;[apply YaS|split;[right;right;reflexivity|split;[right;lia|split]]].
+intros k w Kk W;apply Yat;[destruct Kk as[->| ->];discriminate|exact W].
+left;apply Yat;[discriminate|exact Go].
Qed.
Ltac hw:=unfold Ya;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;repeat(destruct(decide _);try congruence).
  Theorem YdmW {F}(s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:Y7d s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=branch_block ->Ya s(strlit "go")(n2w 0) ->evaluate(YdmK,s)=(None,t) ->YdmU s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Go Run.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Yc6]in NF;pose proof(w2n_lt hp)as HpL.
unfold YdmK in Run;destruct(Ya5 _ _ _ _ Run)as(u&W1&Rest);destruct(Ya5 _ _ _ _ Rest)as(u2&W2&A3).
destruct(header_store s u(strlit "node")node 160(lv "vptr")vp N Vp W1)as(Lu&Gu&S1).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact N).
assert(Vu:Ya u(strlit "vlen")vn)by(unfold Ya;rewrite Lu;exact Vn).
destruct(header_store u u2(strlit "node")node 168(lv "vlen")vn Nu Vu W2)as(Lu2&Gu2&S2).
destruct(Yc5 _ _ _ _ A3)as(rv&Rv& ->).
assert(Nu2:Ya u2(strlit "node")node)by(unfold Ya;rewrite Lu2;exact Nu).
cbn[eval lv]in Rv;rewrite Nu2 in Rv;injection Rv as<-.
destruct(evaluate_invariants _ _ _ _ W1)as(D1&_&B1&_);destruct(evaluate_invariants _ _ _ _ W2)as(D2&_&B2&_).
assert(MemT:forall a,memory u2 a=if decide(a=(node+n2w 168)%w)then panSem.Word vn else if decide(a=(node+n2w 160)%w)then panSem.Word vp else memory s a)by(intros a;rewrite S2,S1;reflexivity).
exists hp,live,kinds,node.
split.
- change(YnO u2 h hp out sec live kinds).
apply(YdkN s u2 h hp out sec live kinds Pool(eq_trans Gu2 Gu)).
+exact(YdkH h hp kinds live node vp vn(memory s)(memory u2)Blocks In Kn Mem V MemT).
+rewrite MemT;destruct(decide _)as[E|_];[exfalso;exact(YdkB h hp node kinds live 168 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[Yc6];lia)E)|].
destruct(decide _)as[E|_];[exfalso;exact(YdkB h hp node kinds live 160 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[Yc6];lia)E)|reflexivity].
- split;[change(YhG u2(w2n hp)lo live kinds);apply(Ydki s u2 hp node lo live kinds[160;168]Blocks In); [intros o[<-|[<-|[]]];rewrite Kn;split;[cbn[Yc6];lia|intros[E|E];discriminate E|cbn[Yc6];lia|intros[E|E];discriminate E] |rewrite D2;exact D1|rewrite B2;exact B1|intros a Ch;rewrite MemT in Ch;destruct(decide _)as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|];destruct(decide _)as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction] |exact Paths]|].
split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[apply YaS|split;[right;exact In|split;[now left|split]]]]]].
+intros k w Kk W;apply Yat;[destruct Kk as[->| ->];discriminate|unfold Ya;rewrite Lu2,Lu;exact W].
+left;apply Yat;[discriminate|unfold Ya;rewrite Lu2,Lu;exact Go].
Qed.
Ltac hws H:=unfold Ya in*;cbn[set_var set_locals locals]in*;rewrite ?FLOOKUP_UPDATE;repeat(destruct(decide _));try congruence;exact H.
  Theorem YdmX {F}(s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:Y7d s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=branch_block ->level<>klen ->Ya s(strlit "go")(n2w 0) ->evaluate(YdmL,s)=(None,t) ->YdmU s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Ne Go Run.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
pose proof(w2n_lt hp)as HpL.
assert(Lt:w2n level<w2n klen).
{ destruct(N.eq_dec(w2n level)(w2n klen))as[E|E];[exfalso;apply Ne;rewrite<-(n2w_w2n level),<-(n2w_w2n klen),E;reflexivity|lia]. }
assert(Z1:(klen-level)%w<>n2w 0).
{ intro E0;rewrite(Ydlr klen level Le)in E0;apply(f_equal w2n)in E0.
rewrite w2n_n2w,N.mod_small in E0 by(pose proof(w2n_lt klen);lia);change(w2n(n2w 0:word 64))with 0 in E0;lia. }
destruct(Ydlc s key klen level(w2n hp)HpL(proj1 Ks)Le Z1)as(i&I&_&Byte).
unfold YdmL,key_at,lv in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(vi&u&Vi&Body& ->).
rewrite(Ydm0 s _ _ key level K Lv),Byte in Vi;injection Vi as<-.
set(s1:=set_var(strlit "idx")(ValWord(n2w i))s)in Body.
destruct(Ya5 _ _ _ _ Body)as(u1&A1&B1);destruct(Yc5 _ _ _ _ A1)as(v1&E1& ->).
assert(N1:Ya s1(strlit "node")node)by(unfold s1;apply Yat;[discriminate|exact N]).
cbn[eval]in E1;rewrite N1 in E1;injection E1 as<-.
set(s2:=set_var(strlit "r")(ValWord node)s1)in B1.
destruct(Ya5 _ _ _ _ B1)as(u2&A2&B2);destruct(Yc5 _ _ _ _ A2)as(v2&E2& ->).
assert(N2:Ya s2(strlit "node")node)by(unfold s2;apply Yat;[discriminate|exact N1]).
assert(I2:eval s2(Var Local(strlit "idx"))=Some(ValWord(n2w i)))by(cbn[eval];unfold s2,s1;change(Ya(set_var(strlit "r")(ValWord node)(set_var(strlit "idx")(ValWord(n2w i))s))(strlit "idx")(n2w i));apply Yat;[discriminate|apply YaS]).
pose proof(Ydly s2 _ _ node i N2 I2)as Ad2.
destruct(Y0j s2 _ _ v2 Ad2 E2)as(nn& -> &Mn).
set(s3:=set_var(strlit "next_node")(ValWord nn)s2)in B2.
destruct(Ya5 _ _ _ _ B2)as(u3&A3&B3);destruct(Yc5 _ _ _ _ A3)as(v3&E3& ->).
assert(N3:Ya s3(strlit "node")node)by(unfold s3;apply Yat;[discriminate|exact N2]).
assert(I3:eval s3(Var Local(strlit "idx"))=Some(ValWord(n2w i)))by(cbn[eval];unfold s3;change(Ya(set_var(strlit "next_node")(ValWord nn)s2)(strlit "idx")(n2w i));apply Yat;[discriminate|exact I2]).
rewrite(Ydly s3 _ _ node i N3 I3)in E3;injection E3 as<-.
set(s4:=set_var(strlit "next_slot")(ValWord(slot_address node i))s3)in B3.
destruct(Ya5 _ _ _ _ B3)as(u4&A4&A5);destruct(Yc5 _ _ _ _ A4)as(v4&E4& ->).
assert(L4:Ya s4(strlit "level")level)by(unfold s4,s3,s2,s1;apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|exact Lv]]]]).
cbn[eval extra.OPT_MMAP]in E4;rewrite L4 in E4;cbn in E4;rewrite(proj1 WORD_ADD_0)in E4;injection E4 as<-.
destruct(Yc5 _ _ _ _ A5)as(v5&E5& ->);cbn[eval]in E5;injection E5 as<-.
assert(Step:w2n(level+n2w 1)%w=w2n level+1)by(rewrite word_add_n2w_w2n_l||(apply Yq;pose proof(w2n_lt klen);lia)).
destruct Mem as((Graph&_&_&Edges&_) &_).
destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YET]in Ed;specialize(Ed i I).
pose proof(Edges node In)as En;rewrite Kn in En;specialize(En i I).
unfold Ylm in Ed,En;change(memory s2(slot_address node i)=panSem.Word nn)in Mn;change(memory s(slot_address node i)=panSem.Word nn)in Mn;rewrite Mn in Ed,En;cbn[theWord]in Ed,En.
subst s1 s2 s3 s4.
exists hp,live,kinds,node.
split;[exact Pool|split;[exact Paths|split;[lia|split;[intros n I0;now left|split;[intros n I0;auto|]]]]].
split;[apply YcJ;[discriminate|hws N]|split;[right;exact In|split;[now left|split]]].
- intros k w Kk W;apply YcJ;[destruct Kk as[->| ->];discriminate|];destruct Kk as[->| ->];hws W.
- right;split;[apply YcJ;[discriminate|apply YaS]|].
exists nn,(slot_address node i),(level+n2w 1)%w.
split;[apply YcJ;[discriminate|hws N]|split;[apply YcJ;[discriminate|hws N]|split;[apply YcJ;[discriminate|hws N]|]]].
split;[reflexivity|split;[|split;[lia|split;[exact Ks|split;[exact V|]]]]].
+split;[exact In|split;[right;split;[exact Kn|exists i;auto]|split;[exact Mn|split;[exact Ed|exact En]]]].
+intros k w Kk W;apply YcJ;[destruct Kk as[->|[->|[->| ->]]];discriminate|];destruct Kk as[->|[->|[->| ->]]];hws W.
Qed.
  Theorem YdmY {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YdmJ s ->aligned 3 hp ->Y7d s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=extension_block ->Ya s(strlit "go")(n2w 0) ->evaluate(YdmJ,s)=(None,t) ->YdmU s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros M B At HAl(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YdkX s(w2n hp)lo live kinds node Paths In ltac:(right;exact Kn))as(seg&sl&K32&K40&KsE).
destruct(memory s(node+n2w 48)%w)as[child]eqn:K48.
pose proof Mem as((Graph&_&_&Edges&_) &_).
assert(Lc:YfX live child)by(destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YET]in Ed;rewrite K48 in Ed;exact Ed).
assert(Cn:child<>node)by(pose proof(Edges node In)as En;rewrite Kn in En;rewrite K48 in En;exact En).
unfold YdmJ in Run,At.
destruct(Yd3 _ _ _ _ _ _ Run)as(v1&u1&A1&R1& ->).
pose proof(YxK s node 32 seg v1 N K32 A1)as ->.
set(a1:=set_var(strlit "seg")(ValWord seg)s)in*.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ A1 eq_refl))as At1.
assert(N1:Ya a1(strlit "node")node)by(unfold a1;apply Yat;[discriminate|exact N]).
destruct(Yd3 _ _ _ _ _ _ R1)as(v2&u2&A2&R2& ->).
pose proof(YxK a1 node 40 sl v2 N1 K40 A2)as ->.
set(a2:=set_var(strlit "sl")(ValWord sl)a1)in*.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ a1 _ A2 eq_refl))as At2.
assert(W2:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->Ya s k w ->Ya a2 k w)by(intros k w X Y W;unfold a2,a1;apply Yat;[congruence|apply Yat;[congruence|exact W]]).
pose proof(YHU _ _ _ _ _ _ _ R2)as Ck.
destruct(Yhn _ _ _ _ _ _ _ R2)as(vs&b&ls&sh&pv&z&u3&Args&Look&Cpl&Rest& ->).
assert(Seg2:Ya a2(strlit "seg")seg)by(unfold a2;apply Yat;[discriminate|apply YaS]).
assert(Sl2:Ya a2(strlit "sl")sl)by apply YaS.
assert(K2:Ya a2(strlit "key")key)by(apply W2;[discriminate..|exact K]).
assert(Lv2:Ya a2(strlit "level")level)by(apply W2;[discriminate..|exact Lv]).
assert(Kl2:Ya a2(strlit "klen")klen)by(apply W2;[discriminate..|exact Kl]).
assert(Lk:lookup_code Yi(strlit "common_prefix_length")vs=Some(b,(ls,sh)))by(rewrite<-C;exact Look).
pose proof(YPG(strlit "common_prefix_length")eq_refl vs b ls sh Lk(set_locals ls(dec_clock a2))z _ C Cpl)as Obs.
assert(Enter:QJ.entry_call a2(strlit "common_prefix_length")[lv "seg";lv "sl";key_at;key_rest]b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite Seg2,Sl2,K2,Lv2,Kl2 in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;change(code a2)with(code s)in Look;rewrite C,Qa6H.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cpl with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")sl/\Ya en(strlit "bl")(klen-level)%w)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb1O en z sl(klen-level)%w pv C(proj1 Al)(proj2 Al)Cpl)as(pl& -> &B1&B2).
rewrite(Ydlr klen level Le),w2n_n2w,N.mod_small in B2 by(pose proof(w2n_lt klen);lia).
lazymatch type of Rest with evaluate(_,?st)=_=>set(a3:=st)in*end.
assert(Mem3:memory a3=memory s)by exact(f_equal fst Obs).
assert(G3:globals a3=globals s)by exact(f_equal snd Obs).
destruct(evaluate_invariants _ _ _ _ Cpl)as(D3&_&Be3&_).
assert(W3:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "pl" ->Ya s k w ->Ya a3 k w).
{ intros k w X Y Z W;unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact(W2 k w X Y W)]. }
assert(Pl3:Ya a3(strlit "pl")pl)by apply YaS.
assert(Sl3:Ya a3(strlit "sl")sl)by(unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Sl2]).
assert(G:eval a3(Cmp asm.Equal(lv "pl")(lv "sl"))=Some(ValWord(if bool_decide(pl=sl)then n2w 1 else n2w 0)))by(cbn[eval lv];rewrite Pl3,Sl3;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At2(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Cpl eq_refl eq_refl))as At3.
pose proof(reached_child _ _ _ _ _ _ At3(branch_run _ _ _ a3 _ G))as AtB.
assert(Kp:Ya a3(strlit "key")key)by(apply W3;[discriminate..|exact K]).
assert(Klp:Ya a3(strlit "klen")klen)by(apply W3;[discriminate..|exact Kl]).
assert(Lvp:Ya a3(strlit "level")level)by(apply W3;[discriminate..|exact Lv]).
assert(Np:Ya a3(strlit "node")node)by(apply W3;[discriminate..|exact N]).
assert(Vpp:Ya a3(strlit "vptr")vp)by(apply W3;[discriminate..|exact Vp]).
assert(Vnp:Ya a3(strlit "vlen")vn)by(apply W3;[discriminate..|exact Vn]).
assert(Gop:Ya a3(strlit "go")(n2w 0))by(apply W3;[discriminate..|exact Go]).
assert(Segp:Ya a3(strlit "seg")seg)by(unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Seg2]).
assert(Pool3:YnO a3 h hp out sec live kinds)by exact(Ydld s a3 h hp out sec live kinds Mem3 G3 Pool).
assert(Paths3:YhG a3(w2n hp)lo live kinds)by exact(Ydlp s a3 _ _ _ _ Mem3 D3 Be3 Paths).
assert(Ks3:YrH a3(w2n hp)lo live kinds key klen)by exact(Ydlq s a3 _ _ _ _ _ _ Mem3 D3 Be3 Ks).
assert(KeepT:forall u k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen" \/k=strlit "go") ->Ya u k w ->Ya(YcX s(YcX a1(YcX a2 u(strlit "pl"))(strlit "sl"))(strlit "seg"))k w).
{ intros u k w Kk W;apply YcJ;[destruct Kk as[->|[->|[->|[->|[->|[->| ->]]]]]];discriminate|].
apply YcJ;[destruct Kk as[->|[->|[->|[->|[->|[->| ->]]]]]];discriminate|].
apply YcJ;[destruct Kk as[->|[->|[->|[->|[->|[->| ->]]]]]];discriminate|exact W]. }
assert(KeepS:forall k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen" \/k=strlit "go") ->Ya s k w ->Ya a3 k w).
{ intros k w Kk W;apply W3;[destruct Kk as[->|[->|[->|[->|[->|[->| ->]]]]]];discriminate..|exact W]. }
destruct(bool_decide(pl=sl))eqn:Eq.
-   apply(proj1(bool_decide_spec _))in Eq;subst pl.
rewrite Yrw in Rest by exact G.
unfold YdmH in Rest.
destruct(Ya5 _ _ _ _ Rest)as(b1&X1&Y1);destruct(Yc5 _ _ _ _ X1)as(r1&E1& ->).
cbn[eval lv]in E1;rewrite Np in E1;injection E1 as<-.
set(b1:=set_var(strlit "r")(ValWord node)a3)in Y1.
destruct(Ya5 _ _ _ _ Y1)as(b2&X2&Y2);destruct(Yc5 _ _ _ _ X2)as(r2&E2& ->).
assert(Nb1:Ya b1(strlit "node")node)by(unfold b1;apply Yat;[discriminate|exact Np]).
pose proof(Ybj _ _ _(n2w 48)Nb1)as A48;unfold increment in A48.
destruct(Y0j b1 _ _ r2 A48 E2)as(cw& -> &Mw).
change(memory a3(node+n2w 48)%w=panSem.Word cw)in Mw;rewrite Mem3,K48 in Mw;injection Mw as<-.
set(b2:=set_var(strlit "next_node")(ValWord child)b1)in Y2.
destruct(Ya5 _ _ _ _ Y2)as(b3&X3&Y3);destruct(Yc5 _ _ _ _ X3)as(r3&E3& ->).
assert(Nb2:Ya b2(strlit "node")node)by(unfold b2;apply Yat;[discriminate|exact Nb1]).
assert(A3:eval b2(Op asm.Add[lv "node";panLang.Const(n2w 48)])=Some(ValWord(node+n2w 48)%w))by(unfold Ya in Nb2;cbn[eval extra.OPT_MMAP lv];rewrite Nb2;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite A3 in E3;injection E3 as<-.
set(b3:=set_var(strlit "next_slot")(ValWord(node+n2w 48)%w)b2)in Y3.
destruct(Ya5 _ _ _ _ Y3)as(b4&X4&X5);destruct(Yc5 _ _ _ _ X4)as(r4&E4& ->).
assert(Lb3:Ya b3(strlit "level")level)by(unfold b3,b2,b1;apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|exact Lvp]]]).
assert(Pb3:Ya b3(strlit "pl")sl)by(unfold b3,b2,b1;apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|exact Pl3]]]).
cbn[eval extra.OPT_MMAP lv]in E4;rewrite Lb3,Pb3 in E4;cbn in E4;rewrite(proj1 WORD_ADD_0)in E4;injection E4 as<-.
destruct(Yc5 _ _ _ _ X5)as(r5&E5& ->);cbn[eval]in E5;injection E5 as<-.
assert(Sum:w2n(level+sl)%w=w2n level+w2n sl).
{ rewrite<-(n2w_w2n sl)at 1;apply Yq;pose proof(w2n_lt klen);lia. }
subst b1 b2 b3.
exists hp,live,kinds,node.
split;[exact Pool3|split;[exact Paths3|split;[lia|split;[intros n I0;now left|split;[intros n I0;auto|]]]]].
assert(Lv3:forall k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen") ->Ya s k w ->Ya(set_var(strlit "go")(ValWord(n2w 1))(set_var(strlit "next_level")(ValWord(level+sl)%w)(set_var(strlit "next_slot")(ValWord(node+n2w 48)%w) (set_var(strlit "next_node")(ValWord child)(set_var(strlit "r")(ValWord node)a3)))))k w).
{ intros k w Kk W;pose proof(KeepS k w ltac:(destruct Kk as[->|[->|[->|[->|[->| ->]]]]];auto 8)W)as X.
apply Yat;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|].
apply Yat;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|].
apply Yat;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|].
apply Yat;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|].
apply Yat;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|exact X]. }
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|hws Np]]]|].
split;[right;exact In|split;[now left|split]].
+intros k w Kk W;apply KeepT;[destruct Kk as[->| ->];auto 8|apply Lv3;[destruct Kk as[->| ->];auto 8|exact W]].
+right;split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|apply YaS]]]|].
exists child,(node+n2w 48)%w,(level+sl)%w.
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|hws Np]]]|].
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|hws Np]]]|].
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|hws Np]]]|].
split;[reflexivity|split].
*split;[exact In|split;[left;split;[exact Kn|reflexivity]|split;[change(memory a3(node+n2w 48)%w=panSem.Word child);rewrite Mem3;exact K48|split;[exact Lc|exact Cn]]]].
*split;[rewrite Sum;lia|split;[exact(Ydlq a3 _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Ks3)|split;[exact V|]]].
intros k w Kk W;apply KeepT;[destruct Kk as[->|[->|[->| ->]]];auto 8|apply Lv3;[destruct Kk as[->|[->|[->| ->]]];auto 8|exact W]].
-   assert(Ne:pl<>sl)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
rewrite Ynk in Rest by exact G.
unfold YdmI in Rest.
assert(LtS:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[E0|E0];[exfalso;apply Ne;rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),E0;reflexivity|lia]).
pose proof(YHU _ _ _ _ _ _ _ Rest)as Ck2.
destruct(Yhn _ _ _ _ _ _ _ Rest)as(vs2&b2&ls2&sh2&bv&z5&u5&Args2&Look2&Split&Cont& ->).
assert(Enter2:QJ.entry_call a3(strlit "_split_extension")[lv "node";key_at;key_rest;lv "vptr";lv "vlen";lv "pl"]b2 ls2 sh2)by(exists vs2;split;[exact Args2|split;[exact Look2|exact Ck2]]).
pose proof(reached_child _ _ _ _ _ _ AtB(bound_run _ _ _ _ _ _ _ _ _ Enter2))as AtS.
assert(D2:FLOOKUP Yi(strlit "_split_extension")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One);(strlit "pl",One)],(Yh guestFn__split_extension,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args2;rewrite Np,Kp,Lvp,Klp,Vpp,Vnp,Pl3 in Args2;cbn in Args2;rewrite !(proj1 WORD_ADD_0)in Args2;injection Args2 as<-.
unfold lookup_code in Look2;change(code a3)with(code z)in Look2.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C),D2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Split with evaluate(_,?st)=_=>set(c:=st)in*end.
assert(Hc:Ya c(strlit "node")node/\Ya c(strlit "rk")(key+level)%w/\Ya c(strlit "rl")(klen-level)%w/\ Ya c(strlit "vptr")vp/\Ya c(strlit "vlen")vn/\Ya c(strlit "pl")pl).
{ unfold c,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(Hn&Hrk&Hrl&Hvp&Hvn&Hpl).
assert(Pc:YnO c h hp out sec live kinds)by exact Pool3.
assert(Pac:YhG c(w2n hp)lo live kinds)by exact Paths3.
assert(Ksc:YrH c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(Ydlr klen level Le);rewrite<-(n2w_w2n level)at 1.
change(YrH a3(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(Ydkc a3 _ lo live kinds key klen(w2n level)HpL Ks3 Le). }
assert(LeR:w2n pl<=w2n(klen-level)%w)by(rewrite(Ydlr klen level Le),w2n_n2w,N.mod_small by(pose proof(w2n_lt klen);lia);lia).
assert(Lsl:forall key' len',memory c(node+n2w 32)%w=panSem.Word key' ->memory c(node+n2w 40)%w=panSem.Word len' ->w2n pl<w2n len').
{ intros key' len' _ L40;change(memory a3(node+n2w 40)%w=panSem.Word len')in L40;rewrite Mem3,K40 in L40;injection L40 as<-;exact LtS. }
destruct(YdmB start c z5 h hp out sec live kinds node(key+level)%w(klen-level)%w pl vp vn bv lo M B AtS Pc HAl In Kn V Hn Hrk Hrl Hpl Hvp Hvn Pac Ksc LeR Lsl Split)as(-> & (hp1&more&ks&P1&Rh1&G1&Up1&Old1&Q1) &Dz5&Bz5&Fz5).
assert(Dm5:memaddrs z5=memaddrs s)by(rewrite Dz5;exact D3).
assert(Be5:be z5=be s)by(rewrite Bz5;exact Be3).
assert(Mm5:forall a,w2n a<w2n hp ->memory z5 a=memory s a)by(intros a A0;rewrite Fz5 by exact A0;change(memory a3 a=memory s a);rewrite Mem3;reflexivity).
set(e:=set_var(strlit "br")(ValWord hp)(set_locals(locals a3)z5))in Cont.
assert(We:forall k w,k<>strlit "br" ->Ya a3 k w ->Ya e k w)by(intros k w X W;unfold e;apply Yat;[congruence|exact W]).
assert(Br5:Ya e(strlit "br")hp)by apply YaS.
assert(Pe1:YnO e h hp1 out sec more ks)by exact P1.
assert(Qe1:YhG e(w2n hp1)lo more ks)by exact Q1.
assert(KeepE:forall u k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "go") ->Ya u k w ->Ya(YcX s(YcX a1(YcX a2(YcX a3 u(strlit "br"))(strlit "pl"))(strlit "sl"))(strlit "seg"))k w).
{ intros u k w Kk W;apply KeepT;[destruct Kk as[->|[->| ->]];auto 8|apply YcJ;[destruct Kk as[->|[->| ->]];discriminate|exact W]]. }
assert(KeepA:forall k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "go") ->Ya s k w ->Ya e k w).
{ intros k w Kk W;apply We;[destruct Kk as[->|[->| ->]];discriminate|apply KeepS;[destruct Kk as[->|[->| ->]];auto 8|exact W]]. }
assert(PlE:Ya e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
assert(GE:exists w0,eval e(Cmp asm.Lower(panLang.Const(n2w 0))(lv "pl"))=Some(ValWord w0))by(eexists;cbn[eval lv];unfold Ya in PlE;rewrite PlE;reflexivity).
destruct(Ydm9 e _ _ _ u5 GE Cont)as(gw&Gw&Rb).
pose proof(reached_child _ _ _ _ _ _ AtB(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter2 Split eq_refl eq_refl))as AtC.
pose proof(reached_child _ _ _ _ _ _ AtC(branch_run _ _ _ e _ Gw))as AtW.
destruct(negb(bool_decide(gw=n2w 0))).
+destruct(YqI _ _ _ _ _ Rb)as(vs3&pc3&ls3&rt3&v3&z6&Args3&Look3&Call3& ->).
assert(Ck3:clock e<>0).
{ intro Z0;unfold YdmE in Rb;rewrite evaluate_eqn in Rb;cbn[evaluate_body]in Rb;rewrite Args3,Look3,Z0 in Rb;discriminate Rb. }
assert(Enter3:QJ.entry_call e(strlit "node_new_ext")_ pc3 ls3 rt3)by(exists vs3;split;[exact Args3|split;[exact Look3|exact Ck3]]).
pose proof(reached_child _ _ _ _ _ _ AtW(called_run _ _ _ _ _ _ _ Enter3))as AtX.
assert(D3x:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
assert(Se:Ya e(strlit "seg")seg)by(apply We;[discriminate|exact Segp]).
assert(Pe:Ya e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
cbn[extra.OPT_MMAP eval lv]in Args3;rewrite Se,Pe,Br5 in Args3;injection Args3 as<-.
unfold lookup_code in Look3;change(code e)with(code z5)in Look3.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Split)(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C)),D3x in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in*end.
assert(Hx:Ya c3(strlit "nib")seg/\Ya c3(strlit "nlen")pl/\Ya c3(strlit "child")hp).
{ unfold c3,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hx as(X1&X2&X3).
assert(Pc3:YnO c3 h hp1 out sec more ks)by exact P1.
assert(Qc3:YhG c3(w2n hp1)lo more ks)by exact Q1.
assert(Kc3:YrH c3(w2n hp1)lo more ks seg pl).
{ change(YrH z5(w2n hp1)lo more ks seg pl).
apply(Ydka s z5 hp hp1 lo live kinds more ks seg pl HAl G1 Dm5 Be5); [intros a A0;apply Mm5;lia|exact Up1|intros n I0;exact(proj2(Old1 n I0))|exact(Ydkd s _ lo live kinds seg sl pl KsE B1)]. }
pose proof(Ydkh start c3 z6 h hp1 out sec more ks seg pl hp v3 lo M B AtX Pc3 Rh1 X1 X2 X3 Qc3 Kc3 Call3)as PZ.
destruct(YdkT start c3 z6 h hp1 out sec more ks seg pl hp v3 M B AtX Pc3 Rh1 X1 X2 X3 Call3)as(-> &_&_&Pool').
pose proof P1 as(_&_&_&_&_&_&Blocks1&_).
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pool')))))))hp1(or_intror eq_refl))as Fit.
exists(Yac hp1(n2w 56)),(fun x=>more x \/x=hp1),(Ygy ks hp1 extension_block),hp1.
split;[exact Pool'|split;[exact PZ|split;[lia|split]]].
*intros n[I0| ->];[destruct(Up1 n I0)as[J|U];[now left|right;lia]|right;lia].
*split.
-- intros n I0;destruct(Old1 n I0)as(J&K1);split;[now left|].
unfold Ygy;destruct(decide(n=hp1))as[->|];[pose proof(proj1 Blocks1 hp1 J);pose proof(YkQ(ks hp1));lia|exact K1].
-- split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|apply YaS]]]]|split;[right;right;reflexivity|split;[right;lia|split]]].
++intros k w Kk W;apply KeepE;[destruct Kk as[->| ->];auto|apply Yat;[destruct Kk as[->| ->];discriminate|exact(KeepA k w ltac:(destruct Kk as[->| ->];auto)W)]].
++left;apply KeepE;[auto|apply Yat;[discriminate|exact(KeepA(strlit "go")_(or_intror(or_intror eq_refl))Go)]].
+destruct(Yc5 _ _ _ _ Rb)as(rv&Rv& ->).
cbn[eval lv]in Rv;rewrite Br5 in Rv;injection Rv as<-.
exists hp1,more,ks,hp.
split;[exact Pe1|split;[exact Qe1|split;[exact G1|split;[exact Up1|split;[intros n I0;exact(Old1 n I0)|]]]]].
split;[apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|apply YcJ;[discriminate|apply YaS]]]]|split;[exact Rh1|split;[right;lia|split]]].
*intros k w Kk W;apply KeepE;[destruct Kk as[->| ->];auto|apply Yat;[destruct Kk as[->| ->];discriminate|exact(KeepA k w ltac:(destruct Kk as[->| ->];auto)W)]].
*left;apply KeepE;[auto|apply Yat;[discriminate|exact(KeepA(strlit "go")_(or_intror(or_intror eq_refl))Go)]].
Qed.
Lemma YdmZ {F}(s s2 t:state 64 F)h hp out sec live kinds lo key klen level vp vn node: (forall k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen") ->Ya s k w ->Ya s2 k w) ->YdmU s2 t h hp out sec live kinds lo key klen level vp vn node ->YdmU s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros W(hp' &more&ks&r&P&Q&G&U&O&R&L&Fr&Kp&Ch);exists hp',more,ks,r.
do 8(split;[assumption|]).
split;[intros k w Kk X;apply Kp;[exact Kk|apply W;[destruct Kk as[->| ->];auto 8|exact X]]|].
destruct Ch as[Z|(Go&nn&ns&nl&A1&A2&A3&A4&A5&A6&A7&A8&A9)];[now left|right].
split;[exact Go|exists nn,ns,nl;do 8(split;[assumption|])].
intros k w Kk X;apply A9;[exact Kk|apply W;[destruct Kk as[->|[->|[->| ->]]];auto 8|exact X]].
Qed.
  Theorem Ydma {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YdmG s ->aligned 3 hp ->Y7d s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=leaf_block ->Ya s(strlit "go")(n2w 0) ->evaluate(YdmG,s)=(None,t) ->YdmU s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros M B At HAl(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(YqI _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&Args&Look&Call& ->).
assert(Ck:clock s<>0).
{ intro Z;unfold YdmG,YdmE in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "_insert_into_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite N,K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as<-.
pose proof(YN _ _(proj1 M)_ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
assert(Hc:Ya c(strlit "node")node/\Ya c(strlit "rk")(key+level)%w/\Ya c(strlit "rl")(klen-level)%w/\ Ya c(strlit "vptr")vp/\Ya c(strlit "vlen")vn).
{ unfold c,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1&H2&H3&H4&H5).
assert(Sc:Ydk9 c h vp vn hp out sec live kinds)by(apply(proj2(YdkJ c h vp vn hp out sec live kinds));exact(conj Pool V)).
assert(Pac:YhG c(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:YrH c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(Ydlr klen level Le);rewrite<-(n2w_w2n level)at 1.
change(YrH s(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(Ydkc s _ lo live kinds key klen(w2n level)HpL Ks Le). }
destruct(Ydlx start c z h hp out sec live kinds node(key+level)%w(klen-level)%w vp vn v lo M B AtL Sc In Kn HAl Pac Ksc H1 H2 H3 H4 H5 Call)as(r& -> &Fr& (hp' &more&ks&P&R&G&Up&Old&Q)).
exists hp',more,ks,r.
split;[exact P|split;[exact Q|split;[exact G|split;[exact Up|split;[exact Old|]]]]].
split;[apply YaS|split;[exact R|split;[exact Fr|split]]].
- intros k w Kk W;apply Yat;[destruct Kk as[->| ->];discriminate|exact W].
- left;apply Yat;[discriminate|exact Go].
Qed.
  Lemma Ydmb {F}(s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:code s=Yi ->Y7d s h hp out sec live kinds lo key klen level vp vn node ->live node ->evaluate(Y0c,s)=(None,t) ->Y7d t h hp out sec live kinds lo key klen level vp vn node/\locals t=locals s.
Proof.
intros C(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&Lc)In Run.
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(w2n_lt hp)as HpL;pose proof(proj1 Blocks node In)as NF;pose proof(YkQ(kinds node)).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
destruct(Ybiw s t node C N Run)as(G&W).
assert(Loc:locals t=locals s).
{ destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&u&_&_&_&_& ->);reflexivity. }
assert(St:Ydk9 t h vp vn hp out sec live kinds).
{ apply(YdkC s t h vp vn hp out sec live kinds node C);[apply(proj2(YdkJ _ _ _ _ _ _ _ _ _));exact(conj Pool V)|exact In|exact N|exact Run]. }
destruct(proj1(YdkJ _ _ _ _ _ _ _ _ _)St)as(Pt&Vt).
assert(Wo:forall a,memory t a<>memory s a ->exists o,List.In o[8;16;24] /\a=(node+n2w o)%w).
{ intros a Ch;rewrite W in Ch;destruct(decide _)as[I|_];[|contradiction].
destruct I as[<-|[<-|[<-|[]]]];[exists 8|exists 16|exists 24];(split;[cbn;tauto|reflexivity]). }
assert(Ex:forall a,memory t a<>memory s a ->YxJ live kinds a \/w2n hp<=w2n a).
{ intros a Ch;left;destruct(Wo a Ch)as(o&Io& ->);exists node;split;[exact In|].
destruct Io as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia. }
split;[|exact Loc].
split;[exact Pt|split;[|split;[exact Vt|split;[exact(YdkY s t _ _ _ _ _ _ HpL D Be Ex Ks)|split;[exact Le|]]]]].
- apply(Ydki s t hp node lo live kinds[8;16;24]Blocks In);[|exact D|exact Be|exact Wo|exact Paths].
intros o Io;split;[destruct Io as[<-|[<-|[<-|[]]]];lia|intros _;destruct Io as[<-|[<-|[<-|[]]]];split;discriminate].
- unfold Ya in*;rewrite Loc;tauto.
Qed.
Lemma Ydmc {F}(s2 u s0:state 64 F)k h hp out sec live kinds lo key klen level vp vn node:k<>strlit "r" ->k<>strlit "go" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->k<>strlit "slot" ->k<>strlit "result" ->k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "vptr" ->k<>strlit "vlen" ->YdmU s2 u h hp out sec live kinds lo key klen level vp vn node ->YdmU s2(YcX s0 u k)h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11(hp' &more&ks&r&P&Q&G&U&O&R&L&Fr&Kp&Ch);exists hp',more,ks,r.
split;[exact P|split;[exact Q|split;[exact G|split;[exact U|split;[exact O|]]]]].
split;[apply YcJ;[congruence|exact R]|split;[exact L|split;[exact Fr|split]]].
- intros k0 w Kk W;apply YcJ;[destruct Kk as[->| ->];congruence|exact(Kp k0 w Kk W)].
- destruct Ch as[Z|(Go&nn&ns&nl&A1&A2&A3&A4&A5&A6&A7&A8&A9)];[left;apply YcJ;[congruence|exact Z]|right].
split;[apply YcJ;[congruence|exact Go]|exists nn,ns,nl].
split;[apply YcJ;[congruence|exact A1]|split;[apply YcJ;[congruence|exact A2]|split;[apply YcJ;[congruence|exact A3]|]]].
split;[exact A4|split;[exact A5|split;[exact A6|split;[exact A7|split;[exact A8|]]]]].
intros k0 w Kk W;apply YcJ;[destruct Kk as[->|[->|[->| ->]]];congruence|exact(A9 k0 w Kk W)].
Qed.
  Theorem Ydmd {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YdmN s ->aligned 3 hp ->Y7d s h hp out sec live kinds lo key klen level vp vn node ->live node ->Ya s(strlit "go")(n2w 0) ->evaluate(YdmN,s)=(None,t) ->YdmU s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros M B At HAl Pre In Go Run.
pose proof Pre as(Pool&_&_&_&_&K&Kl&Lv&Vp&Vn&N&_).
pose proof Pool as(_&_&_&_&_&_&_&_&Mem&_).
pose proof(YN _ _(proj1 M)_ _ At)as C.
unfold YdmN in Run,At.
destruct(Yd3 _ _ _ _ _ _ Run)as(vk&u&Ek&Body& ->).
pose proof(Ybj _ _ _(n2w 0)N)as A0;unfold increment in A0.
destruct(Y0j s _ _ vk A0 Ek)as(tag& -> &Mt).
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=Ynl(kinds node)).
{ destruct Mem as((Graph&_) &_);destruct(Graph node In)as(T&_);rewrite Mt in T;exact T. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ek eq_refl))as At1.
set(s1:=set_var(strlit "k")(ValWord tag)s)in Body.
assert(W1:forall k0 w,k0<>strlit "k" ->Ya s k0 w ->Ya s1 k0 w)by(intros k0 w X W;unfold s1;apply Yat;[congruence|exact W]).
assert(K1:Ya s1(strlit "k")tag)by apply YaS.
destruct(Ya5 _ _ _ _ Body)as(u1&Gd&Rest1).
assert(G0:eval s1(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0)))by(pose proof K1 as K1';unfold Ya in K1';cbn[eval lv];rewrite K1';reflexivity).
assert(NH:kinds node<>hashed_block).
{ intro Hk;rewrite Hk in Tag;cbn in Tag;subst tag.
refine(YdmP(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))[panLang.Const(n2w 2)]s1 u1(n2w 1)C _ _ Gd); [rewrite G0;reflexivity|intro E0;apply(f_equal w2n)in E0;vm_compute in E0;discriminate E0]. }
pose proof(YIy _ _ s1 u1 C Gd)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Gd))as At2.
destruct(Ya5 _ _ _ _ Rest1)as(u2&Inv&Disp).
pose proof(reached_child _ _ _ _ _ _ At2(seq_left_run _ _ _))as AtI.
assert(Pre1:Y7d s1 h hp out sec live kinds lo key klen level vp vn node).
{ destruct Pre as(P1&P2&P3&P4&P5&_&_&_&_&_&_&P12).
split;[exact P1|split;[exact P2|split;[exact P3|split;[exact P4|split;[exact P5|]]]]].
split;[apply W1;[discriminate|exact K]|split;[apply W1;[discriminate|exact Kl]|split;[apply W1;[discriminate|exact Lv]|]]].
split;[apply W1;[discriminate|exact Vp]|split;[apply W1;[discriminate|exact Vn]|split;[apply W1;[discriminate|exact N]|exact P12]]]. }
destruct(Ydmb s1 u2 h hp out sec live kinds lo key klen level vp vn node C Pre1 In Inv)as(Pre2&Loc2).
assert(W2:forall k0 w,Ya s1 k0 w ->Ya u2 k0 w)by(intros k0 w X;unfold Ya;rewrite Loc2;exact X).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Inv))as AtD.
assert(Go2:Ya u2(strlit "go")(n2w 0))by(apply W2,W1;[discriminate|exact Go]).
assert(K2:Ya u2(strlit "k")tag)by(apply W2;exact K1).
apply(YdmZ s u2 _ h hp out sec live kinds lo key klen level vp vn node).
{ intros k0 w Kk X;apply W2,W1;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|exact X]. }
apply Ydmc;try discriminate 1.
assert(G1:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(if bool_decide(tag=n2w 1)then n2w 1 else n2w 0)))by(pose proof K2 as K2';unfold Ya in K2';cbn[eval lv];rewrite K2';reflexivity).
assert(G2:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(tag=n2w 2)then n2w 1 else n2w 0)))by(pose proof K2 as K2';unfold Ya in K2';cbn[eval lv];rewrite K2';reflexivity).
destruct(kinds node)eqn:Kn;[contradiction| | |].
- cbn in Tag;subst tag;rewrite Yrw in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtL.
exact(Ydma start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtL HAl Pre2 In Kn Go2 Disp).
- cbn in Tag;subst tag;rewrite Ynk in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtE1;cbn in AtE1.
rewrite Yrw in Disp by exact G2.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ u2 _ G2))as AtE;cbn in AtE.
exact(YdmY start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtE HAl Pre2 In Kn Go2 Disp).
- cbn in Tag;subst tag;rewrite Ynk in Disp by exact G1.
rewrite Ynk in Disp by exact G2.
pose proof Pre2 as(_&_&_&_&_&_&Kl2&Lv2&_).
assert(GL:eval u2(Cmp asm.Equal(lv "level")(lv "klen"))=Some(ValWord(if bool_decide(level=klen)then n2w 1 else n2w 0)))by(pose proof Kl2 as A;pose proof Lv2 as Bq;unfold Ya in A,Bq;cbn[eval lv];rewrite A,Bq;reflexivity).
unfold YdmM in Disp.
destruct(bool_decide(level=klen))eqn:EL.
+rewrite Yrw in Disp by exact GL.
exact(YdmW u2 u h hp out sec live kinds lo key klen level vp vn node Pre2 In Kn Go2 Disp).
+rewrite Ynk in Disp by exact GL.
assert(NeL:level<>klen)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
exact(YdmX u2 u h hp out sec live kinds lo key klen level vp vn node Pre2 In Kn NeL Go2 Disp).
Qed.
  Theorem Ydme {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YdmO s ->aligned 3 hp ->Y7d s h hp out sec live kinds lo key klen level vp vn node ->Ya s(strlit "go")(n2w 0) ->evaluate(YdmO,s)=(None,t) ->YdmU s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros M B At HAl Pre Go Run.
pose proof Pre as(_&_&_&_&_&_&_&_&_&_&N&Lc).
assert(G0:eval s(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(node=n2w 0)then n2w 1 else n2w 0)))by(pose proof N as N';unfold Ya in N';cbn[eval lv];rewrite N';reflexivity).
unfold YdmO in Run,At.
destruct(bool_decide(node=n2w 0))eqn:E.
- apply(proj1(bool_decide_spec _))in E;subst node.
rewrite Yrw in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtL;cbn in AtL.
exact(YdmV start s t h hp out sec live kinds lo key klen level vp vn M B AtL Pre Go Run).
- rewrite Ynk in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtK;cbn in AtK.
assert(In:live node).
{ destruct Lc as[Z|I];[|exact I].
subst node;exfalso;assert(X:n2w 0=@n2w 64 0)by reflexivity;apply(proj2(bool_decide_spec _))in X;congruence. }
exact(Ydmd start s t h hp out sec live kinds lo key klen level vp vn node M B AtK HAl Pre In Go Run).
Qed.
End Qamh.
Module Qami.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qbg QaC QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ Qr9 QyY Qaa.
Import Parameters.
Import Qr9 QoR QaC QgM.
Import QaX QAT QbX QAr QZs Q84 QaLx.
Import alignment.
Import QAT QZs Qam4 Qaf Qgh Qa7 QZH QgM QyY QAr Qr9 Qam7 QamA Qamf Qamg QU Qalh Qamh QaFj Qea Qns Qjb Qa6F QaZ QaC Qbg QaSw Qd0.
  Definition Ydmf:prog 64:=Dec(strlit "r")One(panLang.Const(n2w 0))(Dec(strlit "next_node")One(panLang.Const(n2w 0)) (Dec(strlit "next_slot")One(panLang.Const(n2w 0))(Dec(strlit "next_level")One(panLang.Const(n2w 0)) (Seq(Assign Local(strlit "go")(panLang.Const(n2w 0)))(Seq YdmO(Seq Y02 Y6w)))))).
Lemma Ydmg:Ydi=Ydmf.
Proof. vm_compute;reflexivity. Qed.
Definition Ydmh(kinds:word 64->trie_block_kind)(parent slot:word 64):= (kinds parent=extension_block/\slot=(parent+n2w 48)%w) \/(kinds parent=branch_block/\exists i,i<16/\slot=slot_address parent i).
  Lemma Ydmi {F}(s t:state 64 F)h hp out sec live kinds slot r:YnO s h hp out sec live kinds ->Ya s(strlit "slot")slot ->Ya s(strlit "r")r -> (slot<>n2w 0 ->exists parent,live parent/\Ydmh kinds parent slot/\r<>parent) ->evaluate(Y02,s)=(None,t) ->forall a,memory t a<>memory s a ->YxJ live kinds a.
Proof.
intros Pool Sl R Parent Run a X.
rewrite(Ybui s t slot r Sl R Run a)in X.
destruct(bool_decide(slot<>n2w 0/\a=slot))eqn:Q;[|exfalso;apply X;reflexivity].
apply(proj1(bool_decide_spec _))in Q as(Nz& ->).
destruct(Parent Nz)as(p&Ip&Pk&_).
pose proof Pool as(_&_&_&_&_&_&Blk&_).
pose proof(proj1 Blk p Ip)as PF;pose proof(w2n_lt hp)as HpL.
change(dimword 64)with 18446744073709551616 in HpL.
exists p;split;[exact Ip|].
destruct Pk as[(Kp& ->)|(Kp&i&I& ->)];rewrite Kp in PF|-*;cbn[Yc6]in PF|-*.
- rewrite YxH by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold slot_address;rewrite YxH by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
  Definition Ydmj {F}(s:state 64 F)h hp out sec live kinds lo(key klen level vp vn node slot res:word 64):=Y7d s h hp out sec live kinds lo key klen level vp vn node/\ Ya s(strlit "slot")slot/\Ya s(strlit "result")res/\YfX live res/\ (slot=n2w 0 \/exists parent,live parent/\Ydmh kinds parent slot/\node<>parent).
Definition Ydmk(hp:word 64)(live:word 64->Prop)(kinds:word 64->trie_block_kind)(hp':word 64)more ks:=w2n hp<=w2n hp' /\(forall n,live n ->more n/\ks n=kinds n) /\(forall n,more n ->live n \/w2n hp<=w2n n).
Definition Ydml {F}(t:state 64 F)h hp out sec live kinds lo:=exists hp' more ks res,YnO t h hp' out sec more ks/\YhG t(w2n hp')lo more ks/\Ydmk hp live kinds hp' more ks/\ Ya t(strlit "result")res/\YfX more res/\Ya t(strlit "go")(n2w 0).
Lemma Ydmm hp live kinds hp1 m1 k1 hp2 m2 k2:Ydmk hp live kinds hp1 m1 k1 ->Ydmk hp1 m1 k1 hp2 m2 k2 ->Ydmk hp live kinds hp2 m2 k2.
Proof.
intros(A1&A2&A3)(B1&B2&B3);split;[lia|split].
- intros n I;destruct(A2 n I)as(Mn&Kn);destruct(B2 n Mn)as(Mn2&Kn2);split;[exact Mn2|congruence].
- intros n I;destruct(B3 n I)as[Mn|Ge];[destruct(A3 n Mn)as[L|Ge2];[now left|right;lia]|right;lia].
Qed.
Lemma Ydmn {F}(t:state 64 F)h hp out sec live kinds lo hp1 m1 k1:Ydmk hp live kinds hp1 m1 k1 ->Ydml t h hp1 out sec m1 k1 lo ->Ydml t h hp out sec live kinds lo.
Proof.
intros Gr(hp2&m2&k2&r2&P&Q&Gr2&R&L&Z);exists hp2,m2,k2,r2.
split;[exact P|split;[exact Q|split;[exact(Ydmm _ _ _ _ _ _ _ _ _ Gr Gr2)|split;[exact R|split;[exact L|exact Z]]]]].
Qed.
  Theorem Ydmo {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node slot res:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydmf s ->Ydmj s h hp out sec live kinds lo key klen level vp vn node slot res ->evaluate(Ydmf,s)=(None,t) ->Ydml t h hp out sec live kinds lo \/ (exists hp' more ks node' slot' level' res',Ydmj t h hp' out sec more ks lo key klen level' vp vn node' slot' res' /\ Ydmk hp live kinds hp' more ks/\Ya t(strlit "go")(n2w 1)).
Proof.
intros M B At(Pre&Sl&Rs&Lr&Cur)Run.
pose proof Pre as(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&Lc).
unfold Ydmf in Run,At.
destruct(Yd3 _ _ _ _ _ _ Run)as(v1&u1&E1&R1& ->).
assert(v1=ValWord(n2w 0))as ->by(cbn in E1;congruence).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1 eq_refl))as At1.
destruct(Yd3 _ _ _ _ _ _ R1)as(v2&u2&E2&R2& ->).
assert(v2=ValWord(n2w 0))as ->by(cbn in E2;congruence).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2 eq_refl))as At2.
destruct(Yd3 _ _ _ _ _ _ R2)as(v3&u3&E3&R3& ->).
assert(v3=ValWord(n2w 0))as ->by(cbn in E3;congruence).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3.
destruct(Yd3 _ _ _ _ _ _ R3)as(v4&u4&E4&R4& ->).
assert(v4=ValWord(n2w 0))as ->by(cbn in E4;congruence).
pose proof(reached_child _ _ _ _ _ _ At3(dec_run _ _ _ _ _ _ E4 eq_refl))as At4.
destruct(Ya5 _ _ _ _ R4)as(s5&Ga&Rest).
pose proof(reached_child _ _ _ _ _ _ At4(seq_right_run _ _ _ _ Ga))as At5.
destruct(QaFk.assigned_value _ _ _ _ Ga)as(vg&Eg& ->).
assert(vg=ValWord(n2w 0))as ->by(cbn in Eg;congruence).
assert(W5:forall k w,k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->k<>strlit "go" ->Ya s k w ->Ya(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0)) (set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))k w).
{ intros k w X1 X2 X3 X4 X5 W.
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]]]. }
assert(Pre5:Y7d(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0)) (set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))h hp out sec live kinds lo key klen level vp vn node).
{ split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact K])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Kl])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Lv])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vp])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vn])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact N])|exact Lc]]]]]]. }
lazymatch type of Pre5 with Y7d ?st _ _ _ _ _ _ _ _ _ _ _ _ _=>set(s5:=st)in*end.
assert(Go5:Ya s5(strlit "go")(n2w 0))by apply YaS.
destruct(Ya5 _ _ _ _ Rest)as(s6&Ch&Tail).
pose proof(reached_child _ _ _ _ _ _ At5(seq_left_run _ _ _))as AtC.
assert(Site:YdmQ YdmO=true)by(vm_compute;reflexivity).
destruct(YdmS start s5 YdmO hp M B Site AtC(proj1 Pool))as(HAl&_).
destruct(Ydme start s5 s6 h hp out sec live kinds lo key klen level vp vn node M B AtC HAl Pre5 Go5 Ch)as(hp' &more&ks&r&P6&Q6&G6&U6&O6&R6&L6&Fr&Kp&Chs).
destruct(Ya5 _ _ _ _ Tail)as(s7&Wp&Rot).
pose proof Pool as(_&_&_&_&_&_&Blk&_).
assert(Par:slot<>n2w 0 ->exists parent,more parent/\Ydmh ks parent slot/\r<>parent).
{ intros Nz;destruct Cur as[Z|(par&Ip&Cs&Np)];[contradiction|].
destruct(O6 par Ip)as(Mp&Kq);exists par;split;[exact Mp|split;[unfold Ydmh in*;rewrite Kq;exact Cs|]].
destruct Fr as[->|Fr];[exact Np|].
intro E0;subst r;pose proof(proj1 Blk par Ip);pose proof(YkQ(kinds par));lia. }
assert(Sl6:Ya s6(strlit "slot")slot)by(apply Kp;[now left|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Sl])]).
assert(Rs6:Ya s6(strlit "result")res)by(apply Kp;[now right|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Rs])]).
pose proof(Ydmi s6 s7 h hp' out sec more ks slot r P6 Sl6 R6 Par Wp)as Cells.
destruct(YdmD s6 s7 h hp' out sec more ks slot r lo P6 Q6 Sl6 R6 L6 Par Wp)as(P7&Q7&D7&Be7&Res7).
assert(W7:forall k w,k<>strlit "result" ->Ya s6 k w ->Ya s7 k w).
{ intros k w X W;unfold Ya in*;destruct Res7 as[(_&L7)|(_&L7&_)];rewrite L7;[|exact W].
rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact W]. }
assert(Res7':exists res',Ya s7(strlit "result")res' /\YfX more res').
{ destruct Res7 as[(Z&L7)|(Nz&L7&_)].
- exists r;split;[unfold Ya;rewrite L7,FLOOKUP_UPDATE;destruct(decide _);congruence|exact L6].
- exists res;split;[unfold Ya in*;rewrite L7;exact Rs6|destruct Lr as[Z|I];[now left|right;exact(proj1(O6 _ I))]]. }
destruct Res7' as(res' &Rr&Lr').
unfold Y6w,Yb1H in Rot.
destruct(Ya5 _ _ _ _ Rot)as(s8&A8&Rot2);destruct(Ya5 _ _ _ _ Rot2)as(s9&A9&A10).
destruct(QaFk.assigned_value _ _ _ _ A8)as(an&En& ->).
destruct(QaFk.assigned_value _ _ _ _ A9)as(asl&Es& ->).
destruct(QaFk.assigned_value _ _ _ _ A10)as(al&El& ->).
lazymatch goal with|-context[YcX s ?T(strlit "r")]=>set(tt:=YcX s T(strlit "r"))end.
assert(Up:forall k w,k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "level" ->k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->Ya s7 k w ->Ya tt k w).
{ intros k w X2 X3 X4 X5 X6 X7 X8 W;unfold tt.
apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|]]]].
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]. }
destruct Chs as[Z6|(Go6&nn&ns&nl&Nn&Ns&Nl&Er&Cu&Nlb&Ks6&Sv&A9k)].
- left;exists hp',more,ks,res'.
split;[exact P7|split;[exact Q7|split;[split;[exact G6|split;[exact O6|exact U6]]|split]]].
+apply Up;try discriminate;exact Rr.
+split;[exact Lr'|apply Up;try discriminate;apply W7;[discriminate|exact Z6]].
- right.
assert(an=ValWord nn)as ->.
{ pose proof(W7(strlit "next_node")nn ltac:(discriminate)Nn)as X;unfold Ya in X;cbn[eval]in En;rewrite X in En;congruence. }
assert(asl=ValWord ns)as ->.
{ pose proof(Yat s7(strlit "node")(ValWord nn)(strlit "next_slot")ns ltac:(discriminate)(W7(strlit "next_slot")ns ltac:(discriminate)Ns))as X.
unfold Ya in X;cbn[eval]in Es;rewrite X in Es;congruence. }
assert(al=ValWord nl)as ->.
{ pose proof(Yat _(strlit "slot")(ValWord ns)(strlit "next_level")nl ltac:(discriminate) (Yat s7(strlit "node")(ValWord nn)(strlit "next_level")nl ltac:(discriminate)(W7(strlit "next_level")nl ltac:(discriminate)Nl)))as X.
unfold Ya in X;cbn[eval]in El;rewrite X in El;congruence. }
destruct Cu as(Mn&Cs&_&Lcn&Nne).
assert(Kt:forall k w,(k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen") ->Ya s k w ->Ya tt k w).
{ intros k w Kk W.
apply Up;try(destruct Kk as[->|[->|[->| ->]]];discriminate).
apply W7;[destruct Kk as[->|[->|[->| ->]]];discriminate|].
apply A9k;[exact Kk|apply W5;try(destruct Kk as[->|[->|[->| ->]]];discriminate);exact W]. }
assert(Lt:forall k w,k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->Ya(set_var(strlit "level")(ValWord nl)(set_var(strlit "slot")(ValWord ns)(set_var(strlit "node")(ValWord nn)s7)))k w ->Ya tt k w).
{ intros k w X1 X2 X3 X4 W;unfold tt.
apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|apply YcJ;[congruence|exact W]]]]. }
exists hp',more,ks,nn,ns,nl,res'.
split;[|split;[split;[exact G6|split;[exact O6|exact U6]]|apply Up;try discriminate;apply W7;[discriminate|exact Go6]]].
split;[|split;[|split;[|split]]].
+split;[exact P7|split;[exact Q7|split;[exact Sv|split;[|split;[exact Nlb|]]]]].
*exact(YdkY s6 s7(w2n hp')lo more ks key klen(w2n_lt hp')D7 Be7(fun a X=>or_introl(Cells a X))Ks6).
*split;[apply Kt;[now left|exact K]|split;[apply Kt;[now right;left|exact Kl]|split;[apply Lt;try discriminate;apply YaS|]]].
split;[apply Kt;[now right;right;left|exact Vp]|split;[apply Kt;[now right;right;right|exact Vn]|split;[|exact Lcn]]].
apply Lt;try discriminate;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]].
+apply Lt;try discriminate;apply Yat;[discriminate|apply YaS].
+apply Up;try discriminate;exact Rr.
+exact Lr'.
+right;exists node;split;[exact Mn|split;[exact Cs|exact Nne]].
Qed.
  Theorem Ydmp {F}(start:state 64 F)h out sec lo key klen vp vn:mapped start ->base_addr start=n2w sourceBase ->forall s t hp live kinds level node slot res,reached QG.entry_call start(While Yd1 Ydi)s ->Ydmj s h hp out sec live kinds lo key klen level vp vn node slot res ->Ya s(strlit "go")(n2w 1) ->evaluate(While Yd1 Ydi,s)=(None,t) ->Ydml t h hp out sec live kinds lo.
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds level node slot res At Inv Go E.
assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydi,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfU Ydi eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydi(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
pose proof Site as Site';pose proof Row as Row';rewrite Ydmg in Site',Row'.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
destruct(Ydmo start(dec_clock s)u h hp out sec live kinds lo key klen level vp vn node slot res M B Site' Inv Row')as[Done|(hp' &more&ks&n' &sl' &lv' &rs' &Inv' &Gr&Go')].
+pose proof Done as(_&_&_&_&_&_&_&_&_&Gz).
assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(cbn[Yd1 Yvt eval];rewrite Gz;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exact Done.
+assert(Next:reached QG.entry_call start(While Yd1 Ydi)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
exact(Ydmn t h hp out sec live kinds lo hp' more ks Gr(IH(clock u)ltac:(lia)u eq_refl t hp' more ks lv' n' sl' rs' Next Inv' Go' E)).
Qed.
Import Qa6Q Qa1 Qgh.
  Theorem Ydmq {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Y7d s h hp out sec live kinds lo key klen level vp vn node ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists hp' more ks r,ret=ValWord r/\YnO t h hp' out sec more ks/\YhG t(w2n hp')lo more ks/\ Ydmk hp live kinds hp' more ks/\YfX more r.
Proof.
intros M B At Pre Run;rewrite insertion_prologue_checked in Run,At;unfold Yb2B,Yb2A in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb29 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yd1 Ydi,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfU(While Yd1 Ydi)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
pose proof Pre as(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&Lc).
assert(We:forall k w,k<>strlit "result" ->k<>strlit "slot" ->k<>strlit "go" ->Ya s k w ->Ya entry k w).
{ intros k w X1 X2 X3 W;unfold entry.
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]. }
assert(Inv:Ydmj entry h hp out sec live kinds lo key klen level vp vn node(n2w 0)(n2w 0)).
{ split;[|split;[|split;[|split]]].
- split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[apply We;[discriminate|discriminate|discriminate|exact K]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Kl]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Lv]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vp]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vn]|].
split;[apply We;[discriminate|discriminate|discriminate|exact N]|exact Lc].
- unfold entry;apply Yat;[discriminate|apply YaS].
- unfold entry;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]].
- now left.
- now left. }
assert(Go:Ya entry(strlit "go")(n2w 1))by(unfold entry;apply YaS).
destruct(Ydmp start h out sec lo key klen vp vn M B entry u hp live kinds level node(n2w 0)(n2w 0)Site Inv Go Loop)as(hp' &more&ks&r&P&Q&Gr&R&L&_).
destruct(YmR u _(Var Local(strlit "result"))r ret R Run)as(-> & ->).
exists hp',more,ks,r;split;[reflexivity|split;[exact P|split;[exact Q|split;[exact Gr|exact L]]]].
Qed.
Import Qali QaLx QaL8 QR5 Qaa.
Lemma Ydmr(key len:word 64)lo a:aligned 3 key ->lo<=w2n key ->w2n key+w2n len<dimword 64 ->YNd key(w2n len)a ->lo<=w2n a.
Proof.
intros Al Lo Fit(i&I& ->);apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
unfold byte_align;rewrite w2n_align;change(lo<=w2n(key+n2w i)%w/8*8).
rewrite Yq by lia.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
assert(w2n key/8<=(w2n key+i)/8)by(apply N.div_le_mono;lia).
nia.
Qed.
    Theorem Ydms {F}(start s t:state 64 F)h hp out node sec live kinds key len vp vn region:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ys5 s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YnN s h hp out node sec live kinds ->FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) ->YhG s(w2n hp)region live kinds ->YUF region<=w2n key ->aligned 3 key ->YcKX s(w2n hp)live kinds key len ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->YB1 hp h kinds live vp vn ->evaluate(Ys5,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\exists next more ks,YnO t h next out sec more ks/\YhG t(w2n next)region more ks/\ Ydmk hp live kinds next more ks/\YfX more r.
Proof.
intros M B At H Old G Pair Region KLo KAl Buf P0 L0 Sv E.
destruct G as(Hp&Out&Room&Low&Above&Apart&Blocks&Floor&Mem&Handle&Valid&SP&PA).
destruct Handle as(_&Sec).
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Hw:Ya entry(strlit "node")node/\Ya entry(strlit "key")key/\Ya entry(strlit "klen")len/\ Ya entry(strlit "level")(n2w 0) /\Ya entry(strlit "vptr")vp/\Ya entry(strlit "vlen")vn).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N&K&Kl&Lv&Vp&Vn).
assert(Fit:w2n key+w2n len<dimword 64).
{ destruct(proj1 Buf)as[->|(F1&_)];[pose proof(w2n_lt key);change(w2n(@n2w 64 0))with 0;lia|pose proof(w2n_lt hp);lia]. }
assert(Pre:Y7d entry h hp out sec live kinds region key len(n2w 0)vp vn node).
{ split;[exact(conj Hp(conj Out(conj Room(conj Low(conj Above(conj Apart(conj Blocks(conj Floor(conj Mem Sec)))))))))|].
split;[exact Region|split;[exact Sv|split]].
- split;[exact(proj1 Buf)|split;[exact(proj2 Buf)|intros a Ca;apply YdkW;exact(Ydmr key len _ a KAl KLo Fit Ca)]].
- split;[change(w2n(@n2w 64 0))with 0;lia|].
exact(conj K(conj Kl(conj Lv(conj Vp(conj Vn(conj N Valid)))))). }
destruct(Ydmq start entry z h hp out sec live kinds region key len(n2w 0)vp vn node v M B Visit Pre Run)as(hp' &more&ks&r& -> &P&Q&Grow&L).
exists r;split;[apply Yat;[discriminate|exact H]|split;[apply YaS|]].
exists hp',more,ks;exact(conj P(conj Q(conj Grow L))).
Qed.
End Qami.
Module Qamj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qali Qalj Qalg QaQ Q84 Q61 QAr Qaa Qae QGF Qam7 QamA Q0k QU QT Qr9.
Open Scope N_scope.
Theorem Ydmt {F}(s t:state 64 F)h hp out root sec live kinds ret:Ya s(strlit "m")h ->Ya s(strlit "root")root ->YnO s h hp out sec live kinds ->YhG s(w2n hp)(Yg2 out)live kinds ->YfX live root ->~Ydig s live kinds h ->evaluate(YcIn,s)=(Some(panSem.Return ret),t) ->YnN t h hp out root sec live kinds.
Proof.
intros M R(Hp&Hash&Room&Low&Above&Apart&Blocks&Floor&Mem&Sec) (Paths&Keys)Child Clear Run.
destruct(YcIo s t h root ret M R Run)as(G&_&Writes).
assert(Change:Ywz(fun a=>a=h)(memory s)(memory t)).
{ intros a Ne;rewrite Writes;destruct(decide _);congruence. }
assert(Nodes:YiR(cells(YQk h hp kinds live))(fun a=>a=h)).
{ intros a(n&In&L&U) ->;destruct(Apart n In);lia. }
assert(Field:forall n,live n ->Yu4(kinds n) ->forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off Off;apply Change;intro Hit;refine(Nodes(n+n2w off)%w _ Hit). exists n;split;[exact In|];pose proof(proj1 Blocks n In)as Fit.
destruct Kind as[K|K];rewrite K in Fit|-*;cbn[Yc6]in Fit|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[unfold Yn in*;now rewrite G|split;[now rewrite G|split;[exact Room|split;[exact Low|split;[exact Above|split;[exact Apart|]]]]]].
split;[exact Blocks|split;[exact Floor|split;[exact(Y7K _ _ _ _ Change Nodes Mem)|]]].
split;[split;[rewrite Writes;destruct(decide _);congruence|rewrite Change;[exact Sec|intro Bad;rewrite<-(proj1 WORD_ADD_0 h)in Bad at 2;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate]]|].
split;[exact Child|split].
- intros n In Kind;destruct(Paths n In Kind)as(key&len&P&L&Slice&Sep).
exists key,len;rewrite(Field n In Kind 32(or_introl eq_refl)),(Field n In Kind 40(or_intror eq_refl)).
split;[exact P|split;[exact L|split;[|exact Sep]]].
destruct Slice as[Z|Sl];[now left|right].
apply(YcFv s t YcIn _ key len _ _ Run Sl Change).
intros a A ->;apply Clear;exists n,key,len;auto.
- intros n In Kind key len P L;rewrite(Field n In Kind 32(or_introl eq_refl))in P;rewrite(Field n In Kind 40(or_intror eq_refl))in L;exact(Keys n In Kind key len P L).
Qed.
End Qamj.
Module Qamk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qali Qalj Qalg QaQ Q61 QAr Qaa QGF Qam7 QamA Q0k QU QT Qr9.
Open Scope N_scope.
Import Qamj.
Theorem Ydmu {F}(s t:state 64 F)h hp out root sec live kinds ret end_ low:Yg2 out<=low ->Ya s(strlit "m")h ->Ya s(strlit "root")root ->YnO s h hp out sec live kinds ->YhG s(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->YfX live root ->w2n h<end_ ->evaluate(YcIn,s)=(Some(panSem.Return ret),t) ->YnN t h hp out root sec live kinds/\ YhG t(w2n hp)(OutsideInterval low(w2n h)end_)live kinds.
Proof.
intros FloorBound M R Pool Region Child Gap Run.
destruct Region as(Paths&Zone).
assert(LowPaths:YhG s(w2n hp)(Yg2 out)live kinds).
{ split;[exact Paths|];intros n In K k l P L a Cell;exact(N.le_trans _ _ _ FloorBound(proj1(Zone n In K k l P L a Cell))). }
assert(Clear:~Ydig s live kinds h).
{ intros(n&k&l&In&K&P&L&Cell);destruct(Zone n In K k l P L h Cell)as(_&Cases);lia. }
pose proof(Ydmt s t h hp out root sec live kinds ret M R Pool LowPaths Child Clear Run)as End.
split;[exact End|];split.
- destruct End as(_&_&_&_&_&_&_&_&_&_&_&Sep&_);exact Sep.
- destruct Pool as(Hp&Hash&Room&Low&Above&Apart&Blocks&Floor&Mem&Sec).
destruct(YcIo s t h root ret M R Run)as(G&_&Writes).
assert(Change:Ywz(fun a=>a=h)(memory s)(memory t)).
{ intros a Ne;rewrite Writes;destruct(decide _);congruence. }
assert(Nodes:YiR(cells(YQk h hp kinds live))(fun a=>a=h)).
{ intros a(n&In&L&U) ->;destruct(Apart n In);lia. }
assert(Field:forall n,live n ->Yu4(kinds n) ->forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off Off;apply Change;intro Hit;refine(Nodes(n+n2w off)%w _ Hit). exists n;split;[exact In|];pose proof(proj1 Blocks n In)as Fit.
destruct Kind as[K|K];rewrite K in Fit|-*;cbn[Yc6]in Fit|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
intros n In K key len P L;rewrite(Field n In K 32(or_introl eq_refl))in P;rewrite(Field n In K 40(or_intror eq_refl))in L;exact(Zone n In K key len P L).
Qed.
Theorem Ydmv {F}(s t:state 64 F)h hp out root sec live kinds ret end_:Ya s(strlit "m")h ->Ya s(strlit "root")root ->YnO s h hp out sec live kinds ->YhG s(w2n hp)(OutsideInterval(Yg2 out)(w2n h)end_)live kinds ->YfX live root ->w2n h<end_ ->evaluate(YcIn,s)=(Some(panSem.Return ret),t) ->YnN t h hp out root sec live kinds/\ YhG t(w2n hp)(OutsideInterval(Yg2 out)(w2n h)end_)live kinds.
Proof. exact(Ydmu s t h hp out root sec live kinds ret end_ _(N.le_refl _)). Qed.
End Qamk.
Module Qaml.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qali Qama QamA Qami Qamk Qalh QJ Qaf QG QQ QKX QvA QaX QU QN QT QGF QZr QaL8 QaM QaB Qa1 Qwi QbN QgX QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ydmw {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret low:Yg2 out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->vp<>n2w 0 ->vn<>n2w 0 ->YB1 hp h kinds live vp vn ->YnN s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->YhG s(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists next r more ks,YnN t h next out r sec more ks/\ YhG t(w2n next)(OutsideInterval low(w2n h)end_)more ks/\ Ydmk hp live kinds next more ks.
Proof.
intros FloorBound Below M B At H P L Pnz Lnz Val Graph Gap Room Paths Run.
set(region:=OutsideInterval low(w2n h)end_)in*.
assert(Fit:YUF region<=w2n hp).
{ unfold region;cbn[YUF];destruct Graph as(_&_&_&Low&_);lia. }
destruct(YcIr _ _ _ _ _ _ _ _ Run)as(en&last&Edge&Tail& ->).
destruct(Ydlb start s en h hp out root sec live kinds vp vn region M B At H Graph Val Paths Fit Edge)as(Hm&top&len&Data&Value&Key&Fresh&Al&Buf&Grow&Region).
assert(Locs:Ya en(strlit "vptr")vp/\Ya en(strlit "vlen")vn).
{ destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path(YN _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->). unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr&Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&endstate&Read&Rest& ->).
destruct(YDA _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcGL en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_&_&_&_&_&_&_&_&_& (R&_) &_);exact R. }
rewrite Cell in Stored;injection Stored as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in*;destruct(YaG p q caller endstate ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:Ya caller(strlit "m")h/\Ya caller(strlit "root")old/\Ya caller(strlit "vptr")vp/\Ya caller(strlit "vlen")vn/\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,Ya;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah&Ar&Ap&An&Ak).
let g:=eval hnf in YxP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YzH Ys5,caller)=(None,before))in Step;assert(G:eval caller guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;cbn[ValWord].
assert(X:bool_decide(vp=n2w 0)=false)by(destruct(bool_decide(vp=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
assert(Y:bool_decide(vn=n2w 0)=false)by(destruct(bool_decide(vn=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(Ynk _ _ _ _ G)in Step.
destruct(Ydms start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)as(r&Hret&Rret&next&more&ks&Pool&New& (Rise&Same&Born) &Child).
destruct(Ydmu before endstate h next out r sec more ks ret end_ low FloorBound Hret Rret Pool New Child Gap Store)as(Done&Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|]].
split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]].
Qed.
End Qaml.
Module Qamm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qaml Qali QamA Qami Qr8 Qalh QJ Qaf QG QQ QvA QaX QU QN QT QGF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example setter_decl:FLOOKUP Yi(strlit "mpt_set")=Some( [(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(setter_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ydmx {F}(start caller last:state 64 F)kind m address keylen buf len body ls rt ret h hp out root sec live kinds vp vn end_ low:let args:=[Var Local m;address;keylen;Var Local buf;Var Local len]in Yg2 out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->Ya caller m h ->Ya caller buf vp ->Ya caller len vn ->vp<>n2w 0 ->vn<>n2w 0 ->YB1 hp h kinds live vp vn ->YnN caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->YhG caller(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->exists next r more ks,YnN last h next out r sec more ks/\ YhG last(w2n next)(OutsideInterval low(w2n h)end_)more ks/\ Ydmk hp live kinds next more ks.
Proof.
intros args FloorBound Below M B At Enter Run H P L Pnz Lnz Value Graph Gap Fit Paths.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YdG caller _ args body ls rt _ _ _ 0%nat _ _ C Enter setter_decl eq_refl eq_refl)as(handle& -> &Handle&Hm).
destruct(YdG caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter setter_decl eq_refl eq_refl)as(ptr&_&Pointer&Vp).
destruct(YdG caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter setter_decl eq_refl eq_refl)as(size&_&Size&Vn).
change(FLOOKUP(locals caller)m=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as<-.
change(FLOOKUP(locals caller)buf=Some(ValWord ptr))in Pointer;rewrite P in Pointer;injection Pointer as<-.
change(FLOOKUP(locals caller)len=Some(ValWord size))in Size;rewrite L in Size;injection Size as<-.
refine(Ydmw start(set_locals ls(dec_clock caller))last h hp out root sec live kinds vp vn end_ ret low FloorBound Below M B _ Hm Vp Vn Pnz Lnz Value Graph Gap Fit Paths Run).
exact(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)).
Qed.
Theorem Ydmy {F}(start caller last:state 64 F)kind m address keylen buf len body ls rt ret h hp out root sec live kinds vp vn end_:let args:=[Var Local m;address;keylen;Var Local buf;Var Local len]in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->Ya caller m h ->Ya caller buf vp ->Ya caller len vn ->vp<>n2w 0 ->vn<>n2w 0 ->YB1 hp h kinds live vp vn ->YnN caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->YhG caller(w2n hp)(OutsideInterval(Yg2 out)(w2n h)end_)live kinds ->exists next r more ks,YnN last h next out r sec more ks/\ YhG last(w2n next)(OutsideInterval(Yg2 out)(w2n h)end_)more ks/\ Ydmk hp live kinds next more ks.
Proof.
intros args M B At Enter Run H P L Pnz Lnz Val Graph.
pose proof Graph as(_&_&Room&Low&_).
exact(Ydmx start caller last kind m address keylen buf len body ls rt ret h hp out root sec live kinds vp vn end_ _(N.le_refl _)ltac:(lia)M B At Enter Run H P L Pnz Lnz Val Graph).
Qed.
End Qamm.
Module Qamn.
Import Base.
Import words.
Import lemmas.
Import Qalh QFA Qan.
Open Scope N_scope.
Lemma Ydmz top h kinds live ptr bytes:1<=bytes<dimword 64 ->YB1 top h kinds live ptr(n2w bytes) ->ptr<>n2w 0/\(n2w bytes:word 64)<>n2w 0/\w2n ptr+bytes<=w2n top.
Proof.
intros Range((_&Valid) &_).
assert(B:w2n(n2w bytes:word 64)=bytes)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Pos:(n2w 0<+ (n2w bytes:word 64))%w=true)by(apply WORD_LO;change(0<w2n(n2w bytes:word 64));lia).
destruct(Valid Pos)as(_&Base&Fit&_).
split;[intro Z;subst ptr;change(w2n YG<=0)in Base;vm_compute in Base;lia|split].
- intro Z;rewrite Z in B;change(0=bytes)in B;lia.
- unfold YdPt in Fit;rewrite B in Fit.
pose proof(N.div_mod(w2n ptr+bytes+7)8 ltac:(discriminate));pose proof(N.mod_lt(w2n ptr+bytes+7)8 ltac:(discriminate));lia.
Qed.
End Qamn.
Module Qamo.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SiteTracker QJ Qd0 Qf0 Qab QaC QaZ.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Ydn0 {F} k sh f args q(s t:state 64 F):evaluate(DecCall k sh f args q,s)=(None,t) ->exists en last,lchild(DecCall k sh f args q)s q en/\evaluate(q,en)=(None,last) /\t=YcX s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply l_cont;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.
Fixpoint normal_region_check(leaf:prog 64->bool)(bound:funname->bool)(p:prog 64):bool:=if leaf p then true else match p with|Seq a b|If _ a b=>normal_region_check leaf bound a&&normal_region_check leaf bound b|While _ b=>ordinary_with_bytes b&&normal_region_check leaf bound b|Dec _ _ _ b=>normal_region_check leaf bound b|DecCall _ _ f _ b=>bound f&&normal_region_check leaf bound b|_=>false end.
Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis same:forall s t,Yj t=Yj s ->P s ->P t.
Definition YUA p:=forall s t,lreach root en p s ->P s ->evaluate(p,s)=(None,t) ->P t.
Hypothesis atomic:forall p,leaf p=true ->YUA p.
Hypothesis binding:forall key sh f args tail(s u:state 64 F),bound f=true ->lreach root en(DecCall key sh f args tail)s ->lchild(DecCall key sh f args tail)s tail u ->P s ->P u.
Local Lemma normal_region_while g b:ordinary_with_bytes b=true ->YUA b ->YUA(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(YfU b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(same s(dec_clock s)eq_refl Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in*;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.
Theorem Ydn1 p:normal_region_check leaf bound p=true ->YUA p.
Proof.
induction p;cbn[normal_region_check];match goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Ev&Body& ->).
lazymatch type of At with lreach _ _(Dec _ ?sh _ _)_=>assert(Shape:sh=shape_of v)end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(same u(YcX st u _)eq_refl(IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(same st(set_var _ v st)eq_refl Own)Body)).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;destruct(Ya5 _ _ _ _ Run)as(u&Left&Right).
exact(IHp2 B _ _(lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _(lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O&B);apply normal_region_while;auto.
- rewrite andb_true_iff;intros(C&B)st t At Own Run.
destruct(Ydn0 _ _ _ _ _ _ _ Run)as(u&v&Edge&Body& ->).
exact(same v(YcX st v _)eq_refl(IHp B _ _(lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem Ydn2 q t:normal_region_check leaf bound root=true ->P en ->lreach root en q t -> (normal_region_check leaf bound q=true/\P t) \/exists mark s,leaf mark=true/\lreach root en mark s/\P s/\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe&Own)|(m&u&Hit&Start&Entry&Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(same s(set_var x val s)eq_refl Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(Ydn1 p(proj1 Safe)s u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(same s(dec_clock s)eq_refl Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+exact(Ydn1 p Body(dec_clock s)u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1)) (same s(dec_clock s)eq_refl Own)H2).
+pose proof(YfU p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End Qamo.
Module Qamp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QamG Qamm Qamn Qali QamA QGF Qae Qad QU QJ Qaf SiteTracker QQ QG QY QN QT Qamo QaC Qjy QamE QamD QxW Qlc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydn3 addr buf len xs:=DecCall buf One(strlit "alloc")[Const(n2w 128)] (DecCall len One(strlit "encode_account")xs(account_insert_site addr buf len)).
Definition YRf {F}(s:state 64 F)h out sec:Prop:=exists hp root live kinds,YnN s h hp out root sec live kinds/\ YhG s(w2n hp)(OutsideInterval(Yg2 out)(w2n h)(w2n h+16))live kinds.
Local Lemma Ydn4 {F} k sh f args tail(s t:state 64 F):evaluate(DecCall k sh f args tail,s)=(None,t) ->exists body ls rt v z last,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ let u:=set_var k v(set_locals(locals s)z)in lchild(DecCall k sh f args tail)s tail u/\evaluate(tail,u)=(None,last) /\t=YcX s last k.
Proof.
intros Run;destruct(Ydn0 _ _ _ _ _ _ _ Run)as(u&last&Edge&Body& ->).
inversion Edge;subst;do 6 eexists;split;[eassumption|split;[eassumption|split;[exact Edge|split;[eassumption|reflexivity]]]].
Qed.
Theorem Ydn5 {F}(start en s t:state 64 F)addr buf len xs h out sec:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en(Ydn3 addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->Ya s(strlit "state_mpt")h ->YRf s h out sec ->evaluate(Ydn3 addr buf len xs,s)=(None,t) ->YRf t h out sec.
Proof.
intros M B Outer At Arg Diff Bh Lh H(hp&root&live&kinds&G&Paths)Run.
destruct(Ydn4 _ _ _ _ _ _ _ Run)as(a&als&art&ptr&u&last&Alloc&Returns&E1&EncRun& ->).
destruct(Ydn4 _ _ _ _ _ _ _ EncRun)as(b&bls&brt&rv&z&tailend&Encode&Enc&E2&SetRun& ->).
destruct(call_none _ _ _ _ SetRun)as(body&ls&rt&ret&endstate&Enter&Exec& ->).
pose proof(reached_trans _ _ _ _ _ _ Outer(Y8 _ _ _ _ At))as Reach.
destruct account_alloc_checked as(W&I&Init).
destruct(YCP Y9g W I Init eq_refl eq_refl start s(Ydn3 addr buf len xs)M B eq_refl Reach)as(actual&Heap&_&Limit&Align).
pose proof(proj1 G)as Hp;change(Yn s actual)in Heap;unfold Yn in Hp,Heap;rewrite Hp in Heap;injection Heap as<-.
set(region:=OutsideInterval(Yg2 out)(w2n h)(w2n h+16))in*.
destruct(Ydkl s u z h hp out root sec live kinds buf a als art ptr xs b bls brt rv region(YN _ _(proj1 M)_ _ Reach)Limit Align G Paths Alloc Returns Arg Encode Enc)as(Ptr&GraphEnd&Zone&bytes&Width&Ret&Value).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in*end.
assert(Args:Ya caller(strlit "state_mpt")h/\Ya caller buf hp/\Ya caller len(n2w bytes)).
{ unfold caller,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite Ptr,Ret;repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah&Ap&An).
destruct(Ydmz(Yac hp(n2w 128))h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Value)as(Pnz&Lnz&Ext).
pose proof G as(_&_&Room&_).
destruct(Ydmy start caller endstate(Some(None,None))(strlit "state_mpt")addr(Const(n2w 20))buf len body ls rt ret h(Yac hp(n2w 128))out root sec live kinds hp(n2w bytes)(w2n h+16)M B(reached_trans _ _ _ _ _ _ Outer(Y8 _ _ _ _ Site))Enter Exec Ah Ap An Pnz Lnz Value GraphEnd ltac:(lia)ltac:(lia)Zone)as(next&r&more&ks&End&Safe&_).
exists next,r,more,ks;exact(conj End Safe).
Qed.
End Qamp.
Module Qamq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qamp QamG QamE Qamo QJ Qaf SiteTracker QQ QG QN QT QeS Qc0 QbC Qab Qalc QaZ Qe0 Qca QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition Ydn6(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Definition Y9h:=Eval vm_compute in List.hd Skip(List.filter Ydn6(subs replay)).
Definition account_tail:=match Y9h with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Ydn7:=Call(Some(None,None))(strlit "mpt_set")[loc "state_mpt";loc "addr3";Const(n2w 20);Const(n2w 0);Const(n2w 0)].
Local Definition Ydn8(p:prog 64):=match p with Seq(Call _ f _)(panLang.Return _)=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Definition Ydn9(p:prog 64):=match p with|Call _ f[_;_;_;Const _;Const _]=>bool_decide(f=strlit "mpt_set") |Call _ f _=>bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "cache_get_root") |_=>false end.
Definition account_leaf(p:prog 64):=match p with Skip|Assign Local _ _=>true|_=>Y9g p||Ydn9 p||Ydn8 p end.
Definition account_bound(f:funname):=YdhA f||bool_decide(f=strlit "ws_get_account_optional").
Local Example account_checked:normal_region_check account_leaf account_bound account_tail=true/\ keeps_local(strlit "state_mpt")account_tail&&nobind(strlit "state_mpt")account_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdnA {F}(en:state 64 F)h out sec:Prop:=forall p,Ydn9 p=true ->YUA account_tail en(fun s=>YRf s h out sec)p.
Definition YdnB {F}(en:state 64 F)h out sec:Prop:=forall key sh args tail(s u:state 64 F),lreach account_tail en(DecCall key sh(strlit "ws_get_account_optional")args tail)s ->lchild(DecCall key sh(strlit "ws_get_account_optional")args tail)s tail u ->YRf s h out sec ->YRf u h out sec.
Local Lemma account_frame {F}(s t:state 64 F)h out sec:Yj t=Yj s ->YRf s h out sec ->YRf t h out sec.
Proof. intros E;change(YRf(Yj s)h out sec ->YRf(Yj t)h out sec);now rewrite E. Qed.
Local Lemma compose {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros A B;induction B;[exact A|eapply lrs;eassumption]. Qed.
Theorem YdnC {F}(start en s:state 64 F)h out sec:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->YdnA s h out sec ->YdnB s h out sec -> (forall p,account_leaf p=true ->YUA account_tail s(fun st=>YRf st h out sec)p) /\ (forall key sh f args tail(st u:state 64 F),account_bound f=true ->lreach account_tail s(DecCall key sh f args tail)st ->lchild(DecCall key sh f args tail)st tail u ->YRf st h out sec ->YRf u h out sec).
Proof.
intros M B Outer Visit Handle Plain Optional;split.
- intros p Leaf st t At Own Run.
destruct(Y9g p)eqn:Alloc.
{ assert(H:Ya st(strlit "state_mpt")h)by(unfold Ya;rewrite(YjI _ _ _ _ _(proj2 account_checked)At);exact Handle).
assert(Seen:List.In p(List.filter Y9g(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
pose proof(compose _ _ _ _ _ _ Visit At)as Actual.
let sites:=eval vm_compute in(List.filter Y9g(subs account_tail))in change(List.In p sites)in Seen.
destruct Seen as[<-|[<-|[]]].
all:eapply(Ydn5 start en st t);[exact M|exact B|exact Outer|exact Actual|reflexivity|discriminate|discriminate|discriminate|exact H|exact Own|exact Run].
}
destruct(Ydn9 p)eqn:W;[exact(Plain p W _ _ At Own Run)|].
destruct(Ydn8 p)eqn:End.
{ destruct p;cbn[Ydn8]in End;try discriminate;destruct p1,p2;cbn in End;try discriminate;destruct(Ya5 _ _ _ _ Run)as(u&_&Return);rewrite evaluate_eqn in Return;cbn[evaluate_body]in Return;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
destruct p;cbn[account_leaf]in Leaf;try solve[rewrite Alloc,W,End in Leaf;discriminate];try discriminate.
+rewrite evaluate_eqn in Run;injection Run as<-;exact Own.
+destruct v;try discriminate;destruct(Yc5 _ _ _ _ Run)as(x&_& ->);exact Own.
- intros key sh f args tail st u Check At Edge Own;unfold account_bound in Check;apply orb_true_iff in Check as[Read|Name].
2:{ apply bool_decide_spec in Name;subst;exact(Optional key sh args tail st u At Edge Own). }
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>destruct Enter as(vs&_&Lookup&_)end.
pose proof(Ydb _ _ _ _(Ydb _ _ _ _(YN _ _(proj1 M)_ _ Outer)Visit)At)as C;rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _=>pose proof(Qalc.YdhD f Read vs p ls _ Lookup(set_locals ls(dec_clock st))z _ C R)as Eq end.
apply(account_frame st _ h out sec);[exact Eq|exact Own].
Qed.
End Qamq.
Module Qamr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qamq Qamp QamG QamE Qamo QJ SiteTracker QQ QG QN QT Qab Qe0 Qca QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YdnD p:=Y9g p||match p with|Call _ f(Var Local m::_::_::Const _::Const _::nil)=>bool_decide(m=strlit "state_mpt") &&bool_decide(f=strlit "mpt_set") |_=>false end.
Definition YdnE(p:prog 64):=match p with While _ _=>false|_=>forallb(fun q=>negb(YdnD q))(List.tl(subs p))end.
Local Example marked_children_clear:forallb(fun p=>negb(account_leaf p)||YdnE p)(subs account_tail)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdnF {F}(start en s caller:state 64 F)h out sec p:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->YdnA s h out sec ->YdnB s h out sec ->YRf s h out sec ->lreach account_tail s p caller ->YdnD p=true ->YRf caller h out sec.
Proof.
intros M B Outer Visit H Plain Optional Init At Mut.
destruct(YdnC start en s h out sec M B Outer Visit H Plain Optional)as(Atomic&Bind).
assert(Same:forall a b:state 64 F,Yj b=Yj a ->YRf a h out sec ->YRf b h out sec).
{ intros a b E;change(YRf(Yj a)h out sec ->YRf(Yj b)h out sec);now rewrite E. }
assert(Checked:normal_region_check account_leaf account_bound account_tail=true)by(vm_compute;reflexivity).
destruct(Ydn2 account_tail s(fun st=>YRf st h out sec)account_leaf account_bound Same Atomic Bind p caller Checked Init At)as[(_&Done)|(q&u&Leaf&Reach&Own&Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(next&v&Edge&Route)];[exact Own|].
pose proof(proj1(forallb_forall _ _)marked_children_clear q(lreach_sub _ _ _ _ Reach))as Clear.
change(negb(account_leaf q)||YdnE q=true)in Clear;rewrite Leaf in Clear;change(YdnE q=true)in Clear.
pose proof(lreach_sub _ _ _ _ Route)as Inside.
exfalso;destruct Edge;cbn[YdnE]in Clear;try discriminate;match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In p xs)end;try solve[cbn[subs List.tl];exact Inside|cbn[subs List.tl];apply in_app_iff;auto|destruct(negb _)in Inside;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear p Incl)as No;change(negb(YdnD p)=true)in No;now rewrite Mut in No.
Qed.
End Qamr.
Module Qams.
Import Base.
Import words.
Import panSem.
Import Qali QaQ QamA QamB Qalm Qalk Qbe.
Open Scope N_scope.
Theorem YdnG {F}(s t:state 64 F)h hp out root sec live kinds region base size dst len p r:YnN s h hp out root sec live kinds ->YhG s(w2n hp)region live kinds ->Y4b s h hp root sec live kinds(Y6q base size) ->base<=dst ->dst+len<=base+size ->globals t=globals s ->Yeh s t dst len ->evaluate(p,s)=(r,t) ->YnN t h hp out root sec live kinds/\YhG t(w2n hp)region live kinds/\ Y4b t h hp root sec live kinds(Y6q base size).
Proof.
intros Graph Zone Safe Lo Hi Gl Words Run.
destruct(Ydit s t h hp out root sec live kinds base size dst len p r Graph Safe Lo Hi Gl Words Run)as(End&Away).
split;[exact End|split;[|exact Away]].
destruct Graph as(_&_&_&_&_&_&Blocks&_).
refine(Ydkj s t h hp hp out root sec live kinds region(Y6q base size)Blocks Zone _(proj1 Safe)End).
intros a Outside;apply Words;unfold Y6q in Outside;lia.
Qed.
End Qams.
Module Qamt.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qali QaQ QAr.
Open Scope N_scope.
Import alignment.
Import lemmas.
Import panLang.
Import panProps.
Import Qaln Qall QamD Qalm Qalk Qalh QJ Qr8 Qvq Qeu Qr7 Qad.
Import Ast.
Import QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QamA QamB Qams.
Theorem YdnH {F}(s t last:state 64 F)h hp out root sec live kinds a als art val xs body ls rt ret n region:code s=Yi ->w2n hp<=w2n Yy ->aligned 3 hp ->1<=n<=33 ->Ya s(strlit "w")(n2w n) ->YnN s h hp out root sec live kinds ->YhG s(w2n hp)region live kinds ->QJ.entry_call s(strlit "alloc")[Const(n2w 40)]a als art ->evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->let bound:=set_var(strlit "enc")val(set_locals(locals s)t)in List.nth_error xs 0=Some(Var Local(strlit "enc")) ->List.nth_error xs 2=Some(Var Local(strlit "w")) ->QJ.entry_call bound(strlit "memcpy")xs body ls rt ->evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->let stop:=Yac hp(n2w 40)in val=ValWord hp/\ YnN last h stop out root sec live kinds/\YhG last(w2n stop)region live kinds/\YB1 stop h kinds live hp(n2w n).
Proof.
intros C Lim Al Width W Graph Zone Alloc Run bound Arg0 Arg2 Copy Copied stop.
destruct(YdG s _ _ a als art _ _ _ 0%nat _ _ C Alloc QamD.alloc_decl eq_refl eq_refl)as(size& -> &Eq&Narg).
change(Some(ValWord(n2w 40))=Some(ValWord size))in Eq;injection Eq as<-.
set(en:=set_locals als(dec_clock s))in*.
destruct(Ydij en t h hp out root sec live kinds _ val C Lim Narg Graph Run)as(Return&Fit&New&_).
pose proof(Ydik en t h hp out root sec live kinds _ val C Lim Al Narg Graph Run)as(Nodes&Hdr&Paths).
assert(Cb:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(YdG bound _ xs body ls rt _ _ _ 0%nat _ _ Cb Copy YdN7 eq_refl Arg0)as(dst&B&Dest&Darg).
destruct(YdG bound _ xs body ls rt _ _ _ 2%nat _ _ Cb Copy YdN7 eq_refl Arg2)as(len&_&Input&Larg).
assert(L:Ya bound(strlit "w")(n2w n))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
change(FLOOKUP(locals bound)(strlit "w")=Some(ValWord len))in Input;rewrite L in Input;injection Input as<-.
change(FLOOKUP(locals s|+ (strlit "enc",val))(strlit "enc")=Some(ValWord dst))in Dest;rewrite FLOOKUP_UPDATE in Dest;cbn in Dest;rewrite Return in Dest;injection Dest as<-.
subst body;set(z:=set_locals ls(dec_clock bound))in*.
assert(Small:n+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Range:w2n hp+n<=dimword 64)by(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
pose proof(YYC z last hp n ret Darg Larg Small Range Copied)as Words.
pose proof(YOW z last _ Cb Copied)as Gl.
assert(Away:Y4b z h stop root sec live kinds(Y6q(w2n hp)40)).
{ split;[intros addr In(Hit&_);exact(Nodes addr In Hit)|split].
- intros addr In(Hit&_);exact(Hdr addr In Hit).
- intros addr In(Hit&_);exact(Paths addr In Hit). }
destruct(Yd8 en t _ val C Narg Run)as(base&_&_&_&_&Mem&_).
assert(After:YhG z(w2n stop)region live kinds).
{ destruct Graph as(_&_&_&_&_&_&Blocks&_).
refine(Ydkj en z h hp stop out root sec live kinds region(fun _=>False)Blocks Zone _ _ New).
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad. }
destruct(YdnG z last h stop out root sec live kinds region(w2n hp)40(w2n hp)n _ _ New After Away(N.le_refl _)ltac:(lia)Gl Words Copied)as(End&Safe&_).
split;[exact Return|split;[exact End|split;[exact Safe|]]].
apply(Ydiu en t h hp out root sec live kinds _ val _ C Lim Al Narg Graph Run).
rewrite w2n_n2w,N.mod_small by lia;change(w2n(n2w 40:word 64))with 40;lia.
Qed.
End Qamt.
Module Qamu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qali QaQ QAr.
Open Scope N_scope.
Import Ast.
Import QN QT QU.
Import words.
Import Qalk Qali Qbe QRl Qsq.
Import Qams QamA Qalm.
Theorem YdnI {F}(s t:state 64 F)h hp out root sec live kinds(buf dst:word 64)ret region:code s=Yi ->Ya s(strlit "out")dst ->w2n dst=w2n buf+8 ->w2n buf+96<=dimword 64 ->YnN s h hp out root sec live kinds ->YhG s(w2n hp)region live kinds ->Y4b s h hp root sec live kinds(Y6q(w2n buf)96) ->evaluate(Yh guestFn_u256_to_be_min,s)=(Some(panSem.Return ret),t) ->exists len,ret=ValWord len/\w2n len<=32/\YnN t h hp out root sec live kinds/\YhG t(w2n hp)region live kinds/\ Y4b t h hp root sec live kinds(Y6q(w2n buf)96).
Proof.
intros C Dst Offset Cap Graph Zone Away Run.
destruct(YbEj s t dst ret C Dst ltac:(lia)Run)as(len&R&Size&G&Words).
exists len;split;[exact R|split;[exact Size|]].
exact(YdnG s t h hp out root sec live kinds region(w2n buf)96(w2n dst) (w2n len)_ _ Graph Zone Away ltac:(lia)ltac:(lia)G Words Run).
Qed.
Theorem YdnJ {F}(s t:state 64 F)h hp out root sec live kinds(buf dst len:word 64)ret region:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n len<=32 ->w2n dst=w2n buf+40 ->w2n buf+96<=dimword 64 ->YnN s h hp out root sec live kinds ->YhG s(w2n hp)region live kinds ->Y4b s h hp root sec live kinds(Y6q(w2n buf)96) ->evaluate(Yh guestFn_rlp_encode_bytes,s)=(Some(panSem.Return ret),t) ->exists k,ret=ValWord(n2w k) /\1<=k<=33/\YnN t h hp out root sec live kinds/\YhG t(w2n hp)region live kinds/\ Y4b t h hp root sec live kinds(Y6q(w2n buf)96).
Proof.
intros C Dst Narg Scalar Offset Cap Graph Zone Away Run.
destruct(YbEs s t dst len ret C Dst Narg ltac:(lia)ltac:(lia)Run)as(k&Width&R&G&Words).
exists k;split;[exact R|split;[lia|]].
exact(YdnG s t h hp out root sec live kinds region(w2n buf)96(w2n dst)k _ _ Graph Zone Away ltac:(lia)ltac:(lia)G Words Run).
Qed.
End Qamu.
Module Qamv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qali QaQ QAr Qaa.
Open Scope N_scope.
Import Ast.
Import QN QT QU.
Import lemmas.
Import extra.
Import panLang.
Import panProps.
Import Qalm Qr8 QeS SiteTracker Qaq QJ Qalk.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition local_v k:=Var Local(strlit k):exp 64.
Local Definition buf8:=Op asm.Add[local_v "vbuf";Const(n2w 8)]:exp 64.
Local Definition buf40:=Op asm.Add[local_v "vbuf";Const(n2w 8);Const(n2w 32)]:exp 64.
Local Example actual_encoder_args:allcalls(strlit "u256_to_be_min")replay=[[local_v "v";buf8]] /\ allcalls(strlit "rlp_encode_bytes")replay=[[buf40;buf8;local_v "n"]].
Proof. vm_compute;split;reflexivity. Qed.
Import QamA Qamu.
Theorem YdnK {F}(en s t last:state 64 F)q xs a als art val tail ys b bls brt ret h hp out root sec live kinds(buf:word 64)region:code en=Yi ->lreach replay en q s ->YJ q(strlit "u256_to_be_min")xs ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->YnN s h hp out root sec live kinds ->YhG s(w2n hp)region live kinds ->Y4b s h hp root sec live kinds(Y6q(w2n buf)96) ->QJ.entry_call s(strlit "u256_to_be_min")xs a als art ->evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->let bound:=set_var(strlit "n")val(set_locals(locals s)t)in lreach replay en tail bound ->YJ tail(strlit "rlp_encode_bytes")ys ->QJ.entry_call bound(strlit "rlp_encode_bytes")ys b bls brt ->evaluate(b,set_locals bls(dec_clock bound))=(Some(panSem.Return ret),last) ->exists bytes,1<=bytes<=33/\ret=ValWord(n2w bytes) /\YnN last h hp out root sec live kinds/\YhG last(w2n hp)region live kinds/\ Y4b last h hp root sec live kinds(Y6q(w2n buf)96).
Proof.
intros C At Here Buf Cap Graph Zone Away Enter Run bound Next Called Rlp Enc.
pose proof(Ydb _ _ _ _ C At)as Code;pose proof(Ydb _ _ _ _ C Next)as Cb.
pose proof(Ygi _ _ _ _ _ _ At Here)as X;rewrite(proj1 actual_encoder_args)in X;destruct X as[<-|[]].
pose proof(Ygi _ _ _ _ _ _ Next Called)as Y;rewrite(proj2 actual_encoder_args)in Y;destruct Y as[<-|[]].
assert(Decl:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
destruct(YdG s _ _ a als art _ _ _ 1%nat _ _ Code Enter Decl eq_refl eq_refl)as(dst& -> &E&D).
cbn[buf8 local_v eval OPT_MMAP]in E;rewrite Buf in E.
change(Some(ValWord(buf+(n2w 8+n2w 0))%w)=Some(ValWord dst))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
destruct(YdnI(set_locals als(dec_clock s))t h hp out root sec live kinds buf _ val region Code D(Yq buf 8 ltac:(lia))ltac:(lia)Graph Zone Away Run)as(len&V&Size&New&More&Safe).
assert(BufB:Ya bound(strlit "vbuf")buf)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(RD:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
destruct(YdG bound _ _ b bls brt _ _ _ 0%nat _ _ Cb Rlp RD eq_refl eq_refl)as(dst&B&Dest&Darg).
destruct(YdG bound _ _ b bls brt _ _ _ 2%nat _ _ Cb Rlp RD eq_refl eq_refl)as(n&_&Input&Narg).
change(FLOOKUP(locals bound)(strlit "n")=Some(ValWord n))in Input;rewrite Nb in Input;injection Input as<-.
cbn[buf40 local_v eval OPT_MMAP]in Dest;rewrite BufB in Dest.
change(Some(ValWord(buf+(n2w 8+(n2w 32+n2w 0)))%w)=Some(ValWord dst))in Dest.
rewrite(proj1 WORD_ADD_0),word_add_n2w in Dest;injection Dest as<-.
subst b;destruct(YdnJ(set_locals bls(dec_clock bound))last h hp out root sec live kinds buf _ len ret region Cb Darg Narg Size(Yq buf 40 ltac:(lia))ltac:(lia)New More Safe Enc)as(k&R&W&Result).
exists k;exact(conj W(conj R Result)).
Qed.
End Qamv.
Module Qamw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qamt Qamv Qalm QamF QamE Qca SiteTracker Qe0 QJ Qjy QU QQ QG QN QT Qaf QY Qali Qad Qalh Qalk Qae QxW Qlc Qf7 Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition dst8:=Op asm.Add[loc "vbuf";Const(n2w 8)].
Local Definition dst40:=Op asm.Add[loc "vbuf";Const(n2w 8);Const(n2w 32)].
Local Definition scalar_args:=[loc "v";dst8].
Local Definition string_args:=[dst40;dst8;loc "n"].
Local Definition copy_args:=[loc "enc";Op asm.Add[loc "vbuf";Const(n2w 40)];loc "w"].
Definition storage_insert_site:prog 64:=Call(Some(None,None))(strlit "mpt_set") [loc "mpt";RField 1(loc "e");Const(n2w 32);loc "enc";loc "w"].
Local Definition copy_site:=Call(Some(None,None))(strlit "memcpy")copy_args.
Local Definition alloc_site:=DecCall(strlit "enc")One(strlit "alloc")[Const(n2w 40)](Seq copy_site storage_insert_site).
Local Definition string_site:=DecCall(strlit "w")One(strlit "rlp_encode_bytes")string_args alloc_site.
Local Definition scalar_site:=DecCall(strlit "n")One(strlit "u256_to_be_min")scalar_args string_site.
Local Definition scalar_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min")|_=>false end.
Local Definition insert_mark(p:prog 64):=match p with|Call _ f[Var Local key;_;_;Var Local buf;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(key=strlit "mpt") &&bool_decide(buf=strlit "enc") |_=>false end.
Local Example insert_in_scalar:inside_mark scalar_mark insert_mark replay=true/\ List.filter scalar_mark(subs replay)=[scalar_site].
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma matched_binding {F} root(en s caller:state 64 F)key sh f args tail:lreach root en(DecCall key sh f args tail)s ->lreach(DecCall key sh f args tail)s storage_insert_site caller ->exists a ls rt val t,QJ.entry_call s f args a ls rt/\ evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\ let bound:=set_var key val(set_locals(locals s)t)in lreach root en tail bound/\lreach tail bound storage_insert_site caller.
Proof.
intros At Route;destruct(lreach_first _ _ _ _ Route)as[(Bad&_)|(q&u&Edge&Next)];[discriminate Bad|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Local Example alloc40_checked:forallb(YaD(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)writer_family)(functions guestAst)=true/\ forallb(YaD(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QamA.
Theorem YdnL {F}(start en s caller:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en scalar_site s ->lreach scalar_site s storage_insert_site caller ->forall h hp out root sec live kinds(buf:word 64)region,Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->YnN s h hp out root sec live kinds ->YhG s(w2n hp)region live kinds ->Y4b s h hp root sec live kinds(Y6q(w2n buf)96) ->exists bytes,1<=bytes<=33/\Ya caller(strlit "enc")hp/\Ya caller(strlit "w")(n2w bytes) /\ Ya caller(strlit "mpt")h/\YnN caller h(Yac hp(n2w 40))out root sec live kinds/\ YhG caller(w2n(Yac hp(n2w 40)))region live kinds/\ YB1(Yac hp(n2w 40))h kinds live hp(n2w bytes).
Proof.
intros Map Base Visit At Route;intros h hp out root sec live kinds buf region Mpt Buf Cap Graph Zone Away.
destruct(matched_binding _ _ _ _ _ _ _ _ _ At Route)as(a&als&art&val&t&Scalar&Run&Bound&Next).
destruct(matched_binding _ _ _ _ _ _ _ _ _ Bound Next)as(b&bls&brt&rv&z&Rlp&Enc&BufAt&Tail).
destruct(matched_binding _ _ _ _ _ _ _ _ _ BufAt Tail)as(c&cls&crt&ptr&u&Alloc&Returns&Pair&ToSet).
destruct(lreach_seq _ _ _ _ _ ToSet)as[(Bad&_)|[Wrong|(v&Copied&Final)]];[discriminate Bad| |].
{ pose proof(lreach_plain _ _ _ _ _ _ Wrong)as Bad;discriminate Bad. }
destruct(call_none _ _ _ _ Copied)as(cb&cs&ct&cv&last&Copy&CopyRun& ->).
destruct(YGb _ _ _ _ _ _ Final)as(_& ->).
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
destruct(YdnK en s t z scalar_site scalar_args a als art val string_site string_args b bls brt rv h hp out root sec live kinds buf region Code At(conj eq_refl eq_refl)Buf Cap Graph Zone Away Scalar Run Bound(conj eq_refl eq_refl)Rlp Enc)as(n&Size&R&New&More&Safe).
set(st:=set_var(strlit "w")rv(set_locals(locals(set_var(strlit "n")val(set_locals(locals s)t)))z))in*.
pose proof(reached_trans _ _ _ _ _ _ Visit(Y8 _ _ _ _ BufAt))as Actual.
destruct alloc40_checked as(W&I).
destruct(YCP _ W I eq_refl eq_refl eq_refl start st alloc_site Map Base eq_refl Actual)as(real&Ptr&_&Limit&Align).
pose proof(proj1 New)as Heap;change(Yn st hp)in Heap;unfold Yn in Heap;rewrite Heap in Ptr;injection Ptr as<-.
assert(Len:Ya st(strlit "w")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,R;reflexivity).
destruct(YdnH st u last h hp out root sec live kinds c cls crt ptr copy_args cb cs ct cv n region(YN _ _(proj1 Map)_ _ Actual)Limit Align Size Len New More Alloc Returns eq_refl eq_refl Copy CopyRun)as(Ptr&GraphEnd&RegionEnd&Value).
exists n;split;[exact Size|split;[|split;[|split;[|exact(conj GraphEnd(conj RegionEnd Value))]]]].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ptr;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- unfold st,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact Mpt.
Qed.
Theorem YdnM {F}(start en caller:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en storage_insert_site caller ->exists s,lreach replay en scalar_site s/\ forall h hp out root sec live kinds(buf:word 64)region,Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->YnN s h hp out root sec live kinds ->YhG s(w2n hp)region live kinds ->Y4b s h hp root sec live kinds(Y6q(w2n buf)96) ->exists bytes,1<=bytes<=33/\Ya caller(strlit "enc")hp/\Ya caller(strlit "w")(n2w bytes) /\ Ya caller(strlit "mpt")h/\YnN caller h(Yac hp(n2w 40))out root sec live kinds/\ YhG caller(w2n(Yac hp(n2w 40)))region live kinds/\ YB1(Yac hp(n2w 40))h kinds live hp(n2w bytes).
Proof.
intros Map Base Visit Site.
destruct(Y5H scalar_mark insert_mark replay en caller storage_insert_site(proj1 insert_in_scalar)Site eq_refl)as(q&s&Mark&At&Route).
assert(Seen:List.In q(List.filter scalar_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj2 insert_in_scalar)in Seen;destruct Seen as[<-|[]].
exists s;split;[exact At|exact(YdnL start en s caller Map Base Visit At Route)].
Qed.
End Qamw.
Module Qamx.
Import Base.
Import words.
Import panSem.
Import QaQ Qalk Qalm Qami QamZ QamA.
Open Scope N_scope.
Theorem YdnN {F}(s t:state 64 F)h hp top next root sec live kinds more ks r buf size lo:Y4b s h hp root sec live kinds(Y6q buf size) ->w2n h+16<=buf ->buf+size<=w2n top ->Ydmk top live kinds next more ks ->YhG t(w2n next)(OutsideInterval lo(w2n h)(buf+size))more ks ->Y4b t h next r sec more ks(Y6q buf size).
Proof.
intros(Nodes&Hdr&_)Base Fit(_&Same&Born)Paths;split;[|split;[exact Hdr|]].
- intros a(n&In&Low&High)W;destruct(Born n In)as[Old|New].
+apply(Nodes a);[exists n;rewrite<-(proj2(Same n Old));auto|exact W].
+destruct W as(_&End);lia.
- intros a In(L&R);destruct(YdlZ _ _ _ _ _ _ _ _ Paths In)as(_&Cases);lia.
Qed.
End Qamx.
Module Qamy.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamw Qamm Qamx Qali QamA QGF Qalk Qalm Qad QU QJ SiteTracker QQ QG QY QT.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qamn.
Theorem YdnO {F}(start en s caller last:state 64 F)body ls rt ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en Qamw.scalar_site s ->lreach Qamw.scalar_site s storage_insert_site caller ->lreach replay en storage_insert_site caller ->QJ.entry_call caller(strlit "mpt_set") [Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Var Local(strlit "enc");Var Local(strlit "w")]body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->forall h hp out root sec live kinds(buf:word 64)low,let end_:=w2n buf+96 in let region:=OutsideInterval low(w2n h)end_ in Yg2 out<=low ->low<=w2n hp ->(forall n,live n ->low<=w2n n) ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->end_<dimword 64 ->w2n h+16<=w2n buf ->end_<=w2n hp ->YnN s h hp out root sec live kinds ->YhG s(w2n hp)region live kinds ->Y4b s h hp root sec live kinds(Y6q(w2n buf)96) ->exists next r more ks,end_<=w2n next/\YnN last h next out r sec more ks/\ YhG last(w2n next)region more ks/\(forall n,more n ->low<=w2n n) /\Y4b last h next r sec more ks(Y6q(w2n buf)96).
Proof.
intros M B Outer Scalar Route At Enter Run h hp out root sec live kinds buf low end_ region Bound Below Nodes H Buf Cap Room Fit Graph Paths Away.
destruct(YdnL start en s caller M B Outer Scalar Route h hp out root sec live kinds buf region H Buf Cap Graph Paths Away)as(bytes&Width&Ptr&Len&Handle&New&Zone&Payload).
set(top:=Yac hp(n2w 40))in*.
destruct(Ydmz top h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Payload)as(Pnz&Lnz&Ext).
pose proof(reached_trans _ _ _ _ _ _ Outer(Y8 _ _ _ _ At))as Site.
destruct(Ydmx start caller last(Some(None,None))(strlit "mpt") (RField 1(Var Local(strlit "e")))(Const(n2w 32))(strlit "enc")(strlit "w")body ls rt ret h top out root sec live kinds hp(n2w bytes)end_ low Bound ltac:(lia)M B Site Enter Run Handle Ptr Len Pnz Lnz Payload New ltac:(unfold end_;lia)ltac:(lia)Zone)as(next&r&more&ks&End&Safe&Grown).
exists next,r,more,ks;split;[pose proof(proj1 Grown);lia|split;[exact End|split;[exact Safe|split;[|]]]].
{ intros n In;destruct(proj2(proj2 Grown)n In);[auto|lia]. }
exact(YdnN s last h hp top next root sec live kinds more ks r(w2n buf)96 low Away Room ltac:(change(end_<=w2n top);lia)Grown Safe).
Qed.
End Qamy.
Module Qamz.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qamy Qamw QJ SiteTracker QQ QG QN QT Qali QamA QGF Qalk Qalm QU QaZ Qjy Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation scalar:=Qamw.scalar_site.
Import Qamo.
Definition YdnP {F}(s:state 64 F)h out sec(buf:word 64):Prop:=exists hp root live kinds,w2n buf+96<=w2n hp/\YnN s h hp out root sec live kinds/\ YhG s(w2n hp)(OutsideInterval(Yg2 out)(w2n h)(w2n buf+96))live kinds/\ Y4b s h hp root sec live kinds(Y6q(w2n buf)96).
Definition YdnQ {F}(s:state 64 F)h out sec(buf:word 64)(low:N):Prop:=exists hp root live kinds,w2n buf+96<=w2n hp/\YnN s h hp out root sec live kinds/\(forall n,live n ->low<=w2n n) /\ YhG s(w2n hp)(OutsideInterval low(w2n h)(w2n buf+96))live kinds/\ Y4b s h hp root sec live kinds(Y6q(w2n buf)96).
Theorem YdnR {F}(start en s t:state 64 F)h out sec buf low:Yg2 out<=low ->low<=w2n h ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en scalar s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->YdnQ s h out sec buf low ->evaluate(scalar,s)=(None,t) ->YdnQ t h out sec buf low.
Proof.
intros Bound Start M B Outer At H Buf Cap Room(hp&root&live&kinds&Fit&Graph&Nodes&Paths&Away)Run.
destruct(Ydn0 _ _ _ _ _ _ _ Run)as(u&a&E1&R1& ->).
destruct(Ydn0 _ _ _ _ _ _ _ R1)as(v&b&E2&R2& ->).
destruct(Ydn0 _ _ _ _ _ _ _ R2)as(w&c&E3&R3& ->).
destruct(Ya5 _ _ _ _ R3)as(caller&Copy&Setter).
destruct(call_none _ _ _ _ Setter)as(body&ls&rt&ret&last&Enter&Exec& ->).
pose proof(l_seqr _ storage_insert_site _ _ Copy)as E4.
assert(Route:lreach scalar s storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|exact E1]|exact E2]|exact E3]|exact E4]).
assert(Site:lreach replay en storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[exact At|exact E1]|exact E2]|exact E3]|exact E4]).
destruct(YdnO start en s caller last body ls rt ret M B Outer At Route Site Enter Exec h hp out root sec live kinds buf low Bound ltac:(lia)Nodes H Buf Cap Room Fit Graph Paths Away)as(next&r&more&ks&Limit&End&Safe&Still&Clear).
exists next,r,more,ks;exact(conj Limit(conj End(conj Still(conj Safe Clear)))).
Qed.
Theorem YdnS {F}(start en s t:state 64 F)h out sec buf:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en scalar s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->YdnP s h out sec buf ->evaluate(scalar,s)=(None,t) ->YdnP t h out sec buf.
Proof.
intros M B Outer At H Buf Cap Room(hp&root&live&kinds&Fit&Graph&Paths&Away)Run.
pose proof Graph as(_&_&_&Low&Nodes&_).
destruct(YdnR start en s t h out sec buf(Yg2 out) (N.le_refl _)Low M B Outer At H Buf Cap Room(ex_intro _ hp(ex_intro _ root(ex_intro _ live(ex_intro _ kinds(conj Fit(conj Graph(conj Nodes(conj Paths Away))))))))Run)as(next&r&more&ks&Limit&End&_&Safe&Clear).
exists next,r,more,ks;exact(conj Limit(conj End(conj Safe Clear))).
Qed.
End Qamz.
Module Qan0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qamo Qamz Qamw QJ Qaf SiteTracker QQ QG QN QT QeS QbC Qc0 Qab Qalc Qca Qe0 QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation scalar:=Qamw.scalar_site.
Local Definition var x:=Var Local(strlit x):exp 64.
Definition YdnT:=Call(Some(None,None))(strlit "mpt_set") [var "mpt";RField 1(var "e");Const(n2w 32);Const(n2w 0);Const(n2w 0)].
Local Definition YdnU(p:prog 64):=match p with|While(Cmp asm.Less(Var Local x)_)_=>bool_decide(x=strlit "pass")|_=>false end.
Definition Yva:=Eval vm_compute in List.hd Skip(List.filter YdnU(subs replay)).
Local Definition YdnV(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min") |Call _ f[_;_;_;Const _;Const _]=>bool_decide(f=strlit "mpt_set")|_=>false end.
Local Definition YdnW(p:prog 64):=match p with Skip|Assign Local _ _=>true|_=>YdnV p end.
Local Example pass_checked:normal_region_check YdnW YdhA Yva=true/\ (keeps_local(strlit "mpt")Yva&&nobind(strlit "mpt")Yva=true) /\ (keeps_local(strlit "vbuf")Yva&&nobind(strlit "vbuf")Yva=true) /\ List.filter YdnV(subs Yva)=[scalar;YdnT].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma lreach_compose {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros Start Tail;induction Tail;[exact Start|eapply lrs;eassumption]. Qed.
Local Lemma YdnX {F}(s t:state 64 F)h out sec buf:Yj t=Yj s ->YdnP s h out sec buf ->YdnP t h out sec buf.
Proof. intros E;change(YdnP(Yj s)h out sec buf ->YdnP(Yj t)h out sec buf);now rewrite E. Qed.
Theorem YdnY {F}(start en s:state 64 F)h out sec buf:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en Yva s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->YUA Yva s(fun st=>YdnP st h out sec buf)YdnT -> (forall p,YdnW p=true ->YUA Yva s(fun st=>YdnP st h out sec buf)p) /\ (forall key sh f args tail(st u:state 64 F),YdhA f=true ->lreach Yva s(DecCall key sh f args tail)st ->lchild(DecCall key sh f args tail)st tail u ->YdnP st h out sec buf ->YdnP u h out sec buf).
Proof.
intros M B Outer Visit H Buf Cap Room Delete;destruct pass_checked as(Check&MH&VH&Leaves).
split.
- intros p Leaf st t At Own Run;destruct(YdnV p)eqn:Mark.
2:{ destruct p;cbn[YdnW]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate.
- rewrite evaluate_eqn in Run;injection Run as<-;exact Own.
- destruct v;try discriminate;destruct(Yc5 _ _ _ _ Run)as(x&_& ->);exact Own. }
assert(Hit:List.In p(List.filter YdnV(subs Yva)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite Leaves in Hit;destruct Hit as[<-|[<-|[]]];[|exact(Delete _ _ At Own Run)].
apply(YdnS start en st t h out sec buf M B Outer(lreach_compose _ _ _ _ _ _ Visit At));[| |exact Cap|exact Room|exact Own|exact Run].
*unfold Ya;rewrite(YjI _ _ _ _ _ MH At);exact H.
*unfold Ya;rewrite(YjI _ _ _ _ _ VH At);exact Buf.
- intros key sh f args tail st u Reader At Edge Own;inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>destruct Enter as(vs&_&Lookup&_)end.
pose proof(Ydb _ _ _ _(Ydb _ _ _ _(YN _ _(proj1 M)_ _ Outer)Visit)At)as C.
rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _=>pose proof(Qalc.YdhD f Reader vs p ls _ Lookup(set_locals ls(dec_clock st))z _ C R)as Eq end.
apply(YdnX st _ h out sec buf);[exact Eq|exact Own].
Qed.
Local Example scalar_continuation_clear:List.filter YdnV(subs Qamw.string_site)=[].
Proof. vm_compute;reflexivity. Qed.
Theorem YdnZ {F}(start en s caller:state 64 F)h out sec buf p:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en Yva s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->YUA Yva s(fun st=>YdnP st h out sec buf)YdnT ->YdnP s h out sec buf ->lreach Yva s p caller ->YdnV p=true ->YdnP caller h out sec buf.
Proof.
intros M B Outer Visit H Buf Cap Room Delete Init At Mut.
destruct(YdnY start en s h out sec buf M B Outer Visit H Buf Cap Room Delete)as(Atomic&Bind).
destruct(Ydn2 Yva s(fun st=>YdnP st h out sec buf)YdnW YdhA(fun a b=>YdnX a b h out sec buf)Atomic Bind p caller(proj1 pass_checked)Init At)as[(_&Done)|(q&u&Leaf&Reach&Own&Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(next&v&Edge&Route)];[exact Own|].
destruct(YdnV q)eqn:Mark.
- assert(Hit:List.In q(List.filter YdnV(subs Yva)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite(proj2(proj2(proj2 pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];inversion Edge;subst.
assert(Seen:List.In p(List.filter YdnV(subs Qamw.string_site)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|exact Mut]).
rewrite scalar_continuation_clear in Seen;contradiction.
- destruct q;cbn[YdnW]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate;inversion Edge.
Qed.
End Qan0.
Module Qan1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qall Qr8 Qalk Qalm Qali Qad Qae QJ SiteTracker QU QG QY QxW Qlc Qmo Qf7 QQ QN QT Qaf Qav.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Opaque evaluate Yi.
Local Definition Ydna tail:=DecCall(strlit "vbuf")One(strlit "alloc")[Const(n2w 96:word 64)]tail.
Local Definition Ydnb(p:prog 64):=match p with|DecCall x _ f _ _=>bool_decide(x=strlit "vbuf") &&bool_decide(f=strlit "alloc")|_=>false end.
Local Example buffer_checked:forallb(YaD Ydnb writer_family)(functions guestAst)=true/\ forallb(YaD Ydnb Ykd)(functions guestAst)=true/\ excludes_site Ydnb Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example alloc_decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Import QamA QamB.
Theorem Ydnc {F}(start en s t:state 64 F)tail a ls rt val:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en(Ydna tail)s ->QJ.entry_call s(strlit "alloc")[Const(n2w 96)]a ls rt ->evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) ->let bound:=set_var(strlit "vbuf")val(set_locals(locals s)t)in exists hp,Yn s hp/\forall h out root sec live kinds,YnN s h hp out root sec live kinds ->Ya s(strlit "mpt")h ->forall region,YhG s(w2n hp)region live kinds ->Ya bound(strlit "mpt")h/\Ya bound(strlit "vbuf")hp/\w2n hp+96<dimword 64/\ YnN bound h(Yac hp(n2w 96))out root sec live kinds/\ w2n hp+96<=w2n(Yac hp(n2w 96)) /\YhG bound(w2n(Yac hp(n2w 96)))region live kinds/\ Y4b bound h(Yac hp(n2w 96))root sec live kinds(Y6q(w2n hp)96).
Proof.
intros M Base Visit At Enter Run bound.
pose proof(reached_trans _ _ _ _ _ _ Visit(Y8 _ _ _ _ At))as Reach.
destruct buffer_checked as(W&I&Init).
destruct(YCP Ydnb W I Init eq_refl eq_refl start s(Ydna tail)M Base eq_refl Reach)as(hp&Heap&_&Lim&Al).
exists hp;split;[exact Heap|];intros h out root sec live kinds G Handle region Zone.
pose proof(YN _ _(proj1 M)_ _ Reach)as C.
destruct(YdG s _ _ a ls rt _ _ _ 0%nat _ _ C Enter alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as<-.
set(z:=set_locals ls(dec_clock s))in*.
destruct(Ydij z t h hp out root sec live kinds _ val C Lim Narg G Run)as(Ptr&Fit&New&_).
destruct(Ydik z t h hp out root sec live kinds _ val C Lim Al Narg G Run)as(Nodes&Hdr&Paths).
split;[unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Handle|].
split;[unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ptr;reflexivity|].
split;[change(w2n hp<=w2n Yy)in Lim;assert(w2n Yy+96<dimword 64)by(vm_compute;reflexivity);lia|].
split;[exact New|split;[exact Fit|split]].
- destruct G as(_&_&_&_&_&_&Blocks&_).
destruct(Yd8 z t _ val C Narg Run)as(base&_&_&_&_&Mem&_).
refine(Ydkj s bound h hp _ out root sec live kinds region(fun _=>False)Blocks Zone _ _ New).
+intros addr _;exact(f_equal(fun m=>m addr)Mem).
+intros addr _ Bad;exact Bad.
- split;[intros addr In(Overlap&_);exact(Nodes addr In Overlap)|split].
+intros addr In(Overlap&_);exact(Hdr addr In Overlap).
+intros addr In(Overlap&_);exact(Paths addr In Overlap).
Qed.
End Qan1.
Module Qan2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qan0 Qamw Qan1 QJ SiteTracker QamF Qca Qe0 QT.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition Ydnd:=[loc "nodedb";loc "old_root";Const(n2w 1)].
Definition Ydne(p:prog 64):=match p with|While _ _=>Qan0.YdnU p|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min") |Call _ f(Var Local m::_)=>bool_decide(f=strlit "mpt_set") &&bool_decide(m=strlit "mpt") |_=>false end.
Local Definition Ydnf(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "mpt")|_=>false end.
Local Definition Ydng:=Eval vm_compute in List.hd Skip(List.filter Ydnf(subs replay)).
Local Definition Ydnh:=match Ydng with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq _ q)))=>q|_=>Skip end.
Local Definition Ydni:=Seq Yva Ydnh.
Local Definition Ydnj:=Dec(strlit "pass")One(Const(n2w 0))Ydni.
Definition Ydnk:=DecCall(strlit "vbuf")One(strlit "alloc")[Const(n2w 96)]Ydnj.
Definition Y8W:=DecCall(strlit "mpt")One(strlit "mpt_from_witness")Ydnd Ydnk.
Local Example actual_storage_region:inside_mark Ydnf Ydne replay=true/\ List.filter Ydnf(subs replay)=[Y8W] /\List.filter Ydne(subs Ydnh)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma Ydnl {F} root(en s caller:state 64 F)target key sh f args tail:Ydne target=true ->lreach root en(DecCall key sh f args tail)s ->lreach(DecCall key sh f args tail)s target caller ->Ydne(DecCall key sh f args tail)=false ->exists body ls rt v z,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ let u:=set_var key v(set_locals(locals s)z)in lreach root en tail u/\lreach tail u target caller.
Proof.
intros M At Path Bad;destruct(lreach_first _ _ _ _ Path)as[(E&_)|(q&u&Edge&Tail)];[congruence|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Theorem Ydnm {F}(en caller:state 64 F)p:lreach replay en p caller ->Ydne p=true ->exists s body ls rt hval z,lreach replay en Y8W s/\QJ.entry_call s(strlit "mpt_from_witness")Ydnd body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return hval),z) /\ let u:=set_var(strlit "mpt")hval(set_locals(locals s)z)in exists a als art val t,lreach replay en Ydnk u/\QJ.entry_call u(strlit "alloc")[Const(n2w 96)]a als art/\ evaluate(a,set_locals als(dec_clock u))=(Some(panSem.Return val),t) /\ let loop_start:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")val(set_locals(locals u)t))in lreach replay en Yva loop_start/\lreach Yva loop_start p caller.
Proof.
intros Site Target.
destruct(Y5H Ydnf Ydne replay en caller p(proj1 actual_storage_region)Site Target)as(q&s&Mark&At&Path).
assert(Seen:List.In q(List.filter Ydnf(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 actual_storage_region))in Seen;destruct Seen as[<-|[]].
destruct(Ydnl _ _ _ _ _ _ _ _ _ _ Target At Path eq_refl)as(b&bls&brt&hv&z&Enter&Run&Buf&Next).
exists s,b,bls,brt,hv,z;split;[exact At|split;[exact Enter|split;[exact Run|]]].
destruct(Ydnl _ _ _ _ _ _ _ _ _ _ Target Buf Next eq_refl)as(a&als&art&val&t&Open&Alloc&Pass&From).
exists a,als,art,val,t;split;[exact Buf|split;[exact Open|split;[exact Alloc|]]].
destruct(lreach_first _ _ _ _ From)as[(-> &_)|(q&st&Edge&Rest)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ Pass Edge)as Pair;inversion Edge;subst.
match goal with Eq:eval _(Const _) =Some _|- _=>cbn[eval]in Eq;injection Eq as<- end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Inside|(v&Done&Wrong)]];[discriminate Target| |].
- split;[exact(lrs _ _ _ _ _ _ Pair(l_seql _ _ _))|exact Inside].
- assert(Absent:List.In p(List.filter Ydne(subs Ydnh)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Wrong)|exact Target]).
rewrite(proj2(proj2 actual_storage_region))in Absent;contradiction.
Qed.
End Qan2.
Module Qan3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX.
Import QaM Qab.
Lemma Ydnn {F}(s t:state 64 F)f args ret:evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->exists pc ls rt z,QJ.entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) /\ memory t=memory z/\globals t=globals z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as -> <-].
exists pc,ls,rt,z;split;[exists vs;exact(conj A(conj L C))|exact(conj Run(conj eq_refl eq_refl))].
Qed.
End Qan3.
Module Qan4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qan3 QaNX QaNY Qwp Qnj QQ QT QN QJ Qak Qar Qad QaS Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ydno {F}(s t:state 64 F)hp fp sp ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(Yh guestFn_mpt_from_witness,s)=(Some(panSem.Return ret),t) ->YaJ(w2n hp)(globals t) /\ forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Map Arena Order Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&body&ls&sh&value&mid&last&Args&Lookup&Decode&Tail& ->).
assert(Decoder:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Decoder Lookup)as ->.
set(enter:=set_locals ls(dec_clock s))in Decode.
destruct(YcRa enter mid hp fp sp value Map Arena Order Decode)as(next&Next&Grow&Limit).
assert(Decoded:forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory mid a=memory s a).
{ intros a Low High;apply(YcRZ enter mid hp fp sp value a Map Arena Order Decode High).
intro Bad;rewrite Bad in Low;change(88<=24)in Low;lia. }
destruct(Ydnn _ _ _ _ _ Tail)as(pc&pars&rt&final&Enter&Make&Memory&Globals).
destruct Enter as(args&_&Found&_).
assert(C:code mid=Yi).
{ exact(proj1(YI _ _ _ _ Decode Map)). }
change(lookup_code(code mid)(strlit "mpt_new")args=Some(pc,(pars,rt)))in Found.
rewrite C in Found.
assert(Constructor:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
destruct(Ybjt Yi(strlit "mpt_new") (strlit "root_node") (strlit "secured") (Yh guestFn_mpt_new)One args pc pars rt ltac:(discriminate)Constructor Found)as(-> &root&secured&Root&Secured).
lazymatch type of Make with evaluate(_,?z)=_=>set(init:=z)in*end.
destruct(YcGH init final next root secured ret C Next Limit Root Secured Make)as((_&Room&Max&Field&Frame) &_).
split.
- change(YaJ(w2n hp)(globals last)).
rewrite Globals,Field;exists(Yac next(n2w 16));split;[rewrite FLOOKUP_UPDATE;reflexivity|lia].
- intros a Above Below;change(memory last a=memory s a).
rewrite Memory,Frame;[exact(Decoded a Above Below)|left;lia].
Qed.
End Qan4.
Module Qan5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SiteTracker Qe0 QsI QeS Qaq QJ QU QEV Qfn QT Qc0.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition replay_scope:=Yh guestFn_compute_state_root.
Definition Ydnp:=match replay_scope with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _ q)))=>q|_=>panLang.Skip end.
Local Definition Ydnq:=match Ydnp with Dec _ _ _ q=>q|_=>panLang.Skip end.
Local Example replay_registry_binding_shape:Ydnp=Dec(strlit "nodedb")One(panLang.Load One(YRF(strlit "ws")(n2w 0)))Ydnq.
Proof. reflexivity. Qed.
Local Example replay_preserves_nodedb:keeps_local(strlit "nodedb")Ydnq&&nobind(strlit "nodedb")Ydnq=true.
Proof. vm_compute;reflexivity. Qed.
Local Ltac impossible_replay_constructor Call:=cbn[YJ]in Call;first[contradiction|destruct Call as[Name _];discriminate Name].
Local Ltac replay_prefix_edge Path Prefix At Rest Call:=let Eq:=fresh "Head" in let q:=fresh "next" in let u:=fresh "state" in let Edge:=fresh "Edge" in destruct(lreach_first _ _ _ _ Path)as[(Eq&_)|(q&u&Edge&Rest)]; [rewrite Eq in Call;impossible_replay_constructor Call|];pose proof(lrs _ _ _ _ _ _ Prefix Edge)as At;inversion Edge;subst;clear Path Edge.
Theorem Ydnr {F}(en site:state 64 F)q args:lreach replay_scope en q site ->YJ q(strlit "mpt_from_witness")args ->exists gate,lreach replay_scope en Ydnp gate/\ forall ws db,eval gate(YRF(strlit "ws")(n2w 0))=Some(ValWord ws) ->memory gate ws=panSem.Word db ->Ya site(strlit "nodedb")db.
Proof.
intros Path Call.
pose proof(lr0 replay_scope en)as At0.
cbn[replay_scope Yh guestFn_compute_state_root body]in Path.
replay_prefix_edge Path At0 At1 Path1 Call.
replay_prefix_edge Path1 At1 At2 Path2 Call.
replay_prefix_edge Path2 At2 At3 Path3 Call.
replay_prefix_edge Path3 At3 At4 Path4 Call.
lazymatch type of Path4 with lreach _ ?gate _ _=>exists gate;split;[exact At4|];change(lreach Ydnp gate q site)in Path4 end.
rewrite replay_registry_binding_shape in Path4.
destruct(lreach_dec _ _ _ _ _ _ _ Path4)as[(Eq&_)|(value&LoadedValue&Tail)].
{ rewrite Eq in Call;impossible_replay_constructor Call. }
intros ws db Address Registry.
destruct(Y0j _ _ _ _ Address LoadedValue)as(w& -> &Cell).
rewrite Registry in Cell;injection Cell as<-.
unfold Ya.
rewrite(YjI _ _ _ _ _ replay_preserves_nodedb Tail).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qan5.
Module Qan6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qan5 QalZ QaEj SiteTracker Qe0 QsI QeS Qc0 QU Qag QaNU Qfn Qam QJ QN QT Qae Qad QQ Qak Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition Ydns(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nodedb")|_=>false end.
Local Definition Ydnt:=match Ydnp with Dec _ _ _ q=>q|_=>panLang.Skip end.
Local Example registry_tail_keeps_key:keeps_local(strlit "nodedb")Ydnt&&nobind(strlit "nodedb")Ydnt=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Ydnu {F}(s t:state 64 F):lreach Ydnp s Ydnp t ->t=s.
Proof.
intro Path.
change(lreach(Dec(strlit "nodedb")One(panLang.Load One(YRF(strlit "ws")(n2w 0)))Ydnt)s Ydnp t)in Path.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(_& ->)|(v&_&Tail)];[reflexivity|].
lazymatch type of Tail with lreach _ ?entry _ _=>assert(All:forall p u,lreach Ydnt entry p u ->keeps_local(strlit "nodedb")p&&nobind(strlit "nodedb")p=true)end.
{ intros p u Trace;induction Trace as[|q x p y Rest IH Edge];[exact registry_tail_keeps_key|].
exact(proj1(YdOO _ _ _ _ _ IH Edge)). }
pose proof(All _ _ Tail)as Q;vm_compute in Q;discriminate Q.
Qed.
Local Ltac not_registry Eq:=let E:=fresh "NotRegistry" in pose proof(f_equal Ydns Eq)as E;vm_compute in E;discriminate E.
Theorem Ydnv {F}(en gate:state 64 F)hp:mapped en ->Yn en hp ->w2n hp<=w2n Yy ->lreach(Yh guestFn_compute_state_root)en Ydnp gate ->FLOOKUP(globals gate)(strlit "ws")=FLOOKUP(globals en)(strlit "ws") /\ forall a,w2n a+8<=w2n hp ->memory gate a=memory en a.
Proof.
intros Map Heap Limit Path.
cbn[Yh guestFn_compute_state_root body]in Path.
destruct(YmD _ _ _ _ _ _ _ _ Path)as[(Eq&_)|(p&ls&rt&val&finish&Entry&Copy&_&Tail)];[not_registry Eq|].
destruct Entry as(args&_&Lookup&_).
assert(CopyDecl:FLOOKUP Yi(strlit "htab_copy")=Some([(strlit "t",One)],(Yh guestFn_htab_copy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)CopyDecl Lookup)as ->.
destruct(Ydh2(set_locals ls(dec_clock en))finish hp val Map Heap Limit Copy)as(next& -> &Hp& (Gap&Max) &CopyKey&CopyWords).
set(copied:=set_var(strlit "cache")(ValWord hp)(set_locals(locals en)finish))in*.
change(Yn copied next)in Hp.
assert(Mc:mapped copied)by exact(YI _ _ _ _ Copy Map).
destruct(YmD _ _ _ _ _ _ _ _ Tail)as[(Eq&_)|(q&ls' &rt' &v&last&Allocation&New&_&Rest)];[not_registry Eq|].
destruct Allocation as(vs&_&Look&_).
assert(NewDecl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mc)NewDecl Look)as ->.
pose proof(Ybo2(set_locals ls'(dec_clock copied))last next v Mc Hp Max New)as NewWords.
pose proof(Yao _ _ world_state_unchanged_by_tables(Yh guestFn_htab_new,set_locals ls'(dec_clock copied))(proj1 Mc)ltac:(vm_compute;reflexivity)_ _ New)as NewKey.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Eq&_)|(sw&_&AtSw)];[not_registry Eq|].
destruct(lreach_dec _ _ _ _ _ _ _ AtSw)as[(Eq&_)|(aw&_&AtAw)];[not_registry Eq|].
pose proof(Ydnu _ _ AtAw)as ->.
change(FLOOKUP(globals last)(strlit "ws")=FLOOKUP(globals en)(strlit "ws") /\ forall a,w2n a+8<=w2n hp ->memory last a=memory en a).
split.
- rewrite NewKey;exact(CopyKey(strlit "ws")ltac:(discriminate)).
- intros a Above;rewrite NewWords by lia;exact(CopyWords a Above).
Qed.
Theorem Ydnw {F}(en site:state 64 F)q args hp ws db:mapped en ->Yn en hp ->w2n hp<=w2n Yy ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->memory en ws=panSem.Word db ->w2n ws+8<=w2n hp ->lreach(Yh guestFn_compute_state_root)en q site ->YJ q(strlit "mpt_from_witness")args ->Ya site(strlit "nodedb")db.
Proof.
intros Map Heap Limit Ws Db Fit At Here.
destruct(Ydnr en site q args At Here)as(gate&Path&Registry).
destruct(Ydnv en gate hp Map Heap Limit Path)as(Keys&Words).
apply(Registry ws db).
- change(eval gate(YfP(strlit "ws")0)=Some(ValWord ws)).
pose proof(YdQ gate _ ws 0 ltac:(now rewrite Keys))as Address.
rewrite(proj1 WORD_ADD_0)in Address;exact Address.
- rewrite Words by exact Fit;exact Db.
Qed.
End Qan6.
Module Qan7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qan6 QalW SiteTracker QeS Qe0 Qaq QJ Qaf QU QQ QT QN QMS QbX Qae Qad.
Local Opaque evaluate Yi.
Local Definition Ydnx(args:list(exp 64)):bool:=match args with|[Var Local key;_;Const secured]=>bool_decide(key=strlit "nodedb") &&bool_decide(secured=n2w 1) |_=>false end.
Local Example replay_args_checked:forallb Ydnx(allcalls(strlit "mpt_from_witness")(Yh guestFn_compute_state_root))=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Ydny args:Ydnx args=true ->exists root,args=[Var Local(strlit "nodedb");root;Const(n2w 1)].
Proof.
intro Check;unfold Ydnx in Check.
repeat match type of Check with context[match ?value with _=>_ end] =>destruct value;try discriminate Check end.
apply andb_true_iff in Check as(Key&Flag).
apply bool_decide_spec in Key,Flag;subst;eexists;reflexivity.
Qed.
Theorem Ydnz {F}(en site:state 64 F)q args body ls sh db:code site=Yi ->lreach(Yh guestFn_compute_state_root)en q site ->YJ q(strlit "mpt_from_witness")args ->Ya site(strlit "nodedb")db ->entry_call site(strlit "mpt_from_witness")args body ls sh ->body=Yh guestFn_mpt_from_witness/\ let replay:=set_locals ls(dec_clock site)in Ya replay(strlit "db")db/\Ya replay(strlit "secured")(n2w 1) /\ exists hash,Ya replay(strlit "root_hash")hash.
Proof.
intros Code Authority Here Db Enter.
pose proof(Ygi _ _ _ _ _ _ Authority Here)as Mentioned.
pose proof(proj1(forallb_forall _ _)replay_args_checked args Mentioned)as Scanned.
destruct(Ydny args Scanned)as(root& ->).
destruct Enter as(values&Eval&Lookup&Time).
cbn[OPT_MMAP eval]in Eval;rewrite Db in Eval.
destruct(eval site root)as[key|]eqn:E in Eval;[|discriminate Eval].
injection Eval as<-.
assert(Fn:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)], (Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Fn in Lookup.
destruct(_&&_)%bool eqn:Shape in Lookup;[|discriminate Lookup].
injection Lookup as<- <- _.
apply andb_true_iff in Shape as(_&Tests);apply bool_decide_spec in Tests.
cbn[List.map]in Tests.
destruct(YdKd _ _ _ _ Tests)as(a&t&Eq&First&Rest);injection Eq as<- <-.
destruct(YdKd _ _ _ _ Rest)as(b&u&Eq' &Middle&End).
injection Eq' as<- <-.
cbn[snd]in Middle.
destruct(YfI key(eq_sym Middle))as(hash& ->).
split;[reflexivity|cbn zeta].
unfold Ya;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|exists hash;reflexivity]].
Qed.
Open Scope N_scope.
Theorem Ydo0 {F}(en site:state 64 F)q args body ls sh hp ws db:mapped en ->Yn en hp ->w2n hp<=w2n Yy ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->memory en ws=panSem.Word db ->w2n ws+8<=w2n hp ->reached(Yh guestFn_compute_state_root)en q site ->YJ q(strlit "mpt_from_witness")args ->entry_call site(strlit "mpt_from_witness")args body ls sh ->let replay:=set_locals ls(dec_clock site)in body=Yh guestFn_mpt_from_witness/\ reached(Yh guestFn_compute_state_root)en body replay/\ Ya replay(strlit "db")db/\Ya replay(strlit "secured")(n2w 1) /\ exists hash,Ya replay(strlit "root_hash")hash.
Proof.
intros Map Heap Limit Ws Cell Fit Visit Here Enter.
pose proof(Ydgt en site q args(proj1 Map)Visit Here)as Local.
pose proof(Ydnw en site q args hp ws db Map Heap Limit Ws Cell Fit Local Here)as Registry.
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
destruct(Ydnz en site q args body ls sh db Code Local Here Registry Enter)as(Name&Db&Secured&Hash).
split;[exact Name|split;[|exact(conj Db(conj Secured Hash))]].
eapply reached_child;[exact Visit|].
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[eapply bound_run|eapply called_run];exact Enter.
Qed.
End Qan7.
Module Qan8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QiZ QT Qav QQ Qf2 Qac Qai Qcc Qf7 QdF QgV Qaq QJ QbK Qan4 QalX QY QN QG Qmo Qak Qar.
Open Scope N_scope.
Local Abbreviation replay:= (Yh guestFn_compute_state_root).
Local Abbreviation make_handle:= (Yh guestFn_mpt_from_witness).
Local Definition Ydo1(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_from_witness") |_=>false end.
Local Example witness_constructor_observers:forallb(YaD Ydo1 Ynx)(functions guestAst)=true/\ forallb(YaD Ydo1 Ykd)(functions guestAst)=true/\ excludes_site Ydo1 Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma Ydo2 {F}(start caller:state 64 F)site args lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start site caller ->lower<=clock caller ->YJ site(strlit "mpt_from_witness")args ->YZ caller.
Proof.
intros Map Base Standalone Saved Caller Low Here.
assert(Mark:Ydo1 site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct witness_constructor_observers as(A&I&M).
exact(Yld Ydo1 start caller site lower A I eq_refl eq_refl M ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)Map Base Standalone Saved Mark Caller Low).
Qed.
Local Example witness_constructor_decl:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(make_handle,One)) /\ YeU(strlit "mpt_from_witness")=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ydo3 {F}(start en fin:state 64 F)ws hi lower outcome q args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start replay en ->evaluate(replay,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->YJ q(strlit "mpt_from_witness")args ->YcR replay en(Yrt en ws hi)q(strlit "mpt_from_witness")args.
Proof.
intros Map Base Standalone Saved Scope Whole Low Hi Here caller body ls rt r last At Live Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Scope At)as Caller.
pose proof(path_mapped _ _ _ _ Map Caller)as Mc.
pose proof(Yxt _ _ _ _ At)as Time;rewrite Whole in Time.
destruct(Ydo2 start caller q args lower Map Base Standalone Saved Caller(N.le_trans _ _ _ Low Time)Here)as(hp&fp&sp&Pointers&Arena).
destruct(YcD caller last(strlit "mpt_from_witness")args body ls rt r(proj1 Mc)(proj2 witness_constructor_decl)Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&_&Lookup&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mc)(proj1 witness_constructor_decl)Lookup)as ->.
destruct(Live)as((top&Hp&Room) &Words).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord top))in Hp.
rewrite(proj1 Pointers)in Hp;injection Hp as<-.
destruct(Ydno(set_locals ls(dec_clock caller))last hp fp sp ret Mc Pointers Arena Run)as((next&Next&Grow&Limit) &Kept).
split;[exists next;split;[exact Next|lia]|].
intros a Above Below;rewrite Kept by lia;exact(Words a Above Below).
Qed.
End Qan8.
Module Qan9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QxQ QJ QT QU QQ Qd4 Qan Qar Qae QaS.
Open Scope N_scope.
Import QamY Qam3 QamU QGF QaWd Qr9 QWU QZs Qalf QAr QaNY QamX QFA.
Theorem Ydo4 {F}(start owner en t:state 64 F)ws lo hi hash ret:mapped en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yot start owner ws lo hi ->hi<=w2n ws -> (forall db,memory owner ws=panSem.Word db ->Ya en(strlit "db")db) ->Ya en(strlit "root_hash")hash ->YZ en ->YaJ(w2n ws)(globals en) ->memaddrs en=memaddrs owner ->be en=be owner -> (forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory en a=memory owner a) ->evaluate(Yh guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return ret),t) ->exists top kinds live root,ret=ValWord root/\YM2 t top live kinds/\YfX live root/\ Yxa t(w2n top)live kinds/\ forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) -> (forall n,live n ->Yg2 out<=w2n n) /\Yx5 t(Yg2 out)live kinds.
Proof.
intros M Low Room(Sponge&_&_&_&HashRoom&db&rows&count&Cell&Extent&Registry)Range Db Hash(hp&fp&sp&Arena&Order)Alloc Dom Byte Keep Run.
pose proof(proj1 Arena)as H;destruct Alloc as(top&Top&Fit&Cap);rewrite H in Top;injection Top as<-.
assert(Credit:YaJ(w2n ws)(globals en))by(exists hp;auto).
destruct(YdlX en t hp fp sp db hash rows count lo hi ret M Arena Order(Registry en Credit Dom Byte Keep)ltac:(lia)ltac:(lia) (Db db Cell)Hash Run)as(bound&kinds&live&root&Result&Final&Forest&Sep&In&Extras&Paths&CA).
destruct Final as(last&Hlast&Bd&Limit).
destruct(YcRa en t hp fp sp ret M Arena Order Run)as(other&Ho&Up&_).
unfold Yn in Ho;rewrite Hlast in Ho;injection Ho as<-.
exists last,kinds,live,root;split;[exact Result|split;[|split;[exact In|split;[exact(YdlR t _ _ live kinds Bd Paths)|]]]].
- apply(YdlP t hp bound last lo hi kinds live Forest Sep Extras Hlast Bd Up Limit Low ltac:(lia)ltac:(lia)).
exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
- intros out Bind;assert(Work:Yg2 out<=w2n hp)by(unfold Yg2;pose proof(HashRoom out Bind);lia).
split;[|exact(Ydju t _ _ live kinds Work CA)].
intros node Member;destruct(Sep node Member)as[Bad|Above];[destruct(kinds node);cbn[Yc6]in Bad;lia|lia].
Qed.
End Qan9.
Module QanA.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QJ QT QU QQ Qad Qae.
Open Scope N_scope.
Import QamY Qam3 QamU Qali QGF QaWd Qr9 QWU QZs Qalf QAr.
Import alignment.
Import QFA Qwp Qalg QaQ Qaa QlV.
Lemma Ydo5 {F}(s t:state 64 F)(h:word 64)live kinds:YjO(w2n h)live kinds ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a<w2n h ->memory t a=memory s a) ->Yxa s(w2n h)live kinds ->Yxa t(w2n h)live kinds.
Proof.
intros Blocks D Be Keep Paths n In Pb;destruct(Paths n In Pb)as(key&len&P&L&Slice&Dj).
pose proof(proj1 Blocks n In)as Fit;pose proof(w2n_lt h)as Lim.
assert(Big:48<=Yc6(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
exists key,len;rewrite !Keep by(rewrite Yq by lia;lia);split;[exact P|split;[exact L|split;[|exact Dj]]].
destruct Slice as[Z|(Bound&Read)];[now left|right;split;[exact Bound|]].
intros j J;destruct(Read j J)as(w&Byte&Small);exists w;split;[|exact Small].
unfold Yio,mem_load_byte in*;rewrite D,Be,Keep;[exact Byte|].
rewrite YdPw,Yq by lia;pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate));lia.
Qed.
Theorem Ydo6 {F}(s t:state 64 F)h out root sec ret live kinds:mapped s ->Yn s h ->w2n h<=w2n Yy ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->Yg2 out<=w2n h ->Ya s(strlit "root_node")root ->Ya s(strlit "secured")sec ->YM2 s h live kinds ->YfX live root ->(forall n,live n ->Yg2 out<=w2n n) ->Yxa s(w2n h)live kinds ->Yx5 s(Yg2 out)live kinds ->evaluate(Yh guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->ret=ValWord h/\YnN t h(Yac h(n2w 16))out root sec live kinds/\ Yxa t(w2n h)live kinds.
Proof.
intros M H Cap Hash Work R S Pool Child Above Paths Keys Run.
destruct(YcGH s t h root sec ret(proj1 M)H Cap R S Run)as((Value&Size&Limit&Globals&Keep) &Handle).
set(next:=Yac h(n2w 16))in*.
assert(Hp:Yn t next)by(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n h ->memory t a=memory s a)by(intros a A;apply Keep;left;lia).
destruct(YdQ4 s t h next live kinds Pool ltac:(lia)Hp Old)as(_&Blocks&Graph&Floor&Vs&Cache&Edges).
destruct Pool as(_&Prev&G&F0&V&C&E).
assert(D:holds(YdiY h kinds live)(memory t)).
{ apply(holds_local _(memory s)(memory t));[intros a Own;apply Old;exact(proj1(Ydia h kinds live out Prev Above)a Own)|].
exact(conj G(conj V(conj C(conj E(proj1 Prev))))). }
assert(Before:Yxa t(w2n h)live kinds).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ydo5 s t h live kinds Prev Dom Be);[intros a Fit;apply Keep;left;exact Fit|exact Paths]. }
split;[exact Value|split;[|exact Before]].
unfold YnN;split;[exact Hp|split].
- rewrite Globals,FLOOKUP_UPDATE;exact Hash.
- split;[exact Size|split;[exact Work|split;[exact Above|split]]].
+intros n In;left;exact(proj1 Prev n In).
+split;[exact Blocks|split;[exact Floor|split]].
*split;[exact(conj Graph(conj Vs(conj Cache(conj Edges(proj1 Blocks)))))|].
destruct D as(_&Orig&_);intros n off In O Non;destruct(Orig n off In O)as(_&_&_&Range).
left;exact(proj1(proj2(proj2(Range Non)))).
*split;[exact Handle|split;[exact Child|split]].
-- exact(YdlR t(w2n h) (w2n next)live kinds ltac:(lia)Before).
-- exact(Ydjs s t h _ live kinds kinds Keys Prev Old(fun _ _=>eq_refl)).
Qed.
End QanA.
Module QanB.
Import Base.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QxQ QG QJ Qaf QT QN QU QQ Qd4 Qan Qar Qad Qae QaS Qac.
Open Scope N_scope.
Import QamU Qali QaWd QZs Qalf QAr.
Import extra.
Import Qan9 QanA QTk Qax QaM QY Qab Qak.
Local Opaque evaluate Yi.
Local Lemma Ydo7 {F}(s t:state 64 F)f args ret:evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->exists pc ls rt z,QJ.entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) /\ Yj t=Yj z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as -> <-].
exists pc,ls,rt,z;split;[exists vs;exact(conj A(conj L C))|exact(conj Run eq_refl)].
Qed.
Import QZs.
Theorem Ydo8 {F}(start owner s t:state 64 F)ws lo hi hash sec ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_mpt_from_witness)s ->Ya s(strlit "secured")sec ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yot start owner ws lo hi ->hi<=w2n ws -> (forall db,memory owner ws=panSem.Word db ->Ya s(strlit "db")db) ->Ya s(strlit "root_hash")hash ->YZ s ->YaJ(w2n ws)(globals s) ->memaddrs s=memaddrs owner ->be s=be owner -> (forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory owner a) ->evaluate(Yh guestFn_mpt_from_witness,s)=(Some(panSem.Return ret),t) ->exists h out root live kinds,ret=ValWord h/\ FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YnN t h(Yac h(n2w 16))out root sec live kinds/\Yxa t(w2n h)live kinds.
Proof.
intros M B At Sec Low Room Registry Range Db Hash Arenas Alloc Dom Byte Keep E.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Run&Tail& ->).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _(reached_root _ s)E)as(vs2&pc2&ls2&rt2&val2&z2&last2&A2&L2&First&R2&Second&_).
rewrite Args in A2;injection A2 as<-;rewrite Look in L2;injection L2 as<- <- <-;rewrite Run in R2;injection R2 as<- <-.
assert(Fn:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Operands:forall db hash,Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->Ya(set_locals ls(dec_clock s))(strlit "db")db/\ Ya(set_locals ls(dec_clock s))(strlit "root_hash")hash).
{ intros key row KeyArg HashArg.
cbn[OPT_MMAP eval]in Args;rewrite KeyArg,HashArg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as LocalShape _.
unfold Ya;cbn[set_locals locals];rewrite<-LocalShape,!FLOOKUP_FUPDATE_LIST;auto. }
pose proof Registry as Info;destruct Info as(_&_&_&_&_&db&rows&count&Cell&_).
destruct(Operands db hash(Db db Cell)Hash)as(DbEn&HashEn).
assert(Param:forall x,memory owner ws=panSem.Word x ->Ya(set_locals ls(dec_clock s))(strlit "db")x).
{ intros x Hx;rewrite Cell in Hx;injection Hx as<-;exact DbEn. }
destruct(Ydo4 start owner(set_locals ls(dec_clock s))z ws lo hi hash val(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At First))Low Room Registry Range Param HashEn Arenas Alloc Dom Byte Keep Run)as(h&kinds&live&root& -> &Pool&Child&Paths&Keys).
lazymatch type of Tail with evaluate(_,?en)=_=>set(caller:=en)in*end.
pose proof(reached_trans _ _ _ _ _ _ At Second)as CallerAt.
pose proof(YN _ _(proj1 M)_ _ CallerAt)as Cc.
destruct(Ydo7 _ _ _ _ _ Tail)as(body&pars&shape&end_&Enter&Make&Same).
assert(New:reached QG.entry_call start body(set_locals pars(dec_clock caller)))by(eapply reached_child;[exact CallerAt|apply called_run with(rt:=shape);exact Enter]).
destruct Enter as(us&A&L&_);cbn[OPT_MMAP eval]in A;unfold caller in A;cbn[set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE,Sec in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cc,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Make with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "root_node")root)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(S:Ya entry(strlit "secured")sec)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcIL start entry(Yh guestFn_mpt_new)M B eq_refl New)as(out&Installed&HashOut&base&Hbase&Work&Limit).
assert(H:Yn entry h)by(exact(proj1 Pool)).
unfold Yn in H;rewrite H in Hbase;injection Hbase as<-.
destruct(Keys out Installed)as(Nodes&Cells).
destruct(Ydo6 entry end_ h out root sec ret live kinds(path_mapped _ _ _ _ M New)H Limit HashOut Work N S Pool Child Nodes Paths Cells Make)as(Value&Graph&PathsBelow).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Installed|]].
change(YnN(Yj last)h(Yac h(n2w 16))out root sec live kinds/\Yxa(Yj last)(w2n h)live kinds);rewrite Same;exact(conj Graph PathsBelow).
Qed.
End QanB.
Module QanC.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QiZ QT Qan QUd Qd4 QQ Qac Qai QgV Qaq QJ QaS QxQ Qan7 QalX QY QG Qae Qad.
Open Scope N_scope.
Local Abbreviation replay:= (Yh guestFn_compute_state_root).
Local Abbreviation make_handle:= (Yh guestFn_mpt_from_witness).
Import Qan8 QanB Qali QZs.
Theorem Ydo9 {F}(start en caller last:state 64 F)site args body ls rt ret ws hp lo hi lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en hp ->w2n hp<=w2n Yy ->w2n ws+8<=w2n hp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yot start en ws lo hi ->Ydgw en ws hi ->reached replay en site caller ->lower<=clock caller ->YJ site(strlit "mpt_from_witness")args ->QJ.entry_call caller(strlit "mpt_from_witness")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->exists h out root live kinds,ret=ValWord h/\FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YnN last h(Yac h(n2w 16))out root(n2w 1)live kinds/\Yxa last(w2n h)live kinds.
Proof.
intros Map Base Standalone Saved Visit Floor Room Heap Limit Fit Hi Ws Layout Frames At Low Here Enter Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Men.
pose proof Layout as Info;destruct Info as(Sp&_&_&_&HashRoom&db&arr&count&Cell&Extent&Protected).
destruct(Ydo0 en caller site args body ls rt hp ws db Men Heap Limit Ws Cell Fit At Here Enter)as(-> &Entered&DB&Sec&hash&Hash).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Caller.
destruct(Qan8.Ydo2 start caller site args lower Map Base Standalone Saved Caller Low Here)as(top&fp&sp&Pointers&Arena).
assert(Alloc:YaJ(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
destruct(Ydgx en caller ws hi site args(proj1 Men)Alloc Frames At Here)as(Live&Keep).
destruct Live as(actual&H&Range).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord actual))in H.
rewrite(proj1 Pointers)in H;injection H as<-.
set(z:=set_locals ls(dec_clock caller))in*.
assert(Live:YaJ(w2n ws)(globals z))by(exists top;exact(conj(proj1 Pointers)Range)).
pose proof(path_mapped _ _ _ _ Men At)as Mc.
assert(Domain:memaddrs z=memaddrs en)by exact(eq_trans(proj2 Mc)(eq_sym(proj2 Men))).
assert(Endian:be z=be en)by exact(reached_byte_order _ _ _ _ At).
refine(Ydo8 start en z last ws lo hi hash(n2w 1)ret Map Base(reached_trans _ _ _ _ _ _ Visit Entered)Sec Floor Room Layout Hi _ Hash(ex_intro _ top(ex_intro _ fp(ex_intro _ sp(conj Pointers Arena))))Live Domain Endian Keep Run).
intros key Eq;rewrite Cell in Eq;injection Eq as<-;exact DB.
Qed.
End QanC.
Module QanD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamr Qamq Qamp QamF Qca Qe0 Qan2 Qan0 Qamz Qan1 QamZ QanC QxQ QalX Qai Qan Qae Qad QamA QJ SiteTracker QQ QG QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition constructor_mark(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Local Example account_region:inside_mark constructor_mark YdnD replay=true/\List.filter constructor_mark(subs replay)=[Y9h].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdoA {F}(start en caller:state 64 F)ws entryhp lo hi p:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en entryhp ->w2n entryhp<=w2n Yy ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yot start en ws lo hi ->Ydgw en ws hi ->lreach replay en p caller ->YdnD p=true ->exists s h out,lreach replay en account_tail s/\ lreach account_tail s p caller/\ Ya s(strlit "state_mpt")h/\YRf s h out(n2w 1).
Proof.
intros M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At Target.
destruct(Y5H constructor_mark YdnD replay en caller p(proj1 account_region)At Target)as(q&st&Mark&Make&Path).
assert(Seen:List.In q(List.filter constructor_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Make)|exact Mark]).
rewrite(proj2 account_region)in Seen;destruct Seen as[<-|[]].
destruct(lreach_first _ _ _ _ Path)as[(Eq&_)|(next&u&Edge&Route)];[subst p;discriminate Target|].
pose proof(lrs _ _ _ _ _ _ Make Edge)as Bound.
let args:=eval vm_compute in(match Y9h with DecCall _ _ _ a _=>a|_=>[]end)in change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)st next u)in Edge;inversion Edge;subst;match goal with Enter:QJ.entry_call st _ _ ?body ?ls ?rt,Run:evaluate(_,_)=(Some(panSem.Return ?val),?z) |- _=>destruct(Ydo9 start en st z Y9h args body ls rt val ws entryhp lo hi 0 M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames(Y8 _ _ _ _ Make)(N.le_0_l _) (conj eq_refl eq_refl)Enter Run)as(h&out&root&live&kinds& -> &_&Graph&Paths)end.
do 3 eexists;split;[exact Bound|split;[exact Route|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
exists(Yac h(n2w 16)),root,live,kinds;split;[exact Graph|].
pose proof Graph as(_&_&Room&_&_&_&_&_&_&_&_&_&Above).
apply YdlY;[lia|exact Paths|exact Above].
Qed.
End QanD.
Module QanE.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qan2 Qan0 Qamz Qan1 QamZ QanC QxQ QalX Qai Qan Qae Qad QamA QGF QJ SiteTracker QQ QG QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem YdoB {F}(start en caller:state 64 F)ws entryhp lo hi p:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en entryhp ->w2n entryhp<=w2n Yy ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yot start en ws lo hi ->Ydgw en ws hi ->lreach replay en p caller ->Ydne p=true ->exists s h out buf,lreach replay en Yva s/\lreach Yva s p caller/\ Ya s(strlit "mpt")h/\Ya s(strlit "vbuf")buf/\w2n buf+96<dimword 64/\w2n h+16<=w2n buf/\ YdnP s h out(n2w 1)buf.
Proof.
intros M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At Target.
destruct(Ydnm en caller p At Target)as(st&body&ls&rt&val&z&Make&Enter&Run&a&als&art&ptr&t&BufAt&Alloc&Returns&Visit&Tail).
destruct(Ydo9 start en st z Y8W Ydnd body ls rt val ws entryhp lo hi 0 M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames(Y8 _ _ _ _ Make)(N.le_0_l _) (conj eq_refl eq_refl)Enter Run)as(h&out&root&live&kinds& -> &_&Graph&Paths).
set(u:=set_var(strlit "mpt")(ValWord h)(set_locals(locals st)z))in*.
destruct(Ydnc start en u t _ a als art ptr M B Outer BufAt Alloc Returns)as(hp&Ptr&After).
pose proof(proj1 Graph)as Hp;change(Yn u(Yac h(n2w 16)))in Hp;change(Yn u hp)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-.
set(buf:=Yac h(n2w 16))in*.
pose proof Graph as(_&_&Bound&_&_&_&_&_&_&_&_&_&Above).
assert(Hm:Ya u(strlit "mpt")h)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YdlY u buf h(Yg2 out)(w2n buf+96)live kinds ltac:(lia)Paths Above)as Zone.
destruct(After h out root(n2w 1)live kinds Graph Hm _ Zone)as(H&V&Cap&New&Grown&End&Clear).
exists(set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")ptr(set_locals(locals u)t))),h,out,buf;split;[exact Visit|split;[exact Tail|]].
split;[unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact H|].
split;[unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact V|].
split;[exact Cap|split;[exact Bound|]];exists(Yac buf(n2w 96)),root,live,kinds;exact(conj Grown(conj New(conj End Clear))).
Qed.
End QanE.
Module QanF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeS QT Qc0 QJ QN SiteTracker.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Definition YdoC key(p:prog 64):bool:=match p with|panLang.Call _ f[Var Local name;_;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(name=key) |_=>false end.
Local Definition YdoD f sh:bool:=match sh with One=>bool_decide(f=strlit "mpt_from_witness")|_=>false end.
Local Fixpoint constructor_binding_check key live(p:prog 64):bool:= (negb(YdoC key p) ||live) &&match p with|Seq a b|If _ a b=>constructor_binding_check key live a&&constructor_binding_check key live b|While _ b|Dec _ _ _ b=>constructor_binding_check key live b|DecCall bound sh f _ b=>if bool_decide(bound=key)then let owner:=YdoD f sh in(negb owner||(keeps_local key b&&nobind key b)) &&constructor_binding_check key owner b else constructor_binding_check key live b|panLang.Call(Some(_,Some(_,(_,handler))))_ _=>constructor_binding_check key live handler|_=>true end.
Local Opaque evaluate Yi.
End QanF.
Module QanG.
Import Base Classical.
Import finite_map alist.
Import extra.
Import panLang.
Import panSem.
Import Ast.
Import Qav QN QT QJ Qaf Qak.
Definition YdoE mark allow anchor(d:funname*(list(varname*shape)*(prog 64*shape))) :=bool_decide(fst d=anchor) ||YaD mark allow d.
Section ScopedSites.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Variable anchor:funname.
Variable params:list(varname*shape).
Variable scope_body:prog 64.
Variable returns:shape.
Hypothesis Decl:FLOOKUP Yi anchor=Some(params,(scope_body,returns)).
Hypothesis Checked:forallb(YdoE mark allow anchor)(functions guestAst)=true.
Local Lemma YdoF fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb(YdoE mark allow anchor)fs=true ->f<>anchor ->allow f=true ->excludes_site mark allow b=true.
Proof.
intros Lookup Table Other Allowed.
rewrite FLOOKUP_FUPDATE_LIST in Lookup.
destruct(ALOOKUP _ _)as[v|]eqn:Find;[|discriminate Lookup].
injection Lookup as ->.
apply ALOOKUP_In in Find;apply List.in_rev in Find.
pose proof(proj1(forallb_forall _ _)Table _ Find)as Pass.
unfold YdoE,YaD in Pass;cbn[fst snd]in Pass.
rewrite Allowed in Pass;destruct(bool_decide _)eqn:Same.
- apply bool_decide_spec in Same;contradiction.
- exact Pass.
Qed.
Local Opaque guestAst.
Local Transparent Yi.
Local Lemma YdoG {F}(s:state 64 F)f args b ls sh:code s=Yi ->entry_call s f args b ls sh ->allow f=true ->excludes_site mark allow b=true \/b=scope_body.
Proof.
intros Code(vs&Args&Lookup&Time)Allowed.
destruct(decide(f=anchor))as[->|Other].
- right;exact(Yal _ _ _ _ _ _ _ _ _ Code Decl Lookup).
- left;unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p rt]]|]eqn:Found;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
unfold Yi in Found.
exact(YdoF(functions guestAst)f ps p rt Found Checked Other Allowed).
Qed.
Local Lemma YdoH {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->excludes_site mark allow p=true ->excludes_site mark allow q=true \/q=scope_body.
Proof.
intros Code Next;destruct Next;cbn[excludes_site];intros Pass;try solve[left;exact Pass];apply andb_true_iff in Pass as[_ Pass];try solve[left;exact Pass].
- apply andb_true_iff in Pass;tauto.
- apply andb_true_iff in Pass;tauto.
- apply andb_true_iff in Pass;destruct(negb _);tauto.
- apply(YdoG _ _ _ _ _ _ Code H).
destruct kind as[[dst[[tag[key handler]]|]]|];try exact Pass;apply andb_true_iff in Pass;tauto.
- apply(YdoG _ _ _ _ _ _ Code H);apply andb_true_iff in Pass;tauto.
- apply andb_true_iff in Pass;tauto.
- apply andb_true_iff in Pass;tauto.
Qed.
Theorem YdoI {F} root(start s:state 64 F)p:code start=Yi ->excludes_site mark allow root=true ->mark p=true ->reached root start p s ->exists en,reached root start scope_body en/\reached scope_body en p s.
Proof.
intros Code Root Mark Visit.
assert(Outside:forall q u,reached root start q u ->excludes_site mark allow q=true \/exists en,reached root start scope_body en/\reached scope_body en q u).
{ intros q u Trace;induction Trace;[now left|].
destruct IHTrace as[Safe|(en&At&Within)].
- destruct(YdoH _ _ _ _(YN _ _ Code _ _ Trace)H Safe)as[Pass| ->].
+now left.
+right;exists u;split;[eapply reached_child;eassumption|apply reached_root].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(Outside _ _ Visit)as[Pass|Within];[|exact Within].
destruct p;cbn[excludes_site]in Pass;rewrite Mark in Pass;discriminate Pass.
Qed.
End ScopedSites.
End QanG.
Module QanH.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QanG Q3G Qav QJ QN QT QG QvA.
Definition replay_setter_site p:=YcF9(strlit "mpt_set")p&&YcIl p.
Definition YdoJ(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_from_witness") |_=>false end.
Local Definition YdoK p:=replay_setter_site p||YdoJ p.
Local Definition replay_scope:=Yh guestFn_compute_state_root.
Local Definition YdoL(_:funname):=true.
Local Example replay_setter_origins:forallb(YdoE YdoK YdoL(strlit "compute_state_root"))(functions guestAst)=true/\ excludes_site YdoK YdoL QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example replay_scope_decl:FLOOKUP Yi(strlit "compute_state_root")=Some([(strlit "out",One)],(replay_scope,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YdoM {F}(start s:state 64 F)kind k a b c d:code start=Yi ->k=strlit "state_mpt" \/k=strlit "mpt" ->reached QG.entry_call start(panLang.Call kind(strlit "mpt_set")[Var Local k;a;b;c;d])s ->exists en,reached QG.entry_call start(Yh guestFn_compute_state_root)en/\ reached(Yh guestFn_compute_state_root)en(panLang.Call kind(strlit "mpt_set")[Var Local k;a;b;c;d])s.
Proof.
intros Code[->| ->]Site.
all:eapply(YdoI _ _ _ _ _ _ replay_scope_decl(proj1 replay_setter_origins)); [exact Code|exact(proj2 replay_setter_origins)|reflexivity|exact Site].
Qed.
End QanH.
Module QanI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaf Qaq QJ QN SiteTracker QG QanH.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Definition no_site(_:prog 64):=false.
Local Definition YdoN f:=negb(List.existsb(fun g=>bool_decide(f=g))(List.map strlit["compute_state_root";"execute_block";"run_attempt";"attempt_l1";"attempt_l2";
"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"verify_stateless_new_payload";"main"])).
Local Example replay_setter_local_calls:forallb(YaD no_site YdoN)(functions guestAst)=true/\ forallb(YaD replay_setter_site YdoN)(functions guestAst)=true/\ excludes_site no_site YdoN replay_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi YdoN.
Local Lemma YdoO {F}(en site:state 64 F)p:code en=Yi ->reached replay_body en p site ->replay_setter_site p=true ->lreach replay_body en p site.
Proof.
intros Code Visit Mark.
destruct(YOu _ _ _ _ Visit)as[Direct|(q&caller&f&args&body&ls&rt&At&Here&Enter&Path)];[exact Direct|].
destruct replay_setter_local_calls as(Closed&NoSetter&Base).
assert(Q:excludes_site no_site YdoN q=true).
{ clear Here Enter Path Mark NoSetter Visit.
induction At as[|a x b y Prefix IH Edge];[exact Base|].
exact(Yy5 no_site YdoN Closed _ _ _ _(YN _ _ Code _ _ Prefix)Edge IH). }
assert(Allowed:YdoN f=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[<- _].
- lazymatch goal with o:option _|- _=>destruct o as[[dst caught]|]end.
+destruct caught as[[tag[key handler]]|].
*cbn[excludes_site no_site negb]in Q.
repeat rewrite andb_true_iff in Q.
tauto.
*cbn[excludes_site no_site negb]in Q;exact Q.
+cbn[excludes_site no_site negb]in Q;exact Q.
- cbn[excludes_site no_site negb]in Q.
apply andb_true_iff in Q as[_ Tail].
exact(proj1(proj1(andb_true_iff _ _)Tail)). }
pose proof(YN _ _ Code _ _ At)as CallerCode.
pose proof(YeI _ _ NoSetter _ _ _ _ _ _ CallerCode Enter Allowed)as Body.
assert(InnerCode:code(set_locals ls(dec_clock caller))=Yi)by exact CallerCode.
pose proof(YaR _ _ NoSetter _ _ _ _ InnerCode Body(Y8 _ _ _ _ Path))as NoMark.
congruence.
Qed.
Theorem YdoP {F}(start caller:state 64 F)kind key a b c d:code start=Yi ->key=strlit "state_mpt" \/key=strlit "mpt" ->let site:=panLang.Call kind(strlit "mpt_set")[Var Local key;a;b;c;d]in reached QG.entry_call start site caller ->exists en,reached QG.entry_call start replay_body en/\lreach replay_body en site caller.
Proof.
intros Code Key site At.
destruct(YdoM start caller kind key a b c d Code Key At)as(en&Scope&Visit).
exists en;split;[exact Scope|].
apply(YdoO en caller site(YN _ _ Code _ _ Scope)Visit).
destruct Key as[->| ->];reflexivity.
Qed.
End QanI.
Module QanJ.
Import Base.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaj SiteTracker.
Section Heap.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis locality:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Variable callee:funname->bool.
End Heap.
End QanJ.
Module QanK.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QJ QT.
Open Scope N_scope.
Import QamU Qali QaWd Qalf QAr.
Import alignment.
Import QaQ QAT QRN.
Lemma YdoQ {F}(s:state 64 F)h:Ydif s h ->YcIM s h.
Proof.
intros(hp&out&root&sec&live&kinds&Hp&Hash&Size&Work&Above&_&Blocks&_& ((Graph&_) &_) &Handle&Child&_).
exists hp,root,sec,live,out;exact(conj Hp(conj Hash(conj Size(conj Work(conj Above(conj Handle(conj(YcIt _ _ _ _ Blocks Graph)Child))))))).
Qed.
End QanK.
Module QanL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QJ Qdx QxQ QanF QalX QN SiteTracker QG Qae Qad QanI.
Open Scope N_scope.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).
Local Opaque evaluate Yi.
Import Qan.
Definition YdoR {F}(start:state 64 F):Prop:=forall en,reached QG.entry_call start replay_body en ->exists ws hp lo hi,w2n YG<=lo/\w2n YG+16<=w2n ws/\Yn en hp/\w2n hp<=w2n Yy/\w2n ws+8<=w2n hp/\hi<=w2n ws/\ FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\ Yot start en ws lo hi/\Ydgw en ws hi.
End QanL.
Module QanM.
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
Import QT QU QN Qbe Qaa QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qix Qax Qad QcL Qa7N Ql3 Qeu QmU QnD QaPY Q7T QlV QAT QVU QIh Qam7 QamA Qalg QAr Qam3 QaQ Qae.
Import alignment.
  Lemma YdoS {F} dst src len tail(s t:state 64 F)v out ptr n:code s=Yi ->eval s dst=Some(ValWord out) ->eval s src=Some(ValWord ptr) ->eval s len=Some(ValWord(n2w n)) ->n+32<dimword 64 ->w2n out+n<=dimword 64 ->w2n ptr+n<=dimword 64 ->(w2n out+n<=w2n ptr \/w2n ptr+n<=w2n out) ->evaluate(Seq(copy_call dst src len)tail,s)=(Some(panSem.Return v),t) ->exists u,locals u=locals s/\globals u=globals s/\code u=Yi/\Yeh s u(w2n out)n/\ copy_prefix s u out ptr n/\memaddrs u=memaddrs s/\be u=be s/\evaluate(tail,u)=(Some(panSem.Return v),t).
Proof.
intros C D S N Fit DR SR Sep E;destruct(YdO _ _ _ _ _ ltac:(intros a b w R;exact(YiM(copy_call dst src len)eq_refl _ _ _ R))E)as(u&Copy&Run).
destruct(copy_call_range s u dst src len out n C D N Fit DR Copy)as(L&Keep).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Dm&_&Be&_).
exists u;split;[exact L|split;[exact(Ql3.globals_check_sound _ YC2(copy_call dst src len)eq_refl s u _ C Copy)|]].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)|split;[exact Keep|split;[|split;[exact Dm|split;[exact Be|exact Run]]]]].
exact(Ybbf s u dst src len out ptr n C D S N Fit DR SR Sep Copy).
Qed.
  Theorem YdoT {F}(s t:state 64 F)hp a b al bl v:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "al")(n2w al) ->Ya s(strlit "bl")(n2w bl) -> (al=0 \/w2n a+al<=w2n hp) ->(bl=0 \/w2n b+bl<=w2n hp) ->YzC s a al ->YzC s b bl ->al+bl+32<dimword 64 ->evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->let next:=Yac hp(n2w(al+bl))in v=ValWord hp/\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\w2n hp+al+bl<=w2n next/\w2n next<=w2n Yy/\ Yeh s t(w2n hp)(al+bl) /\memaddrs t=memaddrs s/\be t=be s/\YzV t hp(n2w(al+bl))(w2n next).
Proof.
intros C P Lim A B Al0 Bl0 Left Right NA NB Fit E next.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&ptr&allocated&last&Args&L&Run&Copies& ->).
change(extra.OPT_MMAP(eval s) [Y9n "al" "bl"]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(Y4R _ _ _ _ _ Al0 Bl0),word_add_n2w in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yd8 en allocated(n2w(al+bl))ptr C eq_refl Run)as(p&Ptr&Grow&Top& -> &Mem&G)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite P in Ptr;injection Ptr as<-.
pose proof(Grow Lim)as Room;rewrite w2n_n2w,N.mod_small in Room by lia.
set(entry:=set_var(strlit "out") (ValWord hp) (set_locals(locals s)allocated))in*.
assert(H:Ya entry(strlit "out")hp/\ Ya entry(strlit "al") (n2w al) /\ Ya entry(strlit "bl") (n2w bl) /\ Ya entry(strlit "a")a/\Ya entry(strlit "b")b)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct H as(HP&Al&Bl&Aptr&Bptr).
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(w2n_lt(Yac hp(n2w(al+bl))))as Max.
assert(SeparatedRanges:forall(ptr:word 64)(n:N)(base:word 64),w2n hp<=w2n base ->(n=0 \/w2n ptr+n<=w2n hp) ->w2n ptr+n<=dimword 64/\(w2n base+n<=w2n ptr \/w2n ptr+n<=w2n base)).
{ intros ptr n base OrderBase[->|Earlier];pose proof(w2n_lt ptr);pose proof(w2n_lt hp);split;lia. }
destruct(SeparatedRanges a al hp(N.le_refl _)Left)as(Ra&Sa).
destruct(YdoS(named "out")(named "a")(named "al")_ entry last v hp a al Ce HP Aptr Al ltac:(lia)ltac:(lia)Ra Sa Copies)as(mid&L1&G1&C1&Keep1&First&D1&B1&Tail).
assert(Hm:Ya mid(strlit "out")hp/\Ya mid(strlit "al")(n2w al) /\Ya mid(strlit "bl")(n2w bl) /\Ya mid(strlit "b")b)by(unfold Ya;rewrite L1;auto).
destruct Hm as(Hp1&Al1&Bl1&Bp).
assert(Base:w2n(hp+n2w al)%w=w2n hp+al)by(apply Yq;lia).
destruct(SeparatedRanges b bl(hp+n2w al)%w ltac:(lia)Right)as(Rb&Sb).
destruct(YdoS(Y9n "out" "al")(named "b")(named "bl")_ mid last v _ b bl C1(Y4R _ _ _ _ _ Hp1 Al1)Bp Bl1 ltac:(lia)ltac:(lia)Rb Sb Tail)as(done0&L2&G2&C2&Keep2&Second&D2&B2&Ret).
assert(Hd:Ya done0(strlit "out")hp)by(unfold Ya;rewrite L2;exact Hp1).
destruct(Yb8m done0 last(strlit "out")hp v Hd Ret)as(-> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
assert(Carry:forall ptr n,YzC s ptr n ->YzC entry ptr n).
{ unfold entry,YzC,Ybp4,Yio;cbn[set_var set_locals memory memaddrs be];rewrite Mem,Dom,End;auto. }
split;[reflexivity|split;[|split;[unfold next;lia|split;[unfold next;exact Top|split]]]].
- change(globals done0=globals s|+ (strlit "heap_ptr",ValWord next));rewrite G2,G1;unfold entry;cbn[set_var set_locals globals];rewrite G;reflexivity.
- intros addr Range;change(memory done0 addr=memory s addr).
rewrite Keep2 by(rewrite Base;destruct Range;[left|right];lia).
rewrite Keep1 by(destruct Range;[left|right];lia).
change(memory allocated addr=memory s addr);rewrite Mem;reflexivity.
- split;[change(memaddrs done0=memaddrs s);rewrite D2,D1;unfold entry;cbn[set_var set_locals memaddrs];rewrite Dom;reflexivity|].
split;[change(be done0=be s);rewrite B2,B1;unfold entry;cbn[set_var set_locals be];rewrite End;reflexivity|].
unfold YzV;rewrite w2n_n2w,N.mod_small by lia;split;[unfold next;lia|].
exact(YcXu entry mid done0 hp a b al bl ltac:(lia)Right(Carry _ _ NA)(Carry _ _ NB)First Second).
Qed.
Lemma YdoU {F}(s:state 64 F)key(al:N)floor:al<dimword 64 -> (n2w al=@n2w 64 0 \/YzV s key(n2w al)floor) ->(al=0 \/w2n key+al<=floor) /\YzC s key al.
Proof.
intros Lt[Z|(Fit&Pre)].
- apply(f_equal w2n)in Z;rewrite !w2n_n2w,!N.mod_small in Z by(change(dimword 64)with 18446744073709551616 in*;lia);subst al.
split;[now left|intros j J;lia].
- rewrite w2n_n2w,N.mod_small in Fit,Pre by exact Lt;split;[now right|exact Pre].
Qed.
  Theorem YdoV {F}(s t:state 64 F)h hp out sec live kinds lo a b al bl v:code s=Yi ->w2n hp<=w2n Yy ->aligned 3 hp ->YUF lo<=w2n hp ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YrH s(w2n hp)lo live kinds a(n2w al) ->YrH s(w2n hp)lo live kinds b(n2w bl) ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "al")(n2w al) ->Ya s(strlit "bl")(n2w bl) ->al+bl+32<dimword 64 ->evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->let next:=Yac hp(n2w(al+bl))in v=ValWord hp/\YnO t h next out sec live kinds/\YhG t(w2n next)lo live kinds/\ YrH t(w2n next)lo live kinds hp(n2w(al+bl)) /\w2n hp+al+bl<=w2n next/\ (forall a0,w2n a0+8<=w2n hp ->memory t a0=memory s a0) /\memaddrs t=memaddrs s/\be t=be s/\ (forall k l,YrH s(w2n hp)lo live kinds k l ->YrH t(w2n next)lo live kinds k l) /\ (forall a0,w2n next<=w2n a0 ->memory t a0=memory s a0) /\w2n next<=w2n Yy.
Proof.
intros C Lim Al Lo Pool Paths Ka Kb A B AL BL Fit E next.
pose proof Pool as(P&O&R&K&Kn&Ap&Blocks&Fl&Mem&Sec).
pose proof(w2n_lt hp)as HpL.
destruct(YdoU s a al(w2n hp)ltac:(lia)(proj1 Ka))as(Left&NA).
destruct(YdoU s b bl(w2n hp)ltac:(lia)(proj1 Kb))as(Right&NB).
destruct(YdoT s t hp a b al bl v C P Lim A B AL BL Left Right NA NB Fit E)as(-> &G&Room&Top&Keep&D&Be&Sl).
fold next in G,Room,Top,Sl.
assert(Old:forall a0,w2n a0+8<=w2n hp ->memory t a0=memory s a0)by(intros a0 A0;apply Keep;now left).
assert(Blk:YjO(w2n next)live kinds).
{ destruct Blocks as(Bf&Bd);split;[intros n I;specialize(Bf n I);lia|exact Bd]. }
assert(HA8:w2n hp mod 8=0)by(pose proof Al as X;apply aligned_w2n in X;exact X).
assert(FitH:w2n hp+w2n(@n2w 64(al+bl))<dimword 64)by(rewrite w2n_n2w,N.mod_small by lia;pose proof(w2n_lt next);lia).
assert(NewSlice:YrH t(w2n next)lo live kinds hp(n2w(al+bl))).
{ split;[right;exact Sl|split].
- intros x Cx(n&In&Lw&Up);pose proof(proj1 Blocks n In).
pose proof(Ydjr hp(n2w(al+bl))(w2n hp)x HA8(N.le_refl _)FitH Cx);lia.
- intros x Cx;apply YdkW;pose proof(Ydjr hp(n2w(al+bl))(w2n hp)x HA8(N.le_refl _)FitH Cx);lia. }
split;[reflexivity|split;[|split;[|split;[exact NewSlice|split;[exact Room|split;[exact Old|split;[exact D|split;[exact Be|]]]]]]]].
- split;[unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|].
split;[rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact O]|].
split;[lia|split;[exact K|split;[exact Kn|split;[exact Ap|split;[exact Blk|split;[exact Fl|split]]]]]].
+apply(Ydic h hp next kinds live(memory t));[lia|].
apply(holds_local _(memory s)(memory t));[|exact Mem].
intros x(n&In&Lw&Up);pose proof(proj1 Blocks n In);apply Old;lia.
+rewrite Old;[exact Sec|rewrite Yq by lia;lia].
- apply(Ydkb s t hp next lo live kinds live kinds Al ltac:(lia)Blocks D Be Old(fun n I=>or_introl I)(fun _ _=>eq_refl)); [intros n M0 NL;contradiction|exact Paths].
- split;[intros k l Sk;exact(Ydka s t hp next lo live kinds live kinds k l Al ltac:(lia)D Be Old(fun n I=>or_introl I)(fun _ _=>eq_refl)Sk)|].
split;[intros a0 A0;apply Keep;right;lia|exact Top].
Qed.
End QanM.
Module QanN.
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
Import QaM Qwt Qav Qbs Qmo QG QcW Qlc QaI Qci QhB Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaI Qav QQm.
Import alignment.
Import QaT.
  Definition YdoW(k:string)(p:prog 64):=match p with DecCall x _ f _ _=>bool_decide(x=strlit k) &&bool_decide(f=strlit "alloc")|_=>false end.
Theorem YdoX {F} k(s u:state 64 F)p:forallb(YaD(YdoW k)writer_family)(functions guestAst)=true ->forallb(YaD(YdoW k)Ykd)(functions guestAst)=true ->mapped s ->base_addr s=n2w sourceBase ->YdoW k p=true ->reached QG.entry_call s p u ->YgZ u.
Proof.
intros Wx Ix M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p u)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaR(YdoW k)Ykd Ix YgO(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgO,?st)=(None,?a) |- _=>pose proof(Yzy st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgZ a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YXK Ypq a 0)by(apply(Yb2p Ypq a C post_init_marks);intros lower Sites k0 sh tail inner Visit Low;exact(YbLe Ypq a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybdm Ypq a 0 C B Rel(YdoW k)Wx InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Example out_alloc_writers_exclusion:forallb(YaD(YdoW "out")writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example out_alloc_init_exclusion:forallb(YaD(YdoW "out")Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdoY {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YdoW "out" p=true ->reached QG.entry_call s p u ->YgZ u.
Proof. exact(YdoX "out" s u p out_alloc_writers_exclusion out_alloc_init_exclusion). Qed.
Example nib_alloc_writers_exclusion:forallb(YaD(YdoW "nib")writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example nib_alloc_init_exclusion:forallb(YaD(YdoW "nib")Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdoZ {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YdoW "nib" p=true ->reached QG.entry_call s p u ->YgZ u.
Proof. exact(YdoX "nib" s u p nib_alloc_writers_exclusion nib_alloc_init_exclusion). Qed.
End QanN.
Module QanO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qbg QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 Qaa.
Import Parameters.
Import Qr9 QoR QgX QaK QgM.
Import QaX QAT QaO QbX Q0W Qax QAr QZs Q61 QLW.
Import alignment.
Import QAT QLW QZs Q61 Qam4 Qaf Qgh Qa7 Qam9 Qae QZH QgM QAr Qr9 Qam6 Qam5 Qam7 Qam8 QamA QgX Qamf QEV Qamh QaZ Qbg QaSw QanM QanN Qan3 Qsg QaK Q0W Qax Qaa Qa1 QIW QcL QaA QaO QU.
Lemma guard_skip {F} g p rest(s:state 64 F)out:eval s g=Some(ValWord(n2w 0)) ->evaluate(Seq(If g p panLang.Skip)rest,s)=out ->evaluate(rest,s)=out.
Proof. intros G E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite Ynk in E by exact G;rewrite(evaluate_eqn panLang.Skip)in E;exact E. Qed.
Lemma Ydoa {F} g p(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(If g p panLang.Skip,s)=(None,s).
Proof. intros G;rewrite Ynk by exact G;rewrite evaluate_eqn;reflexivity. Qed.
Lemma guard_taken {F} g p rest(s t:state 64 F)r:eval s g=Some(ValWord(n2w 1)) ->evaluate(Seq(If g p panLang.Skip)rest,s)=(Some r,t) ->evaluate(p,s)=(Some r,t) \/exists u,evaluate(p,s)=(None,u) /\evaluate(rest,u)=(Some r,t).
Proof.
intros G E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite Yrw in E by exact G.
destruct(evaluate(p,s))as[[o|]u]eqn:P;cbv beta iota in E;[left;exact E|right;exists u;split;[reflexivity|exact E]].
Qed.
Lemma guard_return {F} g e rest(s t:state 64 F)w v:eval s g=Some(ValWord(n2w 1)) ->eval s e=Some(ValWord w) ->evaluate(Seq(If g(panLang.Return e)panLang.Skip)rest,s)=(Some(panSem.Return v),t) ->v=ValWord w/\t=empty_locals s.
Proof.
intros G V E;destruct(guard_taken _ _ _ _ _ _ G E)as[R|(u&R&_)];[exact(YmR s t e w v V R)|].
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite V in R;destruct(_<=? _)in R;discriminate R.
Qed.
Lemma Ydob {F} g args tail(s t:state 64 F)out:code s=Yi ->evaluate(Seq(If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return out),t) ->eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|tag fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;exact(conj eq_refl E).
- destruct(evaluate(panLang.Call _ _ _,s))as[[r|]last]eqn:Bad.
+injection E as ->_;exfalso;exact(Y5S _ _ _ _ C Bad Logic.I).
+exfalso;exact(Y5S _ _ _ _ C Bad Logic.I).
Qed.
Definition lc(o:N):exp 64:=panLang.Load One(Op asm.Add[lv "nc";panLang.Const(n2w o)]).
Definition Ydoc:prog 64:=Dec(strlit "cl")One(Op asm.Add[lv "sl";lc 40]) (Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 2)))(panLang.Call None(strlit "node_new_ext")[lv "cat";lv "cl";lc 48])panLang.Skip) (panLang.Call None(strlit "node_new_leaf")[lv "cat";lv "cl";lc 48;lc 56])).
Definition ef_cat:prog 64:=DecCall(strlit "cat")One(strlit "nibbles_concat")[lv "seg";lv "sl";lc 32;lc 40]Ydoc.
Definition Ydod:prog 64:=Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 48)])(lv "nc"))(panLang.Return(lv "node")).
Definition Ydoe:prog 64:=Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))Ydod panLang.Skip) (Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip)ef_cat).
Definition Ydof:prog 64:=Seq(If(Cmp asm.Equal(lv "nc")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip) (Dec(strlit "ck")One(lc 0)Ydoe).
Lemma Ydog:Yh guestFn__delete_ext_finish=Ydof.
Proof. vm_compute;reflexivity. Qed.
  Record deletion_word_frame(initial final:YxU)(hp next:word 64)live kinds:Prop:= {
deletion_above:forall a,w2n next<=w2n a ->final a=initial a;deletion_older:forall a,w2n a+8<=w2n hp ->~YxJ live kinds a ->final a=initial a }.
Arguments deletion_above {_ _ _ _ _ _} _ _ _.
Arguments deletion_older {_ _ _ _ _ _} _ _ _ _.
Coercion deletion_above:deletion_word_frame>->Funclass.
Definition Ydoh {F}(s t:state 64 F)(h hp out sec:word 64)live kinds lo(hp':word 64)more ks:=YnO t h hp' out sec more ks/\YhG t(w2n hp')lo more ks/\w2n hp<=w2n hp' /\ (forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n/\ks n=kinds n) /\ (forall k l,YrH s(w2n hp)lo live kinds k l ->YrH t(w2n hp')lo more ks k l) /\ deletion_word_frame(memory s)(memory t)hp hp' live kinds/\memaddrs t=memaddrs s/\be t=be s/\w2n hp'<=w2n Yy.
Definition Ydoi {F}(s t:state 64 F)(h hp out sec:word 64)live kinds lo(r:word 64):=exists hp' more ks,Ydoh s t h hp out sec live kinds lo hp' more ks/\YfX more r.
Lemma Ydoj {F}(s m t:state 64 F)h hp out sec live kinds lo h1 m1 k1 h2 m2 k2:Ydoh s m h hp out sec live kinds lo h1 m1 k1 ->Ydoh m t h h1 out sec m1 k1 lo h2 m2 k2 ->Ydoh s t h hp out sec live kinds lo h2 m2 k2.
Proof.
intros(_&_&G1&F1&S1&K1&A1&D1&B1&_)(P2&Q2&G2&F2&S2&K2&A2&D2&B2&L2).
split;[exact P2|split;[exact Q2|split;[lia|split;[|split;[|split;[|split;[|split;[congruence|split;[congruence|exact L2]]]]]]]]].
- intros n I;destruct(F2 n I)as[J|J];[destruct(F1 n J)as[X|X];[now left|right;lia]|right;lia].
- intros n I;destruct(S1 n I)as(Mn&Kn);destruct(S2 n Mn)as(Mn2&Kn2);split;[exact Mn2|congruence].
- intros k l Sk;exact(K2 k l(K1 k l Sk)).
- constructor.
+intros a A;rewrite(A2 a A);apply A1;lia.
+intros a Low Clear;rewrite(deletion_older A2 a ltac:(lia));[exact(deletion_older A1 a Low Clear)|].
intros(n&I&Cell);destruct(F1 n I)as[Old|New];[apply Clear;exists n;rewrite<-(proj2(S1 n Old));auto|lia].
Qed.
Lemma Ydok {F}(s t:state 64 F)h hp out sec live kinds lo:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YnO t h hp out sec live kinds/\YhG t(w2n hp)lo live kinds/\ (forall k l,YrH s(w2n hp)lo live kinds k l ->YrH t(w2n hp)lo live kinds k l).
Proof.
intros Mm G D Be P Q;split;[|split].
- pose proof P as(_&_&_&_&_&_&_&_&Pm&_).
apply(YdkN s t h hp out sec live kinds P G);[rewrite Mm;exact Pm|rewrite Mm;reflexivity].
- apply(YdkZ s t(w2n hp)lo live kinds(w2n_lt hp)D Be);[intros a X;exfalso;apply X;rewrite Mm;reflexivity|intros;rewrite Mm;split;reflexivity|exact Q].
- intros k l K;apply(YdkY s t(w2n hp)lo live kinds k l(w2n_lt hp)D Be);[intros a X;exfalso;apply X;rewrite Mm;reflexivity|exact K].
Qed.
Lemma Ydol {F}(s t:state 64 F)h hp out sec live kinds lo:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->w2n hp<=w2n Yy ->Ydoh s t h hp out sec live kinds lo hp live kinds.
Proof.
intros Mm G D Be P Q Lim;destruct(Ydok s t h hp out sec live kinds lo Mm G D Be P Q)as(P' &Q' &K').
split;[exact P'|split;[exact Q'|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact K'|split;[constructor;intros;rewrite Mm;reflexivity|split;[exact D|split;[exact Be|exact Lim]]]]]]]]].
Qed.
Lemma Ydom {F}(s:state 64 F)x a e v:Ya s x a ->eval s(Op asm.Add[Var Local x;e])=Some v ->exists w,eval s e=Some(ValWord w) /\v=ValWord(a+w)%w.
Proof.
intros X E;cbn[eval extra.OPT_MMAP]in E;unfold Ya in X;rewrite X in E.
destruct(eval s e)as[[[w]| |]|];cbn in E;try discriminate E.
injection E as<-;exists w;split;[reflexivity|rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Lemma Y5J {F}(s:state 64 F)x n o v:Ya s x n ->eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const(n2w o)]))=Some v ->exists w,v=ValWord w/\memory s(n+n2w o)%w=panSem.Word w.
Proof.
intros X E;pose proof(Ybj _ _ _(n2w o)X)as A0;unfold increment in A0.
destruct(Y0j s _ _ v A0 E)as(w& -> &Mw);exists w;split;[reflexivity|exact Mw].
Qed.
  Lemma Ydon {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s -> (exists a b c,Ya s(strlit "nib")a/\Ya s(strlit "nlen")b/\Ya s(strlit "child")c) ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->exists hp,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ (forall a,w2n(Yac hp(n2w 56))<=w2n a ->memory t a=memory s a) /\memaddrs t=memaddrs s/\be t=be s/\w2n(Yac hp(n2w 56))<=w2n Yy.
Proof.
intros M B At(a&b&c&A&Bb&Cc)E;destruct(YN3 start s(Yh guestFn_node_new_ext)M B eq_refl At)as(hp&Ptr&HBase&HLim&HAl).
assert(Sc:YAw(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YaAN s t hp ret C Ptr HLim Sc E)as(_&Room&TopN&_&Outside).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Be&_).
exists hp;split;[exact Ptr|split;[exact HAl|split;[exact HLim|split;[intros x X;apply Outside;right;lia|split;[exact D|split;[exact Be|exact TopN]]]]]].
Qed.
Lemma Ydoo {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s -> (exists a b c d,Ya s(strlit "nib")a/\Ya s(strlit "nlen")b/\Ya s(strlit "vptr")c/\Ya s(strlit "vlen")d) ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->exists hp,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ (forall a,w2n(Yac hp(n2w 64))<=w2n a ->memory t a=memory s a) /\memaddrs t=memaddrs s/\be t=be s/\w2n(Yac hp(n2w 64))<=w2n Yy.
Proof.
intros M B At(a&b&c&d&A&Bb&Cc&Dd)E;destruct(YN3 start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp&Ptr&HBase&HLim&HAl).
assert(Sc:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Y5G s t hp ret C Ptr HLim Sc E)as(_&Room&TopN&_&Outside).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Be&_).
exists hp;split;[exact Ptr|split;[exact HAl|split;[exact HLim|split;[intros x X;apply Outside;right;lia|split;[exact D|split;[exact Be|exact TopN]]]]]].
Qed.
  Theorem Ydop {F}(start s t:state 64 F)h hp out sec live kinds lo cat sl nc l ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydoc s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->live nc ->Yu4(kinds nc) ->YrH s(w2n hp)lo live kinds cat(sl+l)%w ->memory s(nc+n2w 40)%w=panSem.Word l ->Ya s(strlit "cat")cat ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")nc ->Ya s(strlit "ck")(Ynl(kinds nc)) ->evaluate(Ydoc,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\Ydoi s t h hp out sec live kinds lo r/\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Inc Pb Ks L40 Ct Sl Nc Ck Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_&Mem&_).
pose proof(w2n_lt hp)as HpL.
unfold Ydoc in Run,At.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vc&u&Ec&Body& ->).
destruct(Ydom s _ _ _ vc Sl Ec)as(w40&E40& ->).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ec eq_refl))as At1.
destruct(Y5J s(strlit "nc")nc 40(ValWord w40)Nc E40)as(w&Ew&M40);injection Ew as<-;rewrite L40 in M40;injection M40 as<-.
set(s1:=set_var(strlit "cl")(ValWord(sl+l)%w)s)in*.
assert(W1:forall k0 w0,k0<>strlit "cl" ->Ya s k0 w0 ->Ya s1 k0 w0)by(intros k0 w0 X W;unfold s1;apply Yat;[congruence|exact W]).
assert(Cl1:Ya s1(strlit "cl")(sl+l)%w)by apply YaS.
assert(Ct1:Ya s1(strlit "cat")cat)by(apply W1;[discriminate|exact Ct]).
assert(Nc1:Ya s1(strlit "nc")nc)by(apply W1;[discriminate|exact Nc]).
assert(Ck1:Ya s1(strlit "ck")(Ynl(kinds nc)))by(apply W1;[discriminate|exact Ck]).
assert(G2:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(Ynl(kinds nc)=n2w 2)then n2w 1 else n2w 0)))by(pose proof Ck1 as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
destruct Mem as((Graph&_) &_).
destruct(Graph nc Inc)as(_&Ed).
destruct(evaluate_invariants _ _ _ _ Body)as(Du&_&Bu&_).
  assert(Finish:forall(z:state 64 F)size k,w2n hp+size<=w2n(Yac hp(n2w size)) ->memory u=memory z ->globals u=globals z ->memaddrs z=memaddrs s ->be z=be s -> (forall a,w2n a<w2n hp ->memory z a=memory s a) ->(forall a,w2n(Yac hp(n2w size))<=w2n a ->memory z a=memory s a) ->aligned 3 hp ->Yc6 k<=size ->w2n(Yac hp(n2w size))<=w2n Yy ->YnO z h(Yac hp(n2w size))out sec(fun x=>live x \/x=hp)(Ygy kinds hp k) ->YhG z(w2n(Yac hp(n2w size)))lo(fun x=>live x \/x=hp)(Ygy kinds hp k) ->Ydoi s(set_locals(res_var(locals u)(strlit "cl",FLOOKUP(locals s)(strlit "cl")))u)h hp out sec live kinds lo hp).
{ intros z size k Room Mu Gu Dz Bz Below Above Al Kb TopN P2 Q2.
assert(Same:forall n,live n ->(live n \/n=hp) /\Ygy kinds hp k n=kinds n).
{ intros n I;split;[now left|unfold Ygy;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YkQ(kinds hp));lia|reflexivity]]. }
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
destruct(Ydok z u h _ out sec _ _ lo Mu Gu ltac:(rewrite Du,Dz;reflexivity)ltac:(rewrite Bu,Bz;reflexivity)P2 Q2)as(P3&Q3&K3).
exists(Yac hp(n2w size)),(fun x=>live x \/x=hp),(Ygy kinds hp k).
split;[|right;right;reflexivity].
split;[exact P3|split;[exact Q3|split;[lia|split;[exact Fresh|split;[exact Same|split;[|split;[|split;[exact Du|split;[exact Bu|exact TopN]]]]]]]]].
- intros k0 l0 S0;apply K3.
exact(Ydka s z hp(Yac hp(n2w size))lo live kinds _ _ k0 l0 Al ltac:(lia)Dz Bz ltac:(intros a A;apply Below;lia)Fresh(fun n I=>proj2(Same n I))S0).
- constructor.
+intros a A;change(memory u a=memory s a);rewrite Mu;exact(Above a A).
+intros a A _;change(memory u a=memory s a);rewrite Mu;apply Below;lia. }
destruct Pb as[Kl|Ke].
-   assert(G0:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))by(rewrite G2,Kl;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ s1 _ G0 Body)as Tc.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _(Ydoa _ _ s1 G0)))as At2.
destruct(Ydnn _ _ _ _ _ Tc)as(pc&ls&rt&z&Enter&Make&Mu&Gu).
pose proof(reached_child _ _ _ _ _ _ At2(called_run _ _ _ _ _ _ rt Enter))as AtC.
destruct Enter as(vs&Args&Look&_).
change(extra.OPT_MMAP(eval s1)[lv "cat";lv "cl";lc 48;lc 56]=Some vs)in Args.
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Ct1,Cl1 in Args.
destruct(eval s1(lc 48))as[v48|]eqn:E48;[|discriminate Args].
destruct(eval s1(lc 56))as[v56|]eqn:E56;[|discriminate Args].
cbv beta iota in Args;injection Args as<-.
destruct(Y5J s1(strlit "nc")nc 48 v48 Nc1 E48)as(vp& -> &M48).
destruct(Y5J s1(strlit "nc")nc 56 v56 Nc1 E56)as(vl& -> &M56).
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(C:code s1=Yi),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Make with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "nib")cat/\Ya callee(strlit "nlen")(sl+l)%w/\Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vl).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1&H2&H3&H4).
pose proof Pool as(_&_&_&_&_&_&_&_&MemS&_).
pose proof(YdkF h hp kinds live(memory s)nc 48 MemS Inc ltac:(rewrite Kl;reflexivity))as V0.
change(48+8)with 56 in V0;change(memory s1)with(memory s)in M48,M56;rewrite M48,M56 in V0;cbn[theWord]in V0.
destruct(YdkL start callee z h hp out sec live kinds cat(sl+l)%w vp vl ret M B AtC Pool V0 H1 H2 H3 H4 Make)as(-> &_&Below&P2).
pose proof(Ydkf start callee z h hp out sec live kinds cat(sl+l)%w vp vl _ lo M B AtC Pool V0 H1 H2 H3 H4 Paths Ks Make)as Q2.
destruct(Ydoo start callee z(ValWord hp)M B AtC(ex_intro _ cat(ex_intro _ _(ex_intro _ vp(ex_intro _ vl(conj H1(conj H2(conj H3 H4)))))))Make)as(hp0&Ptr0&Al0&_&Above&Dz&Bz&TopN).
unfold Yn in Hp,Ptr0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr0;rewrite Hp in Ptr0;injection Ptr0 as<-.
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P2)))))))hp(or_intror eq_refl))as Fit.
unfold Ygy in Fit;destruct(decide(hp=hp))as[_|Nh];[|contradiction];cbn[Yc6]in Fit.
exists hp;split;[reflexivity|split;[|lia]].
apply(Finish z 64 leaf_block Fit Mu Gu Dz Bz Below Above Al0 ltac:(cbn;lia)TopN P2 Q2).
-   assert(G1:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 2)))=Some(ValWord(n2w 1)))by(rewrite G2,Ke;vm_compute;reflexivity).
destruct(guard_taken _ _ _ s1 u _ G1 Body)as[Tc|(u0&Tn&_)];[|exfalso;exact(Yb9a _ _ _ _ Tn)].
pose proof(reached_child _ _ _ _ _ _ At1(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ s1 _ G1))as At2;cbn in At2.
destruct(Ydnn _ _ _ _ _ Tc)as(pc&ls&rt&z&Enter&Make&Mu&Gu).
pose proof(reached_child _ _ _ _ _ _ At2(called_run _ _ _ _ _ _ rt Enter))as AtC.
destruct Enter as(vs&Args&Look&_).
change(extra.OPT_MMAP(eval s1)[lv "cat";lv "cl";lc 48]=Some vs)in Args.
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Ct1,Cl1 in Args.
destruct(eval s1(lc 48))as[v48|]eqn:E48;[|discriminate Args].
cbv beta iota in Args;injection Args as<-.
destruct(Y5J s1(strlit "nc")nc 48 v48 Nc1 E48)as(child& -> &M48).
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(C:code s1=Yi),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Make with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "nib")cat/\Ya callee(strlit "nlen")(sl+l)%w/\Ya callee(strlit "child")child).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1&H2&H3).
assert(Ch:YfX live child).
{ rewrite Ke in Ed;cbn[YET]in Ed;change(memory s1)with(memory s)in M48;rewrite M48 in Ed;exact Ed. }
destruct(YdkT start callee z h hp out sec live kinds cat(sl+l)%w child ret M B AtC Pool Ch H1 H2 H3 Make)as(-> &_&Below&P2).
pose proof(Ydkh start callee z h hp out sec live kinds cat(sl+l)%w child _ lo M B AtC Pool Ch H1 H2 H3 Paths Ks Make)as Q2.
destruct(Ydon start callee z(ValWord hp)M B AtC(ex_intro _ cat(ex_intro _ _(ex_intro _ child(conj H1(conj H2 H3)))))Make)as(hp0&Ptr0&Al0&_&Above&Dz&Bz&TopN).
unfold Yn in Hp,Ptr0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr0;rewrite Hp in Ptr0;injection Ptr0 as<-.
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P2)))))))hp(or_intror eq_refl))as Fit.
unfold Ygy in Fit;destruct(decide(hp=hp))as[_|Nh];[|contradiction];cbn[Yc6]in Fit.
exists hp;split;[reflexivity|split;[|lia]].
apply(Finish z 56 extension_block Fit Mu Gu Dz Bz Below Above Al0 ltac:(cbn;lia)TopN P2 Q2).
Qed.
  Theorem Ydoq {F}(start s t:state 64 F)h hp out sec live kinds lo seg sl nc ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ef_cat s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YUF lo<=w2n hp ->live nc ->Yu4(kinds nc) ->YrH s(w2n hp)lo live kinds seg sl ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")nc ->Ya s(strlit "ck")(Ynl(kinds nc)) ->evaluate(ef_cat,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\Ydoi s t h hp out sec live kinds lo r/\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Lo Inc Pb Ks Sg Sl Nc Ck Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(Hp&_).
destruct(YdkX s(w2n hp)lo live kinds nc Paths Inc Pb)as(k&l&K32&K40&Kn).
unfold ef_cat in Run,At.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Sg,Sl in Args.
destruct(eval s(lc 32))as[v32|]eqn:E32;[|discriminate Args].
destruct(eval s(lc 40))as[v40|]eqn:E40;[|discriminate Args].
cbv beta iota in Args;injection Args as<-.
destruct(Y5J s(strlit "nc")nc 32 v32 Nc E32)as(w32& -> &M32);rewrite K32 in M32;injection M32 as<-.
destruct(Y5J s(strlit "nc")nc 40 v40 Nc E40)as(w40& -> &M40);rewrite K40 in M40;injection M40 as<-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "a")seg/\Ya callee(strlit "al")(n2w(w2n sl)) /\Ya callee(strlit "b")k/\Ya callee(strlit "bl")(n2w(w2n l))).
{ rewrite !n2w_w2n;unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(Ha&Hal&Hb&Hbl).
destruct(YdoY start callee(Yh guestFn_nibbles_concat)M B ltac:(vm_compute;reflexivity)Site)as(hp0&Ptr&HBase&HLim&HAl).
unfold Yn in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
assert(SlB:w2n sl<=w2n hp)by(destruct(proj1 Ks)as[->|(F1&_)];[change(w2n(@n2w 64 0))with 0;lia|lia]).
assert(LB:w2n l<=w2n hp)by(destruct(proj1 Kn)as[->|(F1&_)];[change(w2n(@n2w 64 0))with 0;lia|lia]).
assert(HLv:w2n Yy<=68719476736)by(vm_compute;intro X;discriminate X).
assert(Fit:w2n sl+w2n l+32<dimword 64)by(pose proof HLim as HL2;change scratchStart with 2952790016 in HL2;change(dimword 64)with 18446744073709551616;lia).
assert(Ks':YrH callee(w2n hp)lo live kinds seg(n2w(w2n sl)))by(rewrite n2w_w2n;exact Ks).
assert(Kn':YrH callee(w2n hp)lo live kinds k(n2w(w2n l)))by(rewrite n2w_w2n;exact Kn).
pose proof(YdoV callee z h hp out sec live kinds lo seg k(w2n sl)(w2n l)v C HLim HAl Lo Pool Paths Ks' Kn' Ha Hb Hal Hbl Fit Cat)as Cc.
cbv zeta in Cc;destruct Cc as(-> &PoolZ&PathsZ&NewSl&RoomZ&OldZ&DZ&BZ&KeepSl&AboveZ&TopZ).
set(next:=Yac hp(n2w(w2n sl+w2n l)))in*.
lazymatch type of Tail with evaluate(_,?st)=_=>set(e1:=st)in*end.
assert(We:forall k0 w0,k0<>strlit "cat" ->Ya s k0 w0 ->Ya e1 k0 w0)by(intros k0 w0 X W;unfold e1;apply Yat;[congruence|exact W]).
assert(SumEq:(sl+l)%w=n2w(w2n sl+w2n l))by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
assert(N40:memory e1(nc+n2w 40)%w=panSem.Word l).
{ change(memory z(nc+n2w 40)%w=panSem.Word l);rewrite OldZ;[exact K40|].
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks nc Inc);assert(R:56<=Yc6(kinds nc))by(destruct Pb as[E|E];rewrite E;cbn;lia).
rewrite Yq by lia;lia. }
destruct(Ydop start e1 last h next out sec live kinds lo hp sl nc l ret M B Next PoolZ PathsZ Inc Pb ltac:(rewrite SumEq;exact NewSl)N40 ltac:(apply YaS)ltac:(apply We;[discriminate|exact Sl])ltac:(apply We;[discriminate|exact Nc])ltac:(apply We;[discriminate|exact Ck])Tail)as(r& -> & (hp2&m2&k2&Step2&L2) &Ge).
exists r;split;[reflexivity|split;[|lia]].
exists hp2,m2,k2;split;[|exact L2].
apply(Ydoj s z _ h hp out sec live kinds lo next live kinds hp2 m2 k2).
- split;[exact PoolZ|split;[exact PathsZ|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact KeepSl|split;[constructor;[exact AboveZ|intros a Low _;apply OldZ;lia]|split;[exact DZ|split;[exact BZ|exact TopZ]]]]]]]]].
- exact Step2.
Qed.
  Theorem Ydor {F}(start s t:state 64 F)h hp out sec live kinds lo node seg sl nc ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__delete_ext_finish)s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YUF lo<=w2n hp ->live node ->kinds node=extension_block ->YfX live nc ->nc<>node ->YrH s(w2n hp)lo live kinds seg sl ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "nc")nc ->w2n hp<=w2n Yy ->evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\Ydoi s t h hp out sec live kinds lo r/\(r=n2w 0 \/r=node \/w2n hp<=w2n r).
Proof.
intros M B At Pool Paths Lo In Kn Lc Ne Ks Nd Sg Sl Nc Lim Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&Room&_&_&Ap&Blocks&_&Mem&_).
rewrite Ydog in Run,At;unfold Ydof in Run,At.
assert(G0:eval s(Cmp asm.Equal(lv "nc")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(nc=n2w 0)then n2w 1 else n2w 0)))by(pose proof Nc as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
destruct(bool_decide(nc=n2w 0))eqn:Z.
{ apply(proj1(bool_decide_spec _))in Z;subst nc.
destruct(guard_return _(panLang.Const(n2w 0))_ s t(n2w 0)ret G0 eq_refl Run)as(-> & ->).
exists(n2w 0);split;[reflexivity|split;[|now left]].
exists hp,live,kinds;split;[|now left].
exact(Ydol s(empty_locals s)h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim). }
assert(Nz:nc<>n2w 0)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
assert(Inc:live nc)by(destruct Lc as[E0|I];[contradiction|exact I]).
pose proof(guard_skip _ _ _ s _ G0 Run)as Run1.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _(Ydoa _ _ s G0)))as At1.
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(vk&u&Ek&Body& ->).
destruct(Y5J s(strlit "nc")nc 0 vk Nc Ek)as(tag& -> &Mt).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ s _ Ek eq_refl))as At2.
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=Ynl(kinds nc)).
{ destruct Mem as((Graph&_) &_);destruct(Graph nc Inc)as(T&_);rewrite Mt in T;exact T. }
subst tag.
set(s1:=set_var(strlit "ck")(ValWord(Ynl(kinds nc)))s)in*.
assert(W1:forall k0 w0,k0<>strlit "ck" ->Ya s k0 w0 ->Ya s1 k0 w0)by(intros k0 w0 X W;unfold s1;apply Yat;[congruence|exact W]).
assert(Ck1:Ya s1(strlit "ck")(Ynl(kinds nc)))by apply YaS.
assert(G3:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(if bool_decide(Ynl(kinds nc)=n2w 3)then n2w 1 else n2w 0)))by(pose proof Ck1 as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
assert(G4:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(Ynl(kinds nc)=n2w 0)then n2w 1 else n2w 0)))by(pose proof Ck1 as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
unfold Ydoe in Body,At2.
assert(Cat:Yu4(kinds nc) ->evaluate(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))Ydod panLang.Skip) (Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip)ef_cat),s1)=(Some(panSem.Return ret),u) ->exists r,ret=ValWord r/\Ydoi s1 u h hp out sec live kinds lo r/\(r=n2w 0 \/r=node \/w2n hp<=w2n r)).
{ intros Pb Bd.
assert(G3':eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite G3;destruct Pb as[E|E];rewrite E;vm_compute;reflexivity).
assert(G4':eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)))by(rewrite G4;destruct Pb as[E|E];rewrite E;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ s1 _ G3' Bd)as Bd1.
destruct(Ydob _ _ _ s1 u ret C Bd1)as(_&Bd2).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _(Ydoa _ _ s1 G3')))as At3.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _(Ydoa _ _ s1 G4')))as At4.
destruct(Ydoq start s1 u h hp out sec live kinds lo seg sl nc ret M B At4 Pool Paths Lo Inc Pb Ks ltac:(apply W1;[discriminate|exact Sg])ltac:(apply W1;[discriminate|exact Sl])ltac:(apply W1;[discriminate|exact Nc])Ck1 Bd2)as(r& -> &DG&Ge).
exists r;split;[reflexivity|split;[exact DG|right;right;exact Ge]]. }
destruct(kinds nc)eqn:Kc.
-   exfalso.
assert(G3':eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite G3;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ s1 _ G3' Body)as Bd1.
destruct(Ydob _ _ _ s1 u ret C Bd1)as(Gz&_).
rewrite G4 in Gz;vm_compute in Gz;discriminate Gz.
- destruct(Cat(or_introl eq_refl)Body)as(r& -> &DG&Rr);exists r;split;[reflexivity|split;[exact DG|exact Rr]].
- destruct(Cat(or_intror eq_refl)Body)as(r& -> &DG&Rr);exists r;split;[reflexivity|split;[exact DG|exact Rr]].
-   assert(G3':eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 1)))by(rewrite G3;vm_compute;reflexivity).
destruct(guard_taken _ _ _ s1 u _ G3' Body)as[Tc|(m0&Tn&_)].
2:{ exfalso;unfold Ydod in Tn;destruct(Ya5 _ _ _ _ Tn)as(m1&_&R2).
rewrite evaluate_eqn in R2;cbn[evaluate_body]in R2;repeat match type of R2 with context[match ?x with _=>_ end]=>destruct x end;discriminate R2. }
unfold Ydod in Tc.
destruct(YdO _ _ _ _ _ ltac:(intros a b w R;exact(YiM(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 48)])(lv "nc"))eq_refl _ _ _ R))Tc)as(m&St&Rt).
assert(Nd1:Ya s1(strlit "node")node)by(apply W1;[discriminate|exact Nd]).
assert(Nc1:Ya s1(strlit "nc")nc)by(apply W1;[discriminate|exact Nc]).
pose proof(Ybj _ _ _(n2w 48)Nd1)as A48;unfold increment in A48.
destruct(YbT s1 m _(lv "nc")_ nc A48 Nc1 St)as(_&Cell&Away).
destruct(Ybr _ _ _ _ St)as(Loc&Gl).
destruct(evaluate_invariants _ _ _ _ St)as(Dm&_&Bm&_).
assert(Ndm:Ya m(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nd1).
destruct(YmR m u(lv "node")node ret Ndm Rt)as(-> & ->).
assert(MemT:forall a,memory m a=if decide(a=(node+n2w 48)%w)then panSem.Word nc else memory s a).
{ intros a;destruct(decide _)as[->|Na];[exact Cell|exact(Away a Na)]. }
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[Yc6]in NF.
assert(O48:w2n(node+n2w 48)%w=w2n node+48)by(apply Yq;lia).
assert(Chg:forall a,memory m a<>memory s a ->YxJ live kinds a).
{ intros a X;rewrite MemT in X;destruct(decide _)as[->|_];[|contradiction].
exists node;split;[exact In|rewrite Kn,O48;cbn[Yc6];lia]. }
exists node;split;[reflexivity|split;[|right;now left]].
exists hp,live,kinds;split;[|right;exact In].
split;[|split;[|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[|split;[|split;[exact Dm|split;[exact Bm|exact Lim]]]]]]]]].
+apply(YdkN s m h hp out sec live kinds Pool Gl).
*exact(YdmC h hp kinds live node nc(memory s)(memory m)Blocks In Kn Lc(not_eq_sym(fun E=>Ne(eq_sym E)))Mem MemT).
*apply Away;intro E0;apply(YdkB h hp node kinds live 48 Blocks In(Ap node In)Room);[rewrite Kn;cbn[Yc6];lia|exact E0].
+apply(Ydki s m hp node lo live kinds[48]Blocks In);[|exact Dm|exact Bm| |exact Paths].
*intros o[<-|[]];rewrite Kn;split;[cbn[Yc6];lia|intros _;split;discriminate].
*intros a Ch;rewrite MemT in Ch;destruct(decide _)as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction].
+intros k0 l0 S0;exact(YdkY s m(w2n hp)lo live kinds k0 l0 HpL Dm Bm(fun a X=>or_introl(Chg a X))S0).
+constructor.
*intros a A;change(memory m a=memory s a);apply Away;intro E0;subst a;lia.
*intros a _ Clear;change(memory m a=memory s a);destruct(decide(memory m a=memory s a))as[Yes|No];[exact Yes|exact(False_rect _(Clear(Chg a No)))].
Qed.
End QanO.
Module QT1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN Qbg QaC QQ.
Import lemmas.
Import Qd0 QoR.
Import Parameters.
Import QoR QaQ Qr9 Qaa.
Import Parameters.
Import Qr9 QoR QaC QaN QgM.
Import QaX QAT QbX Qax QAr Q61 QLW Qaj.
Import alignment.
Import QAT QLW Q61 Qam4 Qaf Qax Qgh Qa7 Qam9 Qae QZH QgM Qame Qsr QAr QaSw Qr9 Qam6 Qalg Qam7 QamA QaC Qamf QEV QaZ Qac QU Qalh QaA.
Import SourceSemantics.
Import Qamh QaZ QaC Qbg QaSw Qd0 QanM QanN Qan3 Qax Qaa Qa1 QIW QaA QU QanO QqL Qbe Qaj Qdb Qad Qfj Qac Qame QaL5 QaN Qam3 Q61 QAT QaQ.
  Lemma Ydos {F} g p rest(s t:state 64 F)v:evaluate(Seq(If g p panLang.Skip)rest,s)=(Some(panSem.Return v),t) -> (eval s g=Some(ValWord(n2w 0)) /\evaluate(rest,s)=(Some(panSem.Return v),t)) \/ (exists w,eval s g=Some(ValWord w) /\w<>n2w 0/\(evaluate(p,s)=(Some(panSem.Return v),t) \/exists u,evaluate(p,s)=(None,u) /\evaluate(rest,u)=(Some(panSem.Return v),t))).
Proof.
intros E;destruct(eval s g)as[[[w]| |]|]eqn:G.
{ destruct(decide(w=n2w 0))as[->|Nw];[left;split;[reflexivity|exact(guard_skip _ _ _ s _ G E)]|right;exists w;split;[reflexivity|split;[exact Nw|]]].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E.
assert(Bw:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply(proj1(bool_decide_spec _))in X;contradiction|reflexivity]).
cbn[ValWord]in E;rewrite Bw in E;cbn[negb]in E.
destruct(evaluate(p,s))as[[o|]u]eqn:P;cbv beta iota in E;[left;exact E|right;exists u;split;[reflexivity|exact E]]. }
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E;discriminate E.
Qed.
  Theorem Ydot {F}(start s t:state 64 F)h hp out sec live kinds lo args nib nlen vp vl ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call None(strlit "node_new_leaf")args)s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YB1 hp h kinds live vp vl ->YrH s(w2n hp)lo live kinds nib nlen -> (forall vs,extra.OPT_MMAP(eval s)args=Some vs ->vs=[ValWord nib;ValWord nlen;ValWord vp;ValWord vl]) ->evaluate(panLang.Call None(strlit "node_new_leaf")args,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\Ydoh s t h hp out sec live kinds lo(Yac hp(n2w 64))(fun x=>live x \/x=hp)(Ygy kinds hp leaf_block).
Proof.
intros M B At Pool Paths V Ks ArgsEq Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_).
pose proof(w2n_lt hp)as HpL.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
destruct(Ydnn _ _ _ _ _ Run)as(pc&ls&rt&z&Enter&Make&Mu&Gu).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ rt Enter))as AtC.
destruct Enter as(vs&Args&Look&_);apply ArgsEq in Args;subst vs.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Make with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "nib")nib/\Ya callee(strlit "nlen")nlen/\Ya callee(strlit "vptr")vp/\Ya callee(strlit "vlen")vl).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1&H2&H3&H4).
destruct(YdkL start callee z h hp out sec live kinds nib nlen vp vl ret M B AtC Pool V H1 H2 H3 H4 Make)as(-> &_&Below&P2).
pose proof(Ydkf start callee z h hp out sec live kinds nib nlen vp vl _ lo M B AtC Pool V H1 H2 H3 H4 Paths Ks Make)as Q2.
destruct(Ydoo start callee z(ValWord hp)M B AtC(ex_intro _ nib(ex_intro _ _(ex_intro _ vp(ex_intro _ vl(conj H1(conj H2(conj H3 H4)))))))Make)as(hp0&Ptr0&Al0&_&Above&Dz&Bz&TopN).
unfold Yn in Hp,Ptr0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr0;rewrite Hp in Ptr0;injection Ptr0 as<-.
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P2)))))))hp(or_intror eq_refl))as Fit.
unfold Ygy in Fit;destruct(decide(hp=hp))as[_|Nh];[|contradiction];cbn[Yc6]in Fit.
split;[reflexivity|].
assert(Same:forall n,live n ->(live n \/n=hp) /\Ygy kinds hp leaf_block n=kinds n).
{ intros n I;split;[now left|unfold Ygy;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YkQ(kinds hp));lia|reflexivity]]. }
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
destruct(Ydok z t h _ out sec _ _ lo Mu Gu ltac:(rewrite Dt,Dz;reflexivity)ltac:(rewrite Bt,Bz;reflexivity)P2 Q2)as(P3&Q3&K3).
split;[exact P3|split;[exact Q3|split;[lia|split;[exact Fresh|split;[exact Same|split;[|split;[|split;[exact Dt|split;[exact Bt|exact TopN]]]]]]]]].
- intros k0 l0 S0;apply K3.
exact(Ydka s z hp(Yac hp(n2w 64))lo live kinds _ _ k0 l0 Al0 ltac:(lia)Dz Bz ltac:(intros a A;apply Below;lia)Fresh(fun n I=>proj2(Same n I))S0).
- constructor;[intros a A;rewrite Mu;exact(Above a A)|intros a A _;rewrite Mu;apply Below;lia].
Qed.
Theorem Ydou {F}(start s t:state 64 F)h hp out sec live kinds lo args nib nlen child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call None(strlit "node_new_ext")args)s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YfX live child ->YrH s(w2n hp)lo live kinds nib nlen -> (forall vs,extra.OPT_MMAP(eval s)args=Some vs ->vs=[ValWord nib;ValWord nlen;ValWord child]) ->evaluate(panLang.Call None(strlit "node_new_ext")args,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\Ydoh s t h hp out sec live kinds lo(Yac hp(n2w 56))(fun x=>live x \/x=hp)(Ygy kinds hp extension_block).
Proof.
intros M B At Pool Paths Ch Ks ArgsEq Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_).
pose proof(w2n_lt hp)as HpL.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
destruct(Ydnn _ _ _ _ _ Run)as(pc&ls&rt&z&Enter&Make&Mu&Gu).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ rt Enter))as AtC.
destruct Enter as(vs&Args&Look&_);apply ArgsEq in Args;subst vs.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Make with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "nib")nib/\Ya callee(strlit "nlen")nlen/\Ya callee(strlit "child")child).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1&H2&H3).
destruct(YdkT start callee z h hp out sec live kinds nib nlen child ret M B AtC Pool Ch H1 H2 H3 Make)as(-> &_&Below&P2).
pose proof(Ydkh start callee z h hp out sec live kinds nib nlen child _ lo M B AtC Pool Ch H1 H2 H3 Paths Ks Make)as Q2.
destruct(Ydon start callee z(ValWord hp)M B AtC(ex_intro _ nib(ex_intro _ _(ex_intro _ child(conj H1(conj H2 H3)))))Make)as(hp0&Ptr0&Al0&_&Above&Dz&Bz&TopN).
unfold Yn in Hp,Ptr0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr0;rewrite Hp in Ptr0;injection Ptr0 as<-.
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P2)))))))hp(or_intror eq_refl))as Fit.
unfold Ygy in Fit;destruct(decide(hp=hp))as[_|Nh];[|contradiction];cbn[Yc6]in Fit.
split;[reflexivity|].
assert(Same:forall n,live n ->(live n \/n=hp) /\Ygy kinds hp extension_block n=kinds n).
{ intros n I;split;[now left|unfold Ygy;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(YkQ(kinds hp));lia|reflexivity]]. }
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
destruct(Ydok z t h _ out sec _ _ lo Mu Gu ltac:(rewrite Dt,Dz;reflexivity)ltac:(rewrite Bt,Bz;reflexivity)P2 Q2)as(P3&Q3&K3).
split;[exact P3|split;[exact Q3|split;[lia|split;[exact Fresh|split;[exact Same|split;[|split;[|split;[exact Dt|split;[exact Bt|exact TopN]]]]]]]]].
- intros k0 l0 S0;apply K3.
exact(Ydka s z hp(Yac hp(n2w 56))lo live kinds _ _ k0 l0 Al0 ltac:(lia)Dz Bz ltac:(intros a A;apply Below;lia)Fresh(fun n I=>proj2(Same n I))S0).
- constructor;[intros a A;rewrite Mu;exact(Above a A)|intros a A _;rewrite Mu;apply Below;lia].
Qed.
Definition ln(x:string)(o:N):exp 64:=panLang.Load One(Op asm.Add[lv x;panLang.Const(n2w o)]).
Definition Ydov:exp 64:=panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 32);Panop Mul[lv "idx";panLang.Const(n2w 8)]]).
Definition cb_len:exp 64:=Op asm.Add[panLang.Const(n2w 1);ln "child" 40].
Definition cb_cat:prog 64:=DecCall(strlit "cat")One(strlit "nibbles_concat")[lv "nib";panLang.Const(n2w 1);ln "child" 32;ln "child" 40] (Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 1)))(panLang.Call None(strlit "node_new_leaf")[lv "cat";cb_len;ln "child" 48;ln "child" 56])panLang.Skip) (panLang.Call None(strlit "node_new_ext")[lv "cat";cb_len;ln "child" 48])).
Definition cb_nib:prog 64:=DecCall(strlit "nib")One(strlit "alloc")[panLang.Const(n2w 8)] (Seq(StoreByte(lv "nib")(lv "idx"))(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))(panLang.Call None(strlit "node_new_ext")[lv "nib";panLang.Const(n2w 1);lv "child"])panLang.Skip)cb_cat)).
Definition cb_one:prog 64:=Dec(strlit "child")One Ydov(Dec(strlit "ck")One(ln "child" 0) (Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip)cb_nib)).
Definition Ydow:prog 64:=Seq(If(Cmp asm.Equal(lv "vl")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 12)])panLang.Skip) (panLang.Call None(strlit "node_new_leaf")[lv "node";panLang.Const(n2w 0);ln "node" 160;lv "vl"]).
Definition Ydox:exp 64:=Op asm.And[Cmp asm.NotEqual(panLang.Const(n2w 0))(Cmp asm.Equal(lv "count")(panLang.Const(n2w 1)));Cmp asm.NotEqual(panLang.Const(n2w 0))(Cmp asm.Equal(lv "vl")(panLang.Const(n2w 0)))].
Definition Ydoy:prog 64:=Seq(If(Cmp asm.Equal(lv "count")(panLang.Const(n2w 0)))Ydow panLang.Skip)(Seq(If Ydox cb_one panLang.Skip)(panLang.Return(lv "node"))).
Definition Ydoz:prog 64:=Dec(strlit "count")One(panLang.Const(n2w 0))(Dec(strlit "idx")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq Yb9b(Dec(strlit "vl")One(ln "node" 168)Ydoy)))).
Lemma Ydp0:Yh guestFn__collapse_branch=Ydoz.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydp1 {F}(s:state 64 F)c e v:eval s(Op asm.Add[panLang.Const c;e])=Some v ->exists w,eval s e=Some(ValWord w) /\v=ValWord(c+w)%w.
Proof.
intros E;cbn[eval extra.OPT_MMAP]in E.
destruct(eval s e)as[[[w]| |]|];cbn in E;try discriminate E.
injection E as<-;exists w;split;[reflexivity|rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Lemma word_of(m:YxU)a:m a=panSem.Word(theWord(m a)).
Proof. destruct(m a);reflexivity. Qed.
  Theorem Ydp2 {F}(start s t:state 64 F)h hp out sec live kinds lo nib child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start cb_cat s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YUF lo<=w2n hp ->live child ->Yu4(kinds child) ->YrH s(w2n hp)lo live kinds nib(n2w 1) ->Ya s(strlit "nib")nib ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Ynl(kinds child)) ->evaluate(cb_cat,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\Ydoi s t h hp out sec live kinds lo r/\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Lo Inc Pb Ks Nb Ch Ck Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_).
destruct(YdkX s(w2n hp)lo live kinds child Paths Inc Pb)as(k&l&K32&K40&Kn).
unfold cb_cat in Run,At.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Cat&_&Next&Tail& ->).
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Nb in Args.
destruct(eval s(ln "child" 32))as[v32|]eqn:E32;[|discriminate Args].
destruct(eval s(ln "child" 40))as[v40|]eqn:E40;[|discriminate Args].
cbv beta iota in Args;injection Args as<-.
destruct(Y5J s(strlit "child")child 32 v32 Ch E32)as(w32& -> &M32);rewrite K32 in M32;injection M32 as<-.
destruct(Y5J s(strlit "child")child 40 v40 Ch E40)as(w40& -> &M40);rewrite K40 in M40;injection M40 as<-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?st)=_=>set(callee:=st)in*end.
assert(Hw:Ya callee(strlit "a")nib/\Ya callee(strlit "al")(n2w 1) /\Ya callee(strlit "b")k/\Ya callee(strlit "bl")(n2w(w2n l))).
{ rewrite !n2w_w2n;unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(Ha&Hal&Hb&Hbl).
destruct(YdoY start callee(Yh guestFn_nibbles_concat)M B ltac:(vm_compute;reflexivity)Site)as(hp0&Ptr&HBase&HLim&HAl).
unfold Yn in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
assert(LB:w2n l<=w2n hp)by(destruct(proj1 Kn)as[->|(F1&_)];[change(w2n(@n2w 64 0))with 0;lia|lia]).
assert(Fit:1+w2n l+32<dimword 64)by(pose proof HLim as HL2;change scratchStart with 2952790016 in HL2;change(dimword 64)with 18446744073709551616;lia).
assert(Kn':YrH callee(w2n hp)lo live kinds k(n2w(w2n l)))by(rewrite n2w_w2n;exact Kn).
pose proof(YdoV callee z h hp out sec live kinds lo nib k 1(w2n l)v C HLim HAl Lo Pool Paths Ks Kn' Ha Hb Hal Hbl Fit Cat)as Cc.
cbv zeta in Cc;destruct Cc as(-> &PoolZ&PathsZ&NewSl&RoomZ&OldZ&DZ&BZ&KeepSl&AboveZ&TopZ).
set(next:=Yac hp(n2w(1+w2n l)))in*.
lazymatch type of Tail with evaluate(_,?st)=_=>set(e1:=st)in*end.
assert(We:forall k0 w0,k0<>strlit "cat" ->Ya s k0 w0 ->Ya e1 k0 w0)by(intros k0 w0 X W;unfold e1;apply Yat;[congruence|exact W]).
assert(Ct1:Ya e1(strlit "cat")hp)by apply YaS.
assert(Ch1:Ya e1(strlit "child")child)by(apply We;[discriminate|exact Ch]).
assert(Ck1:Ya e1(strlit "ck")(Ynl(kinds child)))by(apply We;[discriminate|exact Ck]).
pose proof(proj1 Blocks child Inc)as CF.
assert(R:64<=Yc6(kinds child) \/kinds child=extension_block)by(destruct Pb as[E|E];rewrite E;cbn;[left;lia|right;reflexivity]).
assert(Field:forall o,o+8<=Yc6(kinds child) ->memory e1(child+n2w o)%w=memory s(child+n2w o)%w).
{ intros o O;change(memory z(child+n2w o)%w=memory s(child+n2w o)%w);apply OldZ;rewrite Yq by lia;lia. }
assert(SumEq:(n2w 1+l)%w=n2w(1+w2n l))by(rewrite<-word_add_n2w,!n2w_w2n;reflexivity).
assert(L40:forall x,eval e1 cb_len=Some x ->x=ValWord(n2w 1+l)%w).
{ intros x EL;destruct(Ydp1 e1 _ _ _ EL)as(x40&EX& ->).
destruct(Y5J e1(strlit "child")child 40(ValWord x40)Ch1 EX)as(x' &Ex&Mx);injection Ex as<-.
rewrite Field in Mx by(destruct Pb as[E|E];rewrite E;cbn;lia);rewrite K40 in Mx;injection Mx as<-;reflexivity. }
assert(Concat:Ydoh s e1 h hp out sec live kinds lo next live kinds).
{ split;[exact PoolZ|split;[exact PathsZ|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact KeepSl|split;[constructor;[exact AboveZ|intros a Bound _;apply OldZ;lia]|split;[exact DZ|split;[exact BZ|exact TopZ]]]]]]]]]. }
pose proof PoolZ as(_&_&_&_&_&_&_&_&MemZ&_).
pose proof Pool as(_&_&_&_&_&_&_&_&MemS&_).
destruct Pb as[Kl|Ke].
-   assert(G1:eval e1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 1)))=Some(ValWord(n2w 1)))by(pose proof Ck1 as X;unfold Ya in X;cbn[eval lv];rewrite X,Kl;vm_compute;reflexivity).
destruct(guard_taken _ _ _ e1 last _ G1 Tail)as[Tc|(u0&Tn&_)];[|exfalso;exact(Yb9a _ _ _ _ Tn)].
pose proof(reached_child _ _ _ _ _ _ Next(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ e1 _ G1))as At2;cbn in At2.
pose proof(YdkF h next kinds live(memory z)child 48 MemZ Inc ltac:(rewrite Kl;reflexivity))as V0.
change(48+8)with 56 in V0.
assert(ArgsL:forall vs,extra.OPT_MMAP(eval e1)[lv "cat";cb_len;ln "child" 48;ln "child" 56]=Some vs ->vs=[ValWord hp;ValWord(n2w 1+l)%w;ValWord(theWord(memory z(child+n2w 48)%w));ValWord(theWord(memory z(child+n2w 56)%w))]).
{ intros vs A;cbn[extra.OPT_MMAP eval lv]in A;rewrite Ct1 in A.
destruct(eval e1 cb_len)as[x|]eqn:EL;[|discriminate A].
destruct(eval e1(ln "child" 48))as[y|]eqn:E48;[|discriminate A].
destruct(eval e1(ln "child" 56))as[w|]eqn:E56;[|discriminate A].
cbv beta iota in A;injection A as<-.
rewrite(L40 x eq_refl).
destruct(Y5J e1(strlit "child")child 48 y Ch1 E48)as(y' & -> &My).
destruct(Y5J e1(strlit "child")child 56 w Ch1 E56)as(w' & -> &Mw).
change(memory e1)with(memory z)in My,Mw;rewrite My,Mw;reflexivity. }
destruct(Ydot start e1 last h next out sec live kinds lo _ hp(n2w 1+l)%w _ _ ret M B At2 PoolZ PathsZ V0 ltac:(rewrite SumEq;exact NewSl)ArgsL Tc)as(-> &Step).
exists next;split;[reflexivity|split;[|lia]].
exists(Yac next(n2w 64)),(fun x=>live x \/x=next),(Ygy kinds next leaf_block);split;[|right;right;reflexivity].
exact(Ydoj s e1 last h hp out sec live kinds lo next live kinds _ _ _ Concat Step).
-   assert(G1:eval e1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 1)))=Some(ValWord(n2w 0)))by(pose proof Ck1 as X;unfold Ya in X;cbn[eval lv];rewrite X,Ke;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ e1 _ G1 Tail)as Tc.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _(Ydoa _ _ e1 G1)))as At2.
assert(Gc:YfX live(theWord(memory z(child+n2w 48)%w))).
{ destruct MemS as((Graph&_) &_);destruct(Graph child Inc)as(_&Ed);rewrite Ke in Ed;cbn[YET]in Ed.
change(memory z(child+n2w 48)%w)with(memory e1(child+n2w 48)%w);rewrite Field by(rewrite Ke;cbn;lia);exact Ed. }
assert(ArgsE:forall vs,extra.OPT_MMAP(eval e1)[lv "cat";cb_len;ln "child" 48]=Some vs ->vs=[ValWord hp;ValWord(n2w 1+l)%w;ValWord(theWord(memory z(child+n2w 48)%w))]).
{ intros vs A;cbn[extra.OPT_MMAP eval lv]in A;rewrite Ct1 in A.
destruct(eval e1 cb_len)as[x|]eqn:EL;[|discriminate A].
destruct(eval e1(ln "child" 48))as[y|]eqn:E48;[|discriminate A].
cbv beta iota in A;injection A as<-.
rewrite(L40 x eq_refl).
destruct(Y5J e1(strlit "child")child 48 y Ch1 E48)as(y' & -> &My).
change(memory e1)with(memory z)in My;rewrite My;reflexivity. }
destruct(Ydou start e1 last h next out sec live kinds lo _ hp(n2w 1+l)%w _ ret M B At2 PoolZ PathsZ Gc ltac:(rewrite SumEq;exact NewSl)ArgsE Tc)as(-> &Step).
exists next;split;[reflexivity|split;[|lia]].
exists(Yac next(n2w 56)),(fun x=>live x \/x=next),(Ygy kinds next extension_block);split;[|right;right;reflexivity].
exact(Ydoj s e1 last h hp out sec live kinds lo next live kinds _ _ _ Concat Step).
Qed.
Lemma Ydp3 {F}(a b:state 64 F)w e1 e2:evaluate(StoreByte e1 e2,a)<>(Some(panSem.Return w),b).
Proof. intros R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;repeat(match type of R with context[match ?x with _=>_ end]=>destruct x end;cbv beta iota in R);congruence. Qed.
  Lemma Ydp4 {F}(s t:state 64 F)h hp out sec live kinds lo next:YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->aligned 3 hp ->globals t=globals s|+ (strlit "heap_ptr",ValWord next) ->w2n hp<=w2n next -> (forall a,w2n a+8<=w2n hp \/w2n next<=w2n a ->memory t a=memory s a) ->memaddrs t=memaddrs s ->be t=be s ->w2n next<=w2n Yy ->Ydoh s t h hp out sec live kinds lo next live kinds.
Proof.
intros Pool Paths Al G Le Keep D Be Lim.
pose proof Pool as(P&O&R&K&Kn&Ap&Blocks&Fl&Mem&Sec).
pose proof(w2n_lt hp)as HpL.
assert(Old:forall a0,w2n a0+8<=w2n hp ->memory t a0=memory s a0)by(intros a0 A0;apply Keep;now left).
assert(Blk:YjO(w2n next)live kinds).
{ destruct Blocks as(Bf&Bd);split;[intros n I;specialize(Bf n I);lia|exact Bd]. }
split;[|split;[|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[|split;[|split;[exact D|split;[exact Be|exact Lim]]]]]]]]].
- split;[unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|].
split;[rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact O]|].
split;[lia|split;[exact K|split;[exact Kn|split;[exact Ap|split;[exact Blk|split;[exact Fl|split]]]]]].
+apply(Ydic h hp next kinds live(memory t));[lia|].
apply(holds_local _(memory s)(memory t));[|exact Mem].
intros x(n&In&Lw&Up);pose proof(proj1 Blocks n In);apply Old;lia.
+rewrite Old;[exact Sec|rewrite Yq by lia;lia].
- apply(Ydkb s t hp next lo live kinds live kinds Al Le Blocks D Be Old(fun n I=>or_introl I)(fun _ _=>eq_refl)); [intros n M0 NL;contradiction|exact Paths].
- intros k l Sk;exact(Ydka s t hp next lo live kinds live kinds k l Al Le D Be Old(fun n I=>or_introl I)(fun _ _=>eq_refl)Sk).
- constructor;[intros a A;apply Keep;now right|intros a A _;exact(Old a A)].
Qed.
  Theorem Ydp5 {F}(start s t:state 64 F)h hp out sec live kinds lo child idx ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start cb_nib s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YUF lo<=w2n hp ->live child ->kinds child<>hashed_block ->w2n idx<16 ->Ya s(strlit "idx")idx ->Ya s(strlit "child")child ->Ya s(strlit "ck")(Ynl(kinds child)) ->evaluate(cb_nib,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\Ydoi s t h hp out sec live kinds lo r/\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Lo Inc Nh Ib Ix Ch Ck Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(Hp&_&_&_&_&_&Blocks&_).
destruct(YdoZ start s cb_nib M B ltac:(vm_compute;reflexivity)At)as(hp0&Ptr&HBase&HLim&HAl).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
unfold cb_nib in Run,At.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Site&Alloc&_&Next&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 8)v C eq_refl Alloc)as(p&Pp&Grow&Top& -> &Mz&Gz)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Pp;rewrite Hp in Pp;injection Pp as<-.
pose proof(Grow HLim)as Room;change(w2n(@n2w 64 8))with 8 in Room.
set(next:=Yac hp(n2w 8))in*.
lazymatch type of Tail with evaluate(_,?st)=_=>set(e1:=st)in*end.
assert(We:forall k0 w0,k0<>strlit "nib" ->Ya s k0 w0 ->Ya e1 k0 w0)by(intros k0 w0 X W;unfold e1;apply Yat;[congruence|exact W]).
assert(N1:Ya e1(strlit "nib")hp)by apply YaS.
assert(I1:Ya e1(strlit "idx")idx)by(apply We;[discriminate|exact Ix]).
destruct(YdO _ _ _ _ _(fun a b w=>Ydp3 a b w _ _)Tail)as(e2&SB&Rest).
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ SB))as At2.
destruct(YG3(lv "nib")(lv "idx")e1 e2 hp(w2n hp)8 N1 ltac:(lia)SB)as(L2&G2&Keep8).
pose proof(YbpD e1 e2 hp 0(lv "nib")(lv "idx")idx ltac:(intros j J;lia)ltac:(cbn;lia)ltac:(rewrite(proj1 WORD_ADD_0);exact N1)I1 Ib SB)as Pre1.
destruct(evaluate_invariants _ _ _ _ SB)as(D2&_&B2&_).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Da&_&Ba&_).
assert(Raise:Ydoh s e2 h hp out sec live kinds lo next live kinds).
{ apply(Ydp4 s e2 h hp out sec live kinds lo next Pool Paths HAl);[| |intros a A|change(memaddrs e2=memaddrs s);rewrite D2;exact Da|change(be e2=be s);rewrite B2;exact Ba|exact Top].
- rewrite G2;unfold e1;cbn[set_var set_locals globals];rewrite Gz;reflexivity.
- lia.
- rewrite Keep8 by(destruct A;[left|right];lia);change(memory z a=memory s a);rewrite Mz;reflexivity. }
pose proof Raise as(PoolN&PathsN&_).
assert(HA8:w2n hp mod 8=0)by(pose proof HAl as X;apply aligned_w2n in X;exact X).
pose proof(w2n_lt next)as NxL.
assert(Slice:YrH e2(w2n next)lo live kinds hp(n2w 1)).
{ split;[right;split;[change(w2n(@n2w 64 1))with 1;lia|exact Pre1]|split].
- intros x Cx(n&In&Lw&Up);pose proof(proj1 Blocks n In).
pose proof(Ydjr hp(n2w 1)(w2n hp)x HA8(N.le_refl _)ltac:(change(w2n(@n2w 64 1))with 1;lia)Cx);lia.
- intros x Cx;apply YdkW;pose proof(Ydjr hp(n2w 1)(w2n hp)x HA8(N.le_refl _)ltac:(change(w2n(@n2w 64 1))with 1;lia)Cx);lia. }
assert(Ch2:Ya e2(strlit "child")child)by(unfold Ya;rewrite L2;exact(We(strlit "child")child ltac:(discriminate)Ch)).
assert(Ck2:Ya e2(strlit "ck")(Ynl(kinds child)))by(unfold Ya;rewrite L2;exact(We(strlit "ck")(Ynl(kinds child))ltac:(discriminate)Ck)).
assert(N2:Ya e2(strlit "nib")hp)by(unfold Ya;rewrite L2;exact N1).
assert(G3:eval e2(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(if bool_decide(Ynl(kinds child)=n2w 3)then n2w 1 else n2w 0)))by(pose proof Ck2 as X;unfold Ya in X;cbn[eval lv];rewrite X;reflexivity).
destruct(kinds child)eqn:Kc;[contradiction| | |].
-   assert(G0:eval e2(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite G3;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ e2 _ G0 Rest)as Cat.
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _(Ydoa _ _ e2 G0)))as AtC.
destruct(Ydp2 start e2 last h next out sec live kinds lo hp child ret M B AtC PoolN PathsN ltac:(lia)Inc ltac:(rewrite Kc;now left)Slice N2 Ch2 ltac:(rewrite Kc;exact Ck2)Cat)as(r& -> & (h2&m2&k2&St2&L2r) &Ge).
exists r;split;[reflexivity|split;[|lia]];exists h2,m2,k2;split;[exact(Ydoj s e2 last h hp out sec live kinds lo next live kinds h2 m2 k2 Raise St2)|exact L2r].
-   assert(G0:eval e2(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite G3;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ e2 _ G0 Rest)as Cat.
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _(Ydoa _ _ e2 G0)))as AtC.
destruct(Ydp2 start e2 last h next out sec live kinds lo hp child ret M B AtC PoolN PathsN ltac:(lia)Inc ltac:(rewrite Kc;now right)Slice N2 Ch2 ltac:(rewrite Kc;exact Ck2)Cat)as(r& -> & (h2&m2&k2&St2&L2r) &Ge).
exists r;split;[reflexivity|split;[|lia]];exists h2,m2,k2;split;[exact(Ydoj s e2 last h hp out sec live kinds lo next live kinds h2 m2 k2 Raise St2)|exact L2r].
-   assert(G1:eval e2(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 1)))by(rewrite G3;vm_compute;reflexivity).
destruct(guard_taken _ _ _ e2 last _ G1 Rest)as[Tc|(u0&Tn&_)];[|exfalso;exact(Yb9a _ _ _ _ Tn)].
pose proof(reached_child _ _ _ _ _ _ At2(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ e2 _ G1))as AtE;cbn in AtE.
assert(ArgsE:forall vs,extra.OPT_MMAP(eval e2)[lv "nib";panLang.Const(n2w 1);lv "child"]=Some vs ->vs=[ValWord hp;ValWord(n2w 1);ValWord child]).
{ intros vs A;cbn[extra.OPT_MMAP eval lv]in A;rewrite N2,Ch2 in A;injection A as<-;reflexivity. }
destruct(Ydou start e2 last h next out sec live kinds lo _ hp(n2w 1)child ret M B AtE PoolN PathsN(or_intror Inc)Slice ArgsE Tc)as(-> &Step).
exists next;split;[reflexivity|split;[|lia]].
exists(Yac next(n2w 56)),(fun x=>live x \/x=next),(Ygy kinds next extension_block);split;[|right;right;reflexivity].
exact(Ydoj s e2 last h hp out sec live kinds lo next live kinds _ _ _ Raise Step).
Qed.
Lemma Ydp6 {F}(s:state 64 F)e p v:eval s e=Some(ValWord p) ->eval s(panLang.Load One e)=Some v ->memaddrs s p.
Proof.
intros A V;cbn[eval]in V;rewrite A in V;destruct(is_wf_shape _ _)in V;[|discriminate V].
unfold mem_load in V;cbn[mem_load_f ValWord]in V;destruct(classical_dec(pred_set.IN p(memaddrs s)))in V;[exact i|discriminate V].
Qed.
  Lemma Ydp7 {F}(s:state 64 F)x v:memaddrs s=ordinaryDomain ->Ya s x(n2w 0) ->eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const(n2w 0)]))=Some v ->False.
Proof.
intros Dm X E;pose proof(Ybj _ _ _(n2w 0)X)as A0;unfold increment in A0.
pose proof(Ydp6 s _ _ v A0 E)as In;rewrite Dm in In.
assert(Z:(n2w 0+n2w 0:word 64)%w=byte_align(n2w 0))by(vm_compute;reflexivity).
rewrite Z in In;pose proof(Ya25 _ In)as(Lo&_).
change(w2n(@n2w 64 0))with 0 in Lo;change sourceBase with 2701131776 in Lo;lia.
Qed.
  Theorem Ydp8 {F}(start s t:state 64 F)h hp out sec live kinds lo node j ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start cb_one s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YUF lo<=w2n hp ->live node ->kinds node=branch_block ->j<16 ->Ya s(strlit "idx")(n2w j) ->Ya s(strlit "node")node ->evaluate(cb_one,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\Ydoi s t h hp out sec live kinds lo r/\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Lo In Kn J Ix Nd Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
unfold cb_one in Run,At.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vc&u&Ec&Body& ->).
pose proof(Ydly s(strlit "node")(lv "idx")node j Nd Ix)as A0.
change(eval s(panLang.Load One(slot_expr(strlit "node")(lv "idx")))=Some vc)in Ec.
destruct(Y0j s _ _ vc A0 Ec)as(child& -> &Mc).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ec eq_refl))as At1.
set(s0:=set_var(strlit "child")(ValWord child)s)in*.
assert(W0:forall k0 w0,k0<>strlit "child" ->Ya s k0 w0 ->Ya s0 k0 w0)by(intros k0 w0 X W;unfold s0;apply Yat;[congruence|exact W]).
assert(Ch0:Ya s0(strlit "child")child)by apply YaS.
assert(Lc:YfX live child).
{ destruct Mem as((Graph&_) &_);destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YET]in Ed.
specialize(Ed j J);unfold Ylm in Ed;rewrite Mc in Ed;exact Ed. }
destruct(returned_decl _ _ _ _ _ _ _ Body)as(vk&u1&Ek&Body1& ->).
assert(Nz:child<>n2w 0).
{ intros ->;exact(Ydp7 s0(strlit "child")vk(proj2 Ms)Ch0 Ek). }
assert(Inc:live child)by(destruct Lc as[Z|I];[contradiction|exact I]).
destruct(Y5J s0(strlit "child")child 0 vk Ch0 Ek)as(tag& -> &Mt).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ s0 _ Ek eq_refl))as At2.
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=Ynl(kinds child)).
{ destruct Mem as((Graph&_) &_);destruct(Graph child Inc)as(T&_);change(memory s0 child)with(memory s child)in Mt;rewrite Mt in T;exact T. }
subst tag.
set(s1:=set_var(strlit "ck")(ValWord(Ynl(kinds child)))s0)in*.
assert(W1:forall k0 w0,k0<>strlit "ck" ->Ya s0 k0 w0 ->Ya s1 k0 w0)by(intros k0 w0 X W;unfold s1;apply Yat;[congruence|exact W]).
assert(Ck1:Ya s1(strlit "ck")(Ynl(kinds child)))by apply YaS.
destruct(Ydob _ _ _ s1 u1 ret C Body1)as(Gz&Rest).
assert(Nh:kinds child<>hashed_block).
{ intro Hk;pose proof Ck1 as X;unfold Ya in X;cbn[eval lv]in Gz;rewrite X,Hk in Gz;vm_compute in Gz;discriminate Gz. }
assert(G0:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)))by exact Gz.
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _(Ydoa _ _ s1 G0)))as At3.
assert(Ib:w2n(@n2w 64 j)<16)by(rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);exact J).
destruct(Ydp5 start s1 u1 h hp out sec live kinds lo child(n2w j)ret M B At3 Pool Paths Lo Inc Nh Ib ltac:(apply W1;[discriminate|apply W0;[discriminate|exact Ix]])ltac:(apply W1;[discriminate|exact Ch0])Ck1 Rest)as(r& -> &DG&Ge).
exists r;split;[reflexivity|split;[exact DG|exact Ge]].
Qed.
  Lemma Ydp9 {F}(s t:state 64 F):evaluate(cb_cat,s)<>(None,t).
Proof. intro E;unfold cb_cat in E;destruct(YcIg _ _ _ _ _ _ _ E)as(en&last&_&R&_);destruct(Ya5 _ _ _ _ R)as(u&_&T);exact(Yb9a _ _ _ _ T). Qed.
Lemma YdpA {F}(s t:state 64 F):evaluate(cb_nib,s)<>(None,t).
Proof.
intro E;unfold cb_nib in E;destruct(YcIg _ _ _ _ _ _ _ E)as(en&last&_&R&_).
destruct(Ya5 _ _ _ _ R)as(u&_&R2);destruct(Ya5 _ _ _ _ R2)as(u2&_&R3);exact(Ydp9 _ _ R3).
Qed.
Lemma YdpB {F}(s t:state 64 F):evaluate(cb_one,s)<>(None,t).
Proof.
intro E;unfold cb_one in E;destruct(Yd3 _ _ _ _ _ _ E)as(v&u&_&R&_);destruct(Yd3 _ _ _ _ _ _ R)as(v2&u2&_&R2&_).
destruct(Ya5 _ _ _ _ R2)as(u3&_&R3);exact(YdpA _ _ R3).
Qed.
Lemma YdpC {F}(s t:state 64 F):evaluate(Ydow,s)<>(None,t).
Proof. intro E;unfold Ydow in E;destruct(Ya5 _ _ _ _ E)as(u&_&T);exact(Yb9a _ _ _ _ T). Qed.
Lemma YdpD {F}(a b:state 64 F)w:evaluate(Yb9b,a)<>(Some(panSem.Return w),b).
Proof. intro R;assert(Ft:ordinary_with_bytes Yb9b=true)by(vm_compute;reflexivity);pose proof(YfU Yb9b Ft _ _ _ R)as Q;exact Q. Qed.
  Theorem YdpE {F}(start s t:state 64 F)h hp out sec live kinds lo node ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__collapse_branch)s ->YnO s h hp out sec live kinds ->YhG s(w2n hp)lo live kinds ->YUF lo<=w2n hp ->live node ->kinds node=branch_block ->Ya s(strlit "node")node ->w2n hp<=w2n Yy ->evaluate(Yh guestFn__collapse_branch,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\Ydoi s t h hp out sec live kinds lo r/\(r=node \/w2n hp<=w2n r).
Proof.
intros M B At Pool Paths Lo In Kn Nd Lim Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
rewrite Ydp0 in Run,At;unfold Ydoz in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Ix0:Ya entry(strlit "idx")(n2w 0))by(unfold entry;apply Yat;[discriminate|apply YaS]).
assert(I0:Ya entry(strlit "i")(n2w 0))by(unfold entry;apply YaS).
assert(Nd0:Ya entry(strlit "node")node)by(unfold entry;apply Yat;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|exact Nd]]]).
destruct(YdO _ _ _ _ _(fun a b w=>YdpD a b w)Run)as(m&Sc&Rest).
assert(Z16:(0:N)<=16)by lia.
assert(Z16':(0:N)<16)by lia.
destruct(Yb9f entry m 0 Z16 I0(ex_intro _ 0(conj Z16' Ix0))Sc)as(j&J&IxM).
pose proof(YgH no_reads(@Yh3 F)Yb9b eq_refl entry m None C Sc)as Obs.
assert(MemM:memory m=memory s)by exact(f_equal fst Obs).
assert(GlM:globals m=globals s)by exact(f_equal snd Obs).
destruct(evaluate_invariants _ _ _ _ Sc)as(DmM&_&BeM&_).
assert(NdM:Ya m(strlit "node")node).
{ unfold Ya;rewrite(Ybg(strlit "node")Yb9b eq_refl _ _ _ Sc Logic.I);exact Nd0. }
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Sc))as AtR.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(vv&u&Ev&Body& ->).
destruct(Y5J m(strlit "node")node 168 vv NdM Ev)as(vl& -> &Mvl).
pose proof(reached_child _ _ _ _ _ _ AtR(dec_run _ _ _ _ m _ Ev eq_refl))as AtB.
set(m1:=set_var(strlit "vl")(ValWord vl)m)in*.
assert(Step0:Ydoh s m1 h hp out sec live kinds lo hp live kinds).
{ apply(Ydol s m1 h hp out sec live kinds lo);[exact MemM|exact GlM|change(memaddrs m=memaddrs s);rewrite DmM;reflexivity|change(be m=be s);rewrite BeM;reflexivity|exact Pool|exact Paths|exact Lim]. }
pose proof Step0 as(P1&Q1&_).
assert(Nd1:Ya m1(strlit "node")node)by(unfold m1;apply Yat;[discriminate|exact NdM]).
assert(Ix1:Ya m1(strlit "idx")(n2w j))by(unfold m1;apply Yat;[discriminate|exact IxM]).
assert(Vl1:Ya m1(strlit "vl")vl)by(unfold m1;apply YaS).
assert(C1:code m1=Yi)by(change(code m=Yi);rewrite(evaluate_code_invariant _ _ _ _ Sc);exact C).
unfold Ydoy in Body,AtB.
destruct(Ydos _ _ _ m1 u ret Body)as[(G0&Body2)|(w&Gw&Nw& [Zr|(u0&Zn&_)])].
- pose proof(reached_child _ _ _ _ _ _ AtB(seq_right_run _ _ _ _(Ydoa _ _ m1 G0)))as AtS.
destruct(Ydos _ _ _ m1 u ret Body2)as[(G1&Ret)|(w1&Gw1&Nw1& [One|(u0&On&_)])].
+destruct(YmR m1 u(lv "node")node ret Nd1 Ret)as(-> & ->).
exists node;split;[reflexivity|split;[|now left]].
exists hp,live,kinds;split;[|right;exact In].
exact(Ydoj s m1 _ h hp out sec live kinds lo hp live kinds hp live kinds Step0(Ydol m1 _ h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl P1 Q1 Lim)).
+pose proof(reached_child _ _ _ _ _ _ AtS(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ m1 _ Gw1))as AtO.
assert(Tk:negb(bool_decide(w1=n2w 0))=true)by(destruct(bool_decide(w1=n2w 0))eqn:X;[apply(proj1(bool_decide_spec _))in X;contradiction|reflexivity]).
cbn in AtO;rewrite Tk in AtO.
destruct(Ydp8 start m1 u h hp out sec live kinds lo node j ret M B AtO P1 Q1 Lo In Kn J Ix1 Nd1 One)as(r& -> & (h2&m2&k2&St2&L2) &Ge).
exists r;split;[reflexivity|split;[|right;exact Ge]].
exists h2,m2,k2;split;[exact(Ydoj s m1 u h hp out sec live kinds lo hp live kinds h2 m2 k2 Step0 St2)|exact L2].
+exfalso;exact(YdpB _ _ On).
-   pose proof(reached_child _ _ _ _ _ _ AtB(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ m1 _ Gw))as AtZ.
assert(Tk:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply(proj1(bool_decide_spec _))in X;contradiction|reflexivity]).
cbn in AtZ;rewrite Tk in AtZ.
unfold Ydow in Zr,AtZ.
destruct(Ydob _ _ _ m1 u ret C1 Zr)as(Gv&Tl).
pose proof(reached_child _ _ _ _ _ _ AtZ(seq_right_run _ _ _ _(Ydoa _ _ m1 Gv)))as AtT.
pose proof P1 as(_&_&_&_&_&_&_&_&Mem1&_).
pose proof(YdkF h hp kinds live(memory m1)node 160 Mem1 In ltac:(rewrite Kn;reflexivity))as V0.
change(160+8)with 168 in V0;change(memory m1)with(memory m)in V0;rewrite Mvl in V0;cbn[theWord]in V0.
assert(Ks0:YrH m1(w2n hp)lo live kinds node(n2w 0)).
{ split;[now left|split;[intros x(i&I&_);change(w2n(@n2w 64 0))with 0 in I;lia|intros x(i&I&_);change(w2n(@n2w 64 0))with 0 in I;lia]]. }
assert(ArgsZ:forall vs,extra.OPT_MMAP(eval m1)[lv "node";panLang.Const(n2w 0);ln "node" 160;lv "vl"]=Some vs ->vs=[ValWord node;ValWord(n2w 0);ValWord(theWord(memory m(node+n2w 160)%w));ValWord vl]).
{ intros vs A;cbn[extra.OPT_MMAP eval lv]in A;rewrite Nd1,Vl1 in A.
destruct(eval m1(ln "node" 160))as[y|]eqn:E1;[|discriminate A].
cbv beta iota in A;injection A as<-.
destruct(Y5J m1(strlit "node")node 160 y Nd1 E1)as(y' & -> &My).
change(memory m1)with(memory m)in My;rewrite My;reflexivity. }
destruct(Ydot start m1 u h hp out sec live kinds lo _ node(n2w 0)_ vl ret M B AtT P1 Q1 V0 Ks0 ArgsZ Tl)as(-> &Step).
exists hp;split;[reflexivity|split;[|right;lia]].
exists(Yac hp(n2w 64)),(fun x=>live x \/x=hp),(Ygy kinds hp leaf_block);split;[|right;right;reflexivity].
exact(Ydoj s m1 u h hp out sec live kinds lo hp live kinds _ _ _ Step0 Step).
- exfalso;exact(YdpC _ _ Zn).
Qed.
End QT1.
