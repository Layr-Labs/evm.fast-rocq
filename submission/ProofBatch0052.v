From Candidate Require Import ProofBatch0051 ProofBatch0005 ProofBatch0027 ProofBatch0003 ProofBatch0002 ProofBatch0029 ProofBatch0045 ProofBatch0044 ProofBatch0011 ProofBatch0000 ProofBatch0001 ProofBatch0010 ProofBatch0004 ProofBatch0032 ProofBatch0012 ProofBatch0006 ProofBatch0021 ProofBatch0049 ProofBatch0040 ProofBatch0023 ProofBatch0007 ProofBatch0033 ProofBatch0009 ProofBatch0046 ProofBatch0038 ProofBatch0042 ProofBatch0024 ProofBatch0020 ProofBatch0013 ProofBatch0035 ProofBatch0041 ProofBatch0028 ProofBatch0036 ProofBatch0014 ProofBatch0043 ProofBatch0034 ProofBatch0017 ProofBatch0050 ProofBatch0025 ProofBatch0026 ProofBatch0022 ProofBatch0037 ProofBatch0018 ProofBatch0039 ProofBatch0047 ProofBatch0008 ProofBatch0030 ProofBatch0031.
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
Import Parameters.
Import QaWj Qa1C Qa6w Qa1B Qa7 Q7F QaWb QaWa Qa1I QgX Q53 Qa0Y Qar Qa76 Qa18 QaWd QaWS QaQ QAr Qr9 QaVs QaVt Qae Qaa QT QQ QN QU QaC QaZ Qa72 QaWZ Qbg QaK QaO QbC QaWc.
Open Scope N_scope.
Local Opaque evaluate Yi.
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
Theorem YcnI {F}(s t:state 64 F) (hp fp sp db originals top input size:word 64)n lo hi frames kinds live:Yro s hp fp sp top frames 1 ->YoM s db originals n lo hi ->w2n originals+16*n<=w2n hp ->active_witness_records s hp lo hi kinds live top frames ->separated_record_arrays(memory s)top frames kinds live ->Ykp s hp lo hi kinds live ->Ya s(strlit "db")db ->Ya s(strlit "cur_p")input ->Ya s(strlit "cur_n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->evaluate(snd YhK,s)=(None,t) ->exists next scratch top' frames' mode ks more,w2n hp<=w2n next/\Yro t next fp scratch top' frames' mode/\ YoM t db originals n lo hi/\ active_witness_records t next lo hi ks more top' frames' /\ separated_record_arrays(memory t)top' frames' ks more/\ Ykp t next lo hi ks more/\ Ycmx(w2n hp)live more/\YO0 s t hp/\ (forall n0,live n0 ->ks n0=kinds n0) /\ (forall k w,k<>YbB ->k<>YeL ->k<>strlit "result" ->k<>strlit "slot" ->Ya s k w ->Ya t k w) /\ ((mode=0/\exists child,Ya t(strlit "result")child/\YfX more child) \/ (mode=2/\exists f,frames'=f::frames/\ (f=ExtensionFrame \/f=BranchFrame 0) /\Ya t(strlit "slot")(YaAC f))).
Proof.
intros(M&Ptrs&Order&Top&Mode&Chain&Owners&_)Owned Size Rows Separated Forest Db Input SizeArg Low High Cap Whole.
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
destruct(YcnH callee z hp fp sp input size lo hi kinds live val M Ptrs Order P N Low High Cap Forest Call)as(forest_heap&ks&more&Heap&_& (Blocks&Graph&Values) &Extends&NewAbove&Fields).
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
split;[|exact(conj NewAbove(conj Old(conj(fun n0 H=>proj2(Extends n0 H))(conj Locals Choice))))].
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
End QaWk.
Module QaWl.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qar Qax Qa1 Qsg Qa10 QtU Qa0Z Qa0w QaVb QaVY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcnJ(ptr len hash:word 64):panSem.v 64:=panSem.RStruct[ValWord(n2w 1);ValWord ptr;ValWord len;ValWord hash].
Local Example reference_database_lookup:FLOOKUP Yi(strlit "nodedb_lookup")=Some([(strlit "db",One);(strlit "hash",One)], (Yh guestFn_nodedb_lookup,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem YcnK {F}(s t:state 64 F)hp fp sp db arr count lo hi input size ptr len hash:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi -> (forall en,framed s en hp fp sp ->Ycjm en db arr count lo hi) ->evaluate(Yh guestFn__resolve_step,s)= (Some(panSem.Return(YcnJ ptr len hash)),t) ->lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros M Arena Order Db P N Low High Owned Run.
unfold Yh in Run;cbn[guestFn__resolve_step panLang.body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it&v&_&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err&u&_&Prefix& ->).
lazymatch type of Prefix with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(YaG0 _ _ _ _ start u _(proj1 M)Prefix)as(args&pc&ls&rt&item&z&_&Look&Read&Rest).
set(entry:=set_locals ls(dec_clock start))in*.
assert(Pre:framed s entry hp fp sp)by(split;[exact M|split;[exact Order|split;[exact Arena|split;repeat split;intros;reflexivity]]]).
pose proof(Y0d _ _ _ _ Look s entry z hp fp sp item Pre Read)as Post.
destruct(YaFY _ _ _ _ entry z item Look(proj1 M)Read)as(tag&key&keylen&total& ->).
lazymatch type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in*end.
assert(It:FLOOKUP(locals parsed)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord key;ValWord keylen;ValWord total]))by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply Y8F in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(YaG1 _ _ _ _ parsed _ _ Inline)as(a&b&c&d&_&B&C&_&Val&_).
unfold YcnJ in Val;injection Val as _ BP CN _.
assert(Pt:Ya parsed(strlit "p")input)by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Nt:Ya parsed(strlit "n")size)by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
cbn[eval]in B,C;rewrite Pt in B;rewrite Nt in C;injection B as VB;injection C as VC;subst b c;injection BP as WP;injection CN as WN;subst ptr len;exact(conj Low High). }
apply Y8F in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(YaG1 _ _ _ _ _ _ _ Empty)as(a&b&c&d& [= <-] &_&_&_&Val&_);discriminate Val. }
assert(Code:code parsed=Yi)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed _ _ Code Lookup)as DBCall.
destruct(Ybd _ _ _ _ _ _ _ _ DBCall)as(vs&body&db_ls&db_sh&ret&looked&final&Args&DbLook&DbRun&Tail& ->).
assert(DbP:Ya parsed(strlit "db")db)by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Db).
cbn[extra.OPT_MMAP eval]in Args;rewrite DbP,It in Args;injection Args as<-.
unfold lookup_code in DbLook;rewrite Code,reference_database_lookup in DbLook.
destruct(_&&_)%bool;[injection DbLook as<- <- <-|discriminate DbLook].
lazymatch type of DbRun with evaluate(_,?st)=_=>set(db_entry:=st)in*end.
destruct(Ycjr db_entry looked ret DbRun)as[Miss|(vp&vn&Hit)].
{ subst ret.
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,?st)=_=>set(current:=st)in*;assert(Guard:eval current g=Some(ValWord(n2w 1)))by(unfold current;cbn[eval set_var set_locals locals Y0Z];rewrite FLOOKUP_UPDATE;reflexivity)end.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite Guard in Tail.
lazymatch type of Tail with context[evaluate(DecCall ?k ?sh ?f ?es ?body,?st)] =>destruct(evaluate(DecCall k sh f es body,st))as[[out|]res]eqn:MissRun end.
2:{ exfalso;eapply Y7w;[|exact MissRun];reflexivity. }
injection Tail as CodeMiss Last;rewrite CodeMiss,Last in MissRun.
destruct(Ybd _ _ _ _ _ _ _ _ MissRun)as(As&f&Ls&Rt&n&a&b&_&_&_&End&_).
destruct(YaG1 _ _ _ _ _ _ _ End)as(x&y&w&zz& [= <-] &_&_&_&Val&_);discriminate Val. }
subst ret.
apply Y8F in Tail;[|reflexivity];destruct Tail as[Missing|Found].
{ destruct(Ybd _ _ _ _ _ _ _ _ Missing)as(As&f&Ls&Rt&n&a&b&_&_&_&End&_).
destruct(YaG1 _ _ _ _ _ _ _ End)as(x&y&w&zz& [= <-] &_&_&_&Val&_);discriminate Val. }
lazymatch type of Found with evaluate(_,?st)=_=>set(current:=st)in*end.
destruct(YaG1 _ _ _ _ current _ _ Found)as(a&b&c&d&_&B' &C' &_&Val&_).
assert(R:FLOOKUP(locals current)(strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);vp;vn]))by(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in B',C';rewrite R in B',C';injection B' as<-;injection C' as<-.
unfold YcnJ in Val;injection Val as _ Pv Nv _;subst vp vn.
assert(Keep:framed s db_entry hp fp sp)by exact Post.
destruct(Ycjo db_entry looked db key arr count lo hi ptr len Code eq_refl eq_refl(Owned _ Keep)DbRun)as(_&_&_&Span).
exact Span.
Qed.
End QaWl.
Module QaWm.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import QaVs QaVt QtU Qad Qae QaS.
Open Scope N_scope.
Theorem YcnL {F}(orig en:state 64 F) (hp fp sp db arr:word 64)n lo hi:Yn orig hp ->w2n hp<=w2n Yy ->w2n arr+16*n<=w2n hp ->YoM orig db arr n lo hi ->QtU.framed orig en hp fp sp ->YoM en db arr n lo hi.
Proof.
intros Hp Top Size Owner(_&Order&Pointers& (Dom&Endian&Kept) &_).
destruct Order as(_&Bound&Below&_).
assert(Floor:YaJ(w2n hp)(globals en))by(exists hp;split;[exact(proj1 Pointers)|lia]).
apply(Yckz orig en db arr n lo hi hp Owner Hp Floor Dom Endian).
- intros a Above Low;apply Kept;lia.
- apply(Ycl0 orig en arr hp n lo hi Size(proj2(Yckw orig db arr n lo hi Owner))).
intros a Above BelowHp;apply Kept;lia.
Qed.
End QaWm.
Module QaWn.
Import Base.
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
Import QaWa Qa17 Qa0m QgX QyP QaWl QaWm QaVs Qar Qad QQ QN QT QU Qbg Qda QZ Qdd QaC QhC Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition slot_row_index:exp 64:=Panop Mul[loc "slot";Const(n2w 16)].
Local Definition slot_row_address:=Op Add[loc "arr";slot_row_index].
Local Definition slot_size_address:=Op Add[loc "arr";slot_row_index;Const(n2w 8)].
Local Definition resolve_slot_args:=[loc "db";panLang.Load One slot_row_address;panLang.Load One slot_size_address].
Local Definition resolve_slot_call:=DecCall(strlit "r")(Comb[One;One;One;One]) (strlit "_resolve_step")resolve_slot_args YaCZ.
Local Lemma resolution_arm_shape:YaH3=Dec(strlit "arr")One(panLang.Load One(increment YbB(n2w 24)))resolve_slot_call.
Proof. reflexivity. Qed.
Local Lemma slot_rows_eval {F}(s:state 64 F)arr j:Ya s(strlit "arr")arr ->Ya s(strlit "slot")(n2w j) ->eval s slot_row_address=Some(ValWord(YmG arr(n2w j))) /\ eval s slot_size_address=Some(ValWord(YmG arr(n2w j)+n2w 8)%w).
Proof.
intros A J;unfold slot_row_address,slot_size_address,slot_row_index.
cbn[loc eval extra.OPT_MMAP];rewrite !A,!J;unfold YmG,Yg1.
change(Some(ValWord(arr+(n2w j*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w j*n2w 16)%w) /\ Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+n2w j*n2w 16)+n2w 8)%w)).
rewrite !(proj1 WORD_ADD_0),WORD_ADD_ASSOC;split;reflexivity.
Qed.
Theorem YcnM {F}(s t:state 64 F) (hp fp sp db originals record descriptors:word 64)n dcount j lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->w2n hp<=w2n Yy ->w2n originals+16*n<=w2n hp ->YoM s db originals n lo hi ->Ycmo s record descriptors dcount lo hi ->j<dcount ->Ya s YbB record ->Ya s(strlit "slot")(n2w j) ->Ya s(strlit "db")db ->evaluate(YaH3,s)=(None,t) ->exists(en mid finish:state 64 F)value input size,Yj en=Yj s/\Ya en(strlit "db")db/\ t=YcX s(YcX(set_var(strlit "arr")(ValWord descriptors)s)finish(strlit "r"))(strlit "arr") /\ lo<=w2n input/\w2n input+w2n size<=hi/\ Ya en(strlit "p")input/\Ya en(strlit "n")size/\ evaluate(Yh guestFn__resolve_step,en)=(Some(panSem.Return value),mid) /\ evaluate(YaCZ,set_var(strlit "r")value(set_locals(locals(set_var(strlit "arr")(ValWord descriptors)s))mid))=(None,finish) /\ (forall ptr len hash,value=YcnJ ptr len hash ->lo<=w2n ptr/\w2n ptr+w2n len<=hi).
Proof.
intros M Arena Order Top OldSize Owner(Descriptor&Rows)Index TopLocal Slot Db Run.
rewrite resolution_arm_shape in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Read&Body& ->).
destruct(YgT _ _ _ Read)as(a& ->).
pose proof(YlY _ _ _ _(Ybj _ _ _ _ TopLocal)Read)as Cell.
rewrite Descriptor in Cell;injection Cell as<-.
set(entry:=set_var(strlit "arr")(ValWord descriptors)s)in*.
change(evaluate(resolve_slot_call,entry)=(None,u))in Body.
destruct(Yhn _ _ _ _ _ _ _ Body)as(args&pc&ls&rt&value&mid&finish&Args&Look&Call&Tail& ->).
assert(DbE:Ya entry(strlit "db")db)by(apply Yat;[discriminate|exact Db]).
assert(SlotE:Ya entry(strlit "slot")(n2w j))by(apply Yat;[discriminate|exact Slot]).
destruct(slot_rows_eval entry descriptors j(YaS _ _ _)SlotE)as(A&B).
cbn[resolve_slot_args extra.OPT_MMAP loc]in Args.
change(eval entry(loc "db"))with(FLOOKUP(locals entry)(strlit "db"))in Args.
rewrite DbE in Args;cbn[option.OPTION_BIND]in Args.
destruct(eval entry(panLang.Load One slot_row_address))as[x|]eqn:X in Args;[|discriminate Args].
destruct(eval entry(panLang.Load One slot_size_address))as[y|]eqn:Y in Args;[|discriminate Args].
destruct(YgT _ _ _ X)as(input& ->).
destruct(YgT _ _ _ Y)as(size& ->).
injection Args as<-.
pose proof(YlY _ _ _ _ A X)as PX.
pose proof(YlY _ _ _ _ B Y)as PY.
destruct(Rows j Index)as(q&n0&Old&Span).
destruct Old as(OldP&OldN).
change(memory s(YmG descriptors(n2w j))=panSem.Word input)in PX.
change(memory s(YmG descriptors(n2w j)+n2w 8)%w=panSem.Word size)in PY.
rewrite OldP in PX;injection PX as EqP;subst q.
rewrite OldN in PY;injection PY as EqN;subst n0.
assert(Fn:FLOOKUP Yi(strlit "_resolve_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)], (Yh guestFn__resolve_step,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code entry)with(code s)in Look.
rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look; [injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
destruct Span as(L&_&H).
exists callee,mid,finish,value,input,size.
do 3(split;[reflexivity|]).
split;[exact L|split;[exact H|split;[reflexivity|split;[reflexivity|split;[exact Call|split;[exact Tail|]]]]]].
intros ptr len hash Eq;rewrite Eq in Call.
refine(YcnK callee mid hp fp sp db originals n lo hi input size ptr len hash M Arena Order eq_refl eq_refl eq_refl L H _ Call).
intros en Framed.
apply(Yckw en db originals n lo hi).
exact(YcnL callee en hp fp sp db originals n lo hi(proj1 Arena)Top OldSize Owner Framed).
Qed.
End QaWn.
Module QaWo.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QaVa QT Qdd QaVY.
Open Scope N_scope.
Local Definition YcnN:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].
Local Definition YcnO:=panLang.Load One(RField 1(Var Local(strlit "r"))):exp 64.
Local Definition YcnP:exp 64:=panLang.Load One(Op Add[RField 1(Var Local(strlit "r"));Const(n2w 8)]).
Local Definition YcnQ:exp 64:=panLang.RStruct[Const(n2w 1);YcnO;YcnP].
Theorem YcnR {F}(s t:state 64 F)out:evaluate(Yh guestFn_nodedb_lookup,s)=(Some(panSem.Return out),t) ->out=Y0Z(n2w 0)(n2w 0)(n2w 0) \/exists p n,out=Y0Z(n2w 1)p n.
Proof.
intro Run.
destruct(Ycjl(Yh guestFn_nodedb_lookup)s t out eq_refl Run)as(e&entry&In&_&Return).
change(List.In e[YcnN;YcnQ])in In.
destruct In as[<-|[<-|[]]].
- left;injection Return as<-;reflexivity.
- right;unfold YcnQ in Return;cbn[eval extra.OPT_MMAP]in Return.
destruct(eval entry YcnO)as[a|]eqn:A in Return;[|discriminate Return].
destruct(eval entry YcnP)as[b|]eqn:B in Return;[|discriminate Return].
destruct(YgT _ _ _ A)as(p& ->).
destruct(YgT _ _ _ B)as(n& ->).
exists p,n;injection Return as<-;reflexivity.
Qed.
End QaWo.
Module QaWp.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWo Qsg Qa10 Qa1 Qax QT QN QU Qda Qa0Z.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma YcnS {F}(s t entry:state 64 F)answer:evaluate(Yh guestFn_nodedb_lookup,s)=(Some(panSem.Return answer),t) ->FLOOKUP(locals entry)(strlit "r")=Some answer ->exists p n,eval entry(RField 1(loc "r"))=Some(ValWord p) /\ eval entry(RField 2(loc "r"))=Some(ValWord n).
Proof.
intros Run Binding.
destruct(YcnR s t answer Run)as[->|(p&n& ->)].
- exists(n2w 0),(n2w 0);cbn[eval loc];rewrite Binding;split;reflexivity.
- exists p,n;cbn[eval loc];rewrite Binding;split;reflexivity.
Qed.
Theorem YcnT {F}(s t:state 64 F)input size(p n:panSem.v 64)hash:code s=Yi ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->evaluate(Yh guestFn__resolve_step,s)= (Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);p;n;ValWord hash])),t) ->exists ptr len,p=ValWord ptr/\n=ValWord len.
Proof.
intros C P N Run.
unfold Yh in Run;cbn[guestFn__resolve_step panLang.body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it&v&_&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err&u&_&Prefix& ->).
lazymatch type of Prefix with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(YaG0 _ _ _ _ start u _ C Prefix)as(args&pc&ls&rt&item&z&_&Look&Read&Rest).
lazymatch type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in*end.
apply Y8F in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(YaG1 _ _ _ _ parsed _ _ Inline)as(a&b&c&d&_&B&L&_&Val&_).
assert(Pt:Ya parsed(strlit "p")input)by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Nt:Ya parsed(strlit "n")size)by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
cbn[eval]in B,L;rewrite Pt in B;rewrite Nt in L;injection B as<-;injection L as<-.
injection Val as _ BP NL _;exists input,size;split;congruence. }
apply Y8F in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(YaG1 _ _ _ _ _ _ _ Empty)as(a&b&c&d& [= <-] &_&_&_&Value&_).
discriminate Value. }
assert(Code:code parsed=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C).
pose proof(after_mpt_guard _ _ _ parsed _ _ Code Lookup)as DbCall.
destruct(Ybd _ _ _ _ _ _ _ _ DbCall)as(vs&body&db_ls&db_sh&answer&looked&final&_&DbLook&DbRun&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "nodedb_lookup")=Some([(strlit "db",One);(strlit "hash",One)],(Yh guestFn_nodedb_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in DbLook;rewrite Code,Fn in DbLook.
destruct(_&&_)%bool in DbLook;[injection DbLook as<- <- <-|discriminate DbLook].
apply Y8F in Tail;[|reflexivity];destruct Tail as[Missing|Found].
{ destruct(Ybd _ _ _ _ _ _ _ _ Missing)as(As&f&Ls&Rt&n0&a&b&_&_&_&End&_).
destruct(YaG1 _ _ _ _ _ _ _ End)as(x&y&w&zz& [= <-] &_&_&_&Val&_).
discriminate Val. }
lazymatch type of Found with evaluate(_,?st)=_=>set(current:=st)in*end.
destruct(YaG1 _ _ _ _ current _ _ Found)as(a&b&c&d&_&B&L&_&Val&_).
assert(Binding:FLOOKUP(locals current)(strlit "r")=Some answer)by(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcnS _ _ current answer DbRun Binding)as(ptr&len&R&W).
change(eval current(RField 1(loc "r"))=Some b)in B.
change(eval current(RField 2(loc "r"))=Some c)in L.
rewrite R in B;rewrite W in L;injection B as<-;injection L as<-.
injection Val as _ BP NL _;exists ptr,len;split;congruence.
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
Import QaWn QaWp QaWd Qa77 Qa10 Qa17 Qa0m QaWb QaVs QaVt QgX Q53 Q7F Qar Qad QQ QaQ QAr Qr9 QaWS QN QT QU Qaa QaC Qab Qa72 QaWc QaN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcnU(frame:witness_frame):N:=match frame with ExtensionFrame=>1|BranchFrame i=>i end.
Definition YcnV {F}(s:state 64 F)lo hi live descends:=if descends:bool then exists p n,Ya s(strlit "cur_p")p/\Ya s(strlit "cur_n")n/\ lo<=w2n p/\w2n p+w2n n<=hi else exists child,Ya s(strlit "result")child/\YfX live child.
Theorem YcnW {F}(s t:state 64 F) (hp fp sp db originals top:word 64)n lo hi frame rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db originals n lo hi ->w2n originals+16*n<=w2n hp ->witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->active_witness_records s hp lo hi kinds live top(frame::rest) ->separated_record_arrays(memory s)top(frame::rest)kinds live ->Ykp s hp lo hi kinds live ->Ya s YbB top ->Ya s YeL(n2w 2) ->Ya s(strlit "db")db ->Ya s(strlit "slot")(n2w(YcnU frame)) ->evaluate(snd YhK,s)=(None,t) ->exists next ks more descends,w2n hp<=w2n next/\ YaH t next fp sp/\YbD next fp sp/\ Ya t YbB top/\Ya t YeL(n2w(YaCa descends)) /\ witness_chain(memory t)(w2n sp)scratchEnd top(frame::rest) /\ active_witness_records t next lo hi ks more top(frame::rest) /\ separated_record_arrays(memory t)top(frame::rest)ks more/\ YoM t db originals n lo hi/\ Ykp t next lo hi ks more/\YcnV t lo hi more descends/\ Ycmx(w2n hp)live more/\YO0 s t hp/\(forall n0,live n0 ->ks n0=kinds n0) /\ Ya t(strlit "db")db/\(forall v,Ya s go_key v ->Ya t go_key v).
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
assert(Outcome:exists ks more descends,Ykp mid next lo hi ks more/\ (forall n0,live n0 ->more n0/\ks n0=kinds n0) /\Ycmx(w2n hp)live more/\ Ya finish YbB top/\Ya finish YeL(n2w(YaCa descends)) /\ YcnV finish lo hi more descends/\ globals finish=globals mid/\witness_chain(memory finish)(w2n sp)scratchEnd top(frame::rest)).
{ destruct Choice as[(child&Result&ChildBound)|(p0&n0&hash&Result)].
- rewrite Result in Call,R.
destruct(Ycn4 callee mid hp fp sp child lo hi kinds live Map Ptrs Order Blocks Graph Values Call)as(end_heap&ks&more&Ptr&_&NewBlocks&NewGraph&NewValues&Live&Monotone&Growth).
pose proof(proj1 Ptr)as End;rewrite(proj1 Next)in End;injection End as<-.
destruct(YaCb false enter finish top child(n2w 0)(n2w 0) (w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(FinalTop&Md&Child&Global&Ch&_).
exists ks,more,false;split;[exact(conj NewBlocks(conj NewGraph NewValues))|].
split;[exact Monotone|split;[exact Growth|]].
split;[exact FinalTop|split;[exact Md|split;[exists child;auto|auto]]].
- rewrite Result in Call.
destruct(YcnT callee mid input size p0 n0 hash Code P N Call)as(ptr&len& -> & ->).
destruct(Bounds ptr len hash Result)as(L&H).
rewrite Result in R.
destruct(YaCb true enter finish top ptr len hash(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(FinalTop&Md& (CurP&CurN) &Global&Ch&_).
exists kinds,live,true;split.
+split.
*destruct Blocks as(Fit&Disjoint);split;[intros q In;specialize(Fit q In);lia|exact Disjoint].
*exact(conj(Ycn1 _ _ hp _ _ Blocks Graph Old) (YcmR _ _ hp lo hi _ _ Blocks Values Old)).
+split;[intros q In;exact(conj In eq_refl)|split;[intros q In;now left|]].
split;[exact FinalTop|split;[exact Md|split;[exists ptr,len;auto|auto]]]. }
destruct Outcome as(ks&more&descends& (LayoutMid&GraphMid&ValuesMid) &Extends&NewAbove&FinalTop&Md&Payload&Global&Ch).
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
2:{ intros v V;unfold Ya;rewrite(QaN.Ybg go_key YaH3 eq_refl s t None Run Logic.I);exact V. }
destruct descends.
+destruct Payload as(p&n0&CurP&CurN&L&H).
exists p,n0;split;[apply Final;[discriminate|discriminate|exact CurP]|].
split;[apply Final;[discriminate|discriminate|exact CurN]|auto].
+destruct Payload as(child&Returned&Live);exists child;split.
*apply Final;[discriminate|discriminate|exact Returned].
*exact Live.
Qed.
End QaWq.
Module QaWr.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaVZ QaQ QgL QAr Qaa.
Open Scope N_scope.
Local Lemma YcnX limit kinds live(a b:word 64)i j:YjO limit live kinds ->limit<=dimword 64 ->live a ->live b ->i+8<=Yc6(kinds a) ->j+8<=Yc6(kinds b) -> (a<>b \/i<>j) ->(a+n2w i)%w<>(b+n2w j)%w.
Proof.
intros(Fit&SeparatedRanges)Limit A B FitsA FitsB Different Eq.
apply(f_equal w2n)in Eq.
pose proof(Fit a A)as Ba;pose proof(Fit b B)as Bb.
rewrite !Yq in Eq by lia.
destruct(decide(a=b))as[->|Ne];[destruct Different;[contradiction|lia]|].
destruct(SeparatedRanges a b A B Ne);lia.
Qed.
Local Lemma YcnY kinds live addr:Y4A kinds live addr ->exists node off,live node/\addr=(node+n2w off)%w/\ off+8<=Yc6(kinds node) /\ (off=0 \/ (kinds node=extension_block/\off=48) \/ (kinds node=branch_block/\exists i,i<16/\off=32+i*8)).
Proof.
intros(node&In&At);destruct At as[->|At].
- exists node,0;split;[exact In|split;[rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[destruct(kinds node);cbn[Yc6];lia|left;reflexivity].
- destruct(kinds node)eqn:Kind;try contradiction.
+exists node,48;split;[exact In|split;[exact At|split;[rewrite Kind;cbn[Yc6];lia|]]].
right;left;split;[exact Kind|reflexivity].
+destruct At as(i&Lt& ->).
exists node,(32+i*8);split;[exact In|split;[reflexivity|split;[rewrite Kind;cbn[Yc6];lia|]]].
right;right;split;[exact Kind|exists i;auto].
Qed.
Local Lemma YcnZ kinds live addr:YceL kinds live addr ->exists node off,live node/\addr=(node+n2w off)%w/\ off+8<=Yc6(kinds node) /\48<=off.
Proof.
intros(node&start&In&Point&Seat).
destruct(kinds node)eqn:Kind;cbn[YU3]in Point;try discriminate Point;injection Point as<-;destruct Seat as[->| ->].
all:do 2 eexists;split;[exact In|split;[reflexivity|rewrite Kind;cbn[Yc6];lia]].
Qed.
Lemma Ycna limit kinds live(node addr:word 64)off:YjO limit live kinds ->limit<=dimword 64 ->live node ->off+8<=Yc6(kinds node) -> (off=8 \/off=16 \/off=24 \/off=160 \/off=168) ->Y4A kinds live addr ->addr<>(node+n2w off)%w.
Proof.
intros Layout Limit Live Offset Metadata Observe.
destruct(YcnY kinds live _ Observe)as(old&i&In& -> &Room&Role).
apply(YcnX limit kinds live old node i off Layout Limit In Live Room Offset).
right;intros ->;destruct Role as[Zero|[(_&Ext)|(K&j&J&Eq)]];destruct Metadata as[->|[->|[->|[->| ->]]]];lia.
Qed.
Theorem Ycnb(before after:YxU)limit kinds live(node:word 64)off lo hi:YjO limit live kinds ->limit<=dimword 64 ->live node ->off+8<=Yc6(kinds node) ->(off=8 \/off=16 \/off=24) ->holds(Ylx kinds live)before ->holds(YMN lo hi kinds live)before -> (forall a,a<>(node+n2w off)%w ->after a=before a) ->holds(Ylx kinds live)after/\holds(YMN lo hi kinds live)after.
Proof.
intros Layout Limit Live Offset Meta Graph Values Keep;split.
- apply(holds_local _ before after);[|exact Graph].
intros a Read;apply Keep.
eapply Ycna;[exact Layout|exact Limit|exact Live|exact Offset| |exact Read].
destruct Meta as[->|[->| ->]];auto 8.
- apply(holds_local _ before after);[|exact Values].
intros a Observe;apply Keep.
destruct(YcnZ _ _ _ Observe)as(old&i&In& -> &Room&Lower).
apply(YcnX limit kinds live old node i off Layout Limit In Live Room Offset).
right;destruct Meta as[->|[->| ->]];lia.
Qed.
Theorem Ycnc(before after:YxU)limit kinds live(branch:word 64)lo hi:YjO limit live kinds ->limit<=dimword 64 ->live branch ->kinds branch=branch_block ->holds(Ylx kinds live)before ->holds(YMN lo hi kinds live)before ->YcjZ lo hi 160(theWord(after(branch+n2w 160)%w))(theWord(after(branch+n2w 168)%w)) -> (forall a,w2n a+8<=limit ->a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->after a=before a) ->holds(Ylx kinds live)after/\holds(YMN lo hi kinds live)after.
Proof.
intros Layout Limit Live Kind Graph Values Span Keep.
assert(A:160+8<=Yc6(kinds branch))by(rewrite Kind;cbn[Yc6];lia).
assert(B:168+8<=Yc6(kinds branch))by(rewrite Kind;cbn[Yc6];lia).
assert(Below:forall node off,live node ->off+8<=Yc6(kinds node) ->w2n(node+n2w off)%w+8<=limit).
{ intros node off In Room;pose proof(proj1 Layout node In)as Extent.
rewrite Yq by lia;lia. }
split.
- apply(holds_local _ before after);[|exact Graph].
intros a Read;apply Keep.
+destruct(YcnY kinds live a Read)as(node&off&In& -> &Room&_).
exact(Below node off In Room).
+exact(Ycna limit kinds live branch a 160 Layout Limit Live A(or_intror(or_intror(or_intror(or_introl eq_refl))))Read).
+exact(Ycna limit kinds live branch a 168 Layout Limit Live B(or_intror(or_intror(or_intror(or_intror eq_refl))))Read).
- intros node off In Value;change(YcjZ lo hi off(theWord(after(node+n2w off)%w))(theWord(after(node+n2w(off+8))%w))).
destruct(decide(node=branch))as[->|Ne].
+rewrite Kind in Value;injection Value as<-.
exact Span.
+assert(Fits:off+16<=Yc6(kinds node)).
{ destruct(kinds node)eqn:NodeKind;cbn[YU3]in Value;try discriminate Value;injection Value as<-;cbn[Yc6];lia. }
assert(Old:forall i,i+8<=Yc6(kinds node) ->after(node+n2w i)%w=before(node+n2w i)%w).
{ intros i Room;apply Keep;[exact(Below node i In Room)| |].
- exact(YcnX _ _ _ _ _ _ _ Layout Limit In Live Room A(or_introl Ne)).
- exact(YcnX _ _ _ _ _ _ _ Layout Limit In Live Room B(or_introl Ne)). }
rewrite !Old by lia;exact(Values node off In Value).
Qed.
End QaWr.
Module QaWs.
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
Import Qa0z QU QaK QaO QT QAr Qr9 QaWr QaQ QaWd.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition Ycnd(k:mlstring):exp 64:=Cmp NotEqual(Const(n2w 0))(Cmp NotEqual(Var Local k)(Const(n2w 0))).
Local Lemma Ycne:YaFm=If(Op And[Ycnd(strlit "hash");Ycnd(strlit "result")]) (Store(increment(strlit "result")(n2w 24))(Var Local(strlit "hash")))Skip.
Proof. reflexivity. Qed.
Theorem Ycnf {F}(s t:state 64 F)result:Ya s(strlit "result")result ->evaluate(YaFm,s)=(None,t) ->globals t=globals s/\locals t=locals s/\ ((result<>n2w 0/\forall a,a<>(result+n2w 24)%w ->memory t a=memory s a) \/memory t=memory s).
Proof.
intros R Run;rewrite Ycne,evaluate_eqn in Run.
cbn[evaluate_body Ycnd eval extra.OPT_MMAP]in Run;rewrite R in Run.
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
destruct(YbT s t(increment(strlit "result")(n2w 24)) (Var Local(strlit "hash"))_ hash(Ybj s _ _(n2w 24)R)H Run)as(_&_&Other).
destruct(Ybr _ _ _ _ Run)as(L&G).
exact(conj G(conj L(or_introl(conj Ne Other)))).
Qed.
Theorem Ycng {F}(s t:state 64 F) (hp result:word 64)lo hi kinds live:Ykp s hp lo hi kinds live ->YfX live result ->Ya s(strlit "result")result ->evaluate(YaFm,s)=(None,t) ->Ykp t hp lo hi kinds live/\ globals t=globals s/\locals t=locals s/\ (forall a,memory t a<>memory s a ->exists node,live node/\a=(node+n2w 24)%w).
Proof.
intros(Layout&Graph&Values)Child R Run.
destruct(Ycnf s t result R Run)as(G&L&Writes).
destruct Writes as[(Nonzero&Keep)|Mem].
- assert(Live:live result)by(destruct Child as[Z|In];[contradiction|exact In]).
assert(Room:24+8<=Yc6(kinds result))by(destruct(kinds result);cbn[Yc6];lia).
split.
+split;[exact Layout|].
exact(Ycnb(memory s)(memory t)(w2n hp)kinds live result 24 lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live Room(or_intror(or_intror eq_refl))Graph Values Keep).
+split;[exact G|split;[exact L|]].
intros a Change;exists result;split;[exact Live|].
destruct(decide(a=(result+n2w 24)%w))as[Eq|Other];[exact Eq|].
exfalso;exact(Change(Keep a Other)).
- split;[unfold Ykp;rewrite Mem;exact(conj Layout(conj Graph Values))|].
split;[exact G|split;[exact L|intros a Change;rewrite Mem in Change;contradiction]].
Qed.
End QaWs.
Module QaWt.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaWc QaWb QyP Qaa Q53 QAr Qr9 Qa18 QaQ.
Open Scope N_scope.
Definition Ycnh kinds live(addr:word 64):Prop:=exists node off,live node/\off+8<=Yc6(kinds node) /\addr=(node+n2w off)%w.
Theorem Ycni {F}(s t:state 64 F)arr count(hp:word 64)lo hi kinds live:Yrp s arr count lo hi ->w2n arr+16*count<=w2n hp ->YjO(w2n hp)live kinds ->YEj(w2n arr)(w2n arr+16*count)kinds live -> (forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->Ycnh kinds live a) ->Yrp t arr count lo hi.
Proof.
intros Rows Extent Layout Disjoint Writes.
assert(Keep:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*count ->memory t a=memory s a).
{ intros a Low High;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node&off&In&Room&Eq).
exact(False_rect _(Ycmz _ _ _ _ _ node a off Layout ltac:(pose proof(w2n_lt hp);lia)In Room Disjoint Low High Eq)). }
intros i I;destruct(Rows i I)as(ptr&len&Data&Span);exists ptr,len;split;[|exact Span].
assert(Start:w2n(YmG arr(n2w i))=w2n arr+16*i).
{ rewrite(proj1(YAm arr i 8)),Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Length:w2n(YmG arr(n2w i)+n2w 8)%w=w2n arr+16*i+8).
{ rewrite(proj2(YAm arr i 8)),Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Data as(P&L);unfold descriptor;split.
- rewrite Keep;[exact P|rewrite Start;lia|rewrite Start;lia].
- rewrite Keep;[exact L|rewrite Length;lia|rewrite Length;lia].
Qed.
Theorem Ycnj {F}(s t:state 64 F)hp lo hi kinds live top frames:active_witness_records s hp lo hi kinds live top frames ->separated_record_arrays(memory s)top frames kinds live ->YjO(w2n hp)live kinds -> (forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->Ycnh kinds live a) -> (forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->active_witness_records t hp lo hi kinds live top frames/\ separated_record_arrays(memory t)top frames kinds live.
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
exact(Ycni s t arr(YWA frame)hp lo hi kinds live Rows Extent Layout Range Writes).
+split;[|exact(conj Older Remaining)].
destruct frame;[exact Logic.I|].
destruct Branch as(node&In&Kind&Field).
exists node;split;[exact In|split;[exact Kind|]].
rewrite Keep;[exact Field|right;left;reflexivity].
- exists arr,prev;exact(conj Arr(conj Older(conj Range RemainingRanges))).
Qed.
Theorem Ycnk {F}(s:state 64 F)hp lo hi kinds live top frames:active_witness_records s hp lo hi kinds live top frames ->YjO(w2n hp)live kinds ->branch_owners(memory s)top frames(w2n hp).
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
Lemma Ycnl kinds live(hp child:word 64):32<=w2n hp ->YjO(w2n hp)live kinds ->YfX live child ->w2n child+32<=w2n hp.
Proof.
intros Min(Fit&_) [->|In];[exact Min|].
specialize(Fit child In);destruct(kinds child);cbn[Yc6]in Fit;lia.
Qed.
End QaWt.
Module QaWu.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import QaVs QaVb QaVt QaWc Qae QaS QAr QaVq QaVr.
Open Scope N_scope.
Definition YCL {F}(s:state 64 F)tab arr n lo hi(end_db:word 64):Prop:=exists keys nodes order cap,Yckn s tab keys nodes order cap n(Ycku arr n) /\ 2*n<=cap/\w2n order+(cap+1)*8<=w2n end_db/\ w2n arr+16*n<=w2n end_db/\YG2 s arr n lo hi.
Theorem Ycnm {F}(s:state 64 F)tab arr n lo hi end_db:YoM s tab arr n lo hi ->Yn s end_db ->w2n arr+16*n<=w2n end_db ->YCL s tab arr n lo hi end_db.
Proof.
intros(keys&nodes&order&cap&Index&Count& (hp&Ptr&Fit) &Rows)End Room.
unfold Yn in End;rewrite End in Ptr;injection Ptr as Same;subst hp.
exists keys,nodes,order,cap;exact(conj Index(conj Count(conj(proj1 Fit)(conj Room Rows)))).
Qed.
Theorem Ycnn {F}(s:state 64 F)tab arr n lo hi end_db:YCL s tab arr n lo hi end_db ->YaJ(w2n end_db)(globals s) ->YoM s tab arr n lo hi.
Proof.
intros(keys&nodes&order&cap&Index&Count&Fit&_&Rows)(hp&Ptr&Span).
exists keys,nodes,order,cap;split;[exact Index|split;[exact Count|split;[|exact Rows]]].
exists hp;split;[exact Ptr|lia].
Qed.
Theorem Ycno {F}(s t:state 64 F)tab arr n lo hi end_db:YCL s tab arr n lo hi end_db ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n end_db ->memory t a=memory s a) ->YCL t tab arr n lo hi end_db.
Proof.
intros(keys&nodes&order&cap&Index&Count&Extent&Size&Rows)Dom Endian Keep.
exists keys,nodes,order,cap;split.
- exact(Ycky s t tab keys nodes order cap n _ end_db Index Extent Count Dom Endian(fun a _ Fit=>Keep a Fit)).
- split;[exact Count|split;[exact Extent|split;[exact Size|]]].
exact(Ycl0 s t arr end_db n lo hi Size Rows(fun a _ Fit=>Keep a Fit)).
Qed.
Theorem Ycnp {F}(s t:state 64 F)tab arr n lo hi end_db limit kinds live:YCL s tab arr n lo hi end_db ->YjO limit live kinds ->limit<=dimword 64 ->YEj 0(w2n end_db)kinds live ->memaddrs t=memaddrs s ->be t=be s -> (forall a,memory t a<>memory s a ->exists node off,live node/\off+8<=Yc6(kinds node) /\a=(node+n2w off)%w) ->YCL t tab arr n lo hi end_db.
Proof.
intros Db Layout Limit Sep Dom Endian Writes.
apply(Ycno s t tab arr n lo hi end_db Db Dom Endian).
intros a Fits;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a Changed)as(node&off&Live&Room&Eq).
exact(False_rect _(Ycmz 0(w2n end_db)limit kinds live node a off Layout Limit Live Room Sep ltac:(lia)Fits Eq)).
Qed.
End QaWu.
Module QaWv.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qa0z Q5o Ql0 QaWs QaWt QaWu QaWc QaWb Q53 Q7F QgX Qar QaWd QAr Qr9 QaC Qbg QaZ QU QQ.
Open Scope N_scope.
Local Opaque evaluate.
Definition Ycnq frame:prog 64:=match frame with ExtensionFrame=>YaFv|BranchFrame _=>YaFL end.
Local Definition resume_dispatch:prog 64:=match YaFl with Dec _ _ _(Seq _ p)=>p|_=>Skip end.
Local Lemma resume_dispatch_shape:resume_dispatch=If(Cmp asm.Equal(panLang.Load One(increment YbB(n2w 8))) (Const(n2w 1)))YaFv YaFL.
Proof. reflexivity. Qed.
Theorem Ycnr {F}(s t:state 64 F) (hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s YeL(n2w 0) ->Ya s(strlit "result")child ->YfX live child ->witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->Ykp s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(frame::rest) ->separated_record_arrays(memory s)top(frame::rest)kinds live ->YCL s db arr n lo hi end_db ->YEj 0(w2n end_db)kinds live ->evaluate(snd YhK,s)=(None,t) ->exists entry last,evaluate(Ycnq frame,entry)=(None,last) /\t=YcX s last(strlit "hash") /\ mapped entry/\YaH entry hp fp sp/\ witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest) /\ Ykp entry hp lo hi kinds live/\ active_witness_records entry hp lo hi kinds live top(frame::rest) /\ separated_record_arrays(memory entry)top(frame::rest)kinds live/\ YCL entry db arr n lo hi end_db/\ (forall key w,key<>strlit "hash" ->Ya s key w ->Ya entry key w).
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
exact(conj Ch(conj New(conj NewRecords(conj NewSeparated(conj FinalDb Locs))))).
Qed.
End QaWv.
Module QaWw.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panSem.
Import Qa0v QaWr Qa0u Qa0G QgX QaWd QbC QAr QaQ QU QaZ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Ycns {F}(s t:state 64 F)key(hp node top:word 64)lo hi kinds live:Ya s key node ->Ya s YbB top ->live node ->Ykp s hp lo hi kinds live ->evaluate(YaFD key,s)=(None,t) ->Ykp t hp lo hi kinds live/\globals t=globals s/\ (forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w ->memory t a=memory s a).
Proof.
intros Node Top Live(Layout&Graph&Values)Run.
unfold YaFD in Run.
destruct(Ya5 _ _ _ _ Run)as(u&PutPtr&Rest).
destruct(Ya5 _ _ _ _ Rest)as(v&PutLen&Tail).
destruct(YaFE key 8 48 s u node top Node Top PutPtr)as(Lu&Gu&_&KeepU).
assert(Nu:Ya u key node)by(unfold Ya;rewrite Lu;exact Node).
assert(Tu:Ya u YbB top)by(unfold Ya;rewrite Lu;exact Top).
destruct(YaFE key 16 56 u v node top Nu Tu PutLen)as(_&Gv&_&KeepV).
assert(Fit:forall off,off<=24 ->off+8<=Yc6(kinds node)).
{ intros off H;destruct(kinds node);cbn[Yc6];lia. }
destruct(Ycnb(memory s)(memory u)(w2n hp)kinds live node 8 lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live(Fit 8 ltac:(lia)) (or_introl eq_refl)Graph Values KeepU)as(GraphU&ValuesU).
destruct(Ycnb(memory u)(memory v)(w2n hp)kinds live node 16 lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live(Fit 16 ltac:(lia)) (or_intror(or_introl eq_refl))GraphU ValuesU KeepV)as(GraphV&ValuesV).
unfold YaFA,Ya74 in Tail.
destruct(Ya5 _ _ _ _ Tail)as(last&SetTop&SetResult).
destruct(Yc5 _ _ _ _ SetTop)as(next&_& ->).
destruct(Yc5 _ _ _ _ SetResult)as(result&_& ->).
split;[exact(conj Layout(conj GraphV ValuesV))|].
split;[change(globals v=globals s);congruence|].
intros a Ptr Len;change(memory v a=memory s a).
rewrite KeepV,KeepU;[reflexivity|exact Ptr|exact Len].
Qed.
End QaWw.
Module QaWx.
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
Import Q5o Q53 QgX Qar Qad QaWd QaWw QZH Qax Qaa Q6m QT QU QQ QAr Qr9 QaQ QaZ QaC Qbg Qa72 QN Qdd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ycnt {F}(s t:state 64 F)hp fp sp nib len child ret lo hi kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->YfX live child ->Ykp s hp lo hi kinds live ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->let ks:=Ygy kinds hp extension_block in let more:=fun n=>live n \/n=hp in Y5q s t hp 56 ret/\Ykp t(Yac hp(n2w 56))lo hi ks more.
Proof.
intros M Arena Order Nib Len Child Valid(Blocks&Graph&Values)Run ks more.
assert(Args:YAw(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAN s t hp ret(proj1 M)(proj1 Arena)(proj1(proj2 Order))Args Run)as Fresh.
destruct(YcIq s t hp nib len child ret(proj1 M)(proj1 Arena)Nib Len Child Run)as(Tag&Link).
split;[exact Fresh|].
destruct Fresh as(_&Extent&_&_&Outside).
assert(Edge:YET more extension_block(memory t)hp).
{ cbn[YET];rewrite Link;destruct Valid as[->|In];[left;reflexivity|right;left;exact In]. }
assert(Old:YO0 s t hp).
{ intros a Fit;apply Outside;left;lia. }
exact(Ycn2(memory s)(memory t)hp(w2n(Yac hp(n2w 56)))lo hi kinds live extension_block Blocks Extent Graph Values Old Tag Edge(fun off H=>False_rect _ ltac:(discriminate H))).
Qed.
Theorem Ycnu {F}(s t:state 64 F)hp fp sp top child lo hi kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s(strlit "result")child ->YfX live child ->Ykp s hp lo hi kinds live ->evaluate(YaFv,s)=(None,t) ->let ks:=Ygy kinds hp extension_block in let more:=fun n=>live n \/n=hp in Ykp t(Yac hp(n2w 56))lo hi ks more/\ YO0 s t hp.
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
destruct(Ycnt callee alloc hp fp sp nib len child value lo hi kinds live M Arena Order Nib Len Ch Live Forest Call)as((-> &Room&_&_&Keep) &Allocated).
set(entry:=set_var(strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:Ya entry(strlit "ex")hp)by apply YaS.
assert(T:Ya entry YbB top).
{ unfold entry,start,Ya,YbB;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(Ycns entry y(strlit "ex") (Yac hp(n2w 56))hp top lo hi ks more Ex T(or_intror eq_refl)Allocated Finish)as(End&_&Bound).
split;[exact End|].
intros a Older;change(memory y a=memory s a).
assert(Away:forall i,0<i<=16 ->a<>(hp+n2w i)%w).
{ intros i Pos Eq;subst a;rewrite Yq in Older by(pose proof(w2n_lt(Yac hp(n2w 56)));lia);lia. }
assert(OldAddr:w2n a<w2n hp)by lia.
rewrite Bound by(apply Away;lia);exact(Keep a(or_introl OldAddr)).
Qed.
End QaWx.
Module QaWy.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaWx Q5o Qa1D QaWc QaWu QaWb Q53 QgX Qar Qad QaWd QAr Qr9 QQ QU.
Open Scope N_scope.
Theorem Ycnv {F}(s t:state 64 F) (hp fp sp top child db arr end_db:word 64)n lo hi rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s YeL(n2w 0) ->Ya s(strlit "result")child ->YfX live child ->witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->Ykp s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(ExtensionFrame::rest) ->separated_record_arrays(memory s)top(ExtensionFrame::rest)kinds live ->YCL s db arr n lo hi end_db ->YEj 0(w2n end_db)kinds live ->w2n end_db<=w2n hp ->evaluate(YaFv,s)=(None,t) ->let next:=Yac hp(n2w 56)in let ks:=Ygy kinds hp extension_block in let more:=fun node=>live node \/node=hp in exists parent,w2n hp<=w2n next/\YaH t next fp sp/\YbD next fp sp/\ Ya t YbB parent/\Ya t YeL(n2w 0) /\ Ya t(strlit "result")hp/\ witness_chain(memory t)(w2n sp)scratchEnd parent rest/\ Ykp t next lo hi ks more/\ active_witness_records t next lo hi ks more parent rest/\ separated_record_arrays(memory t)parent rest ks more/\ YCL t db arr n lo hi end_db/\ YEj 0(w2n end_db)ks more.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix DbEnd Run next ks more.
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(Ycnu s t hp fp sp top child lo hi kinds live M Arena Order Top Child Live Forest Run)as(New&Kept).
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
exact(Ycmy 0(w2n end_db)(w2n hp)kinds live ks more Prefix DbEnd NewNodes OldKinds).
Qed.
End QaWy.
Module QaWz.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QZH QaVZ QaK QaO QU Qaj QT QN QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycnw off field:prog 64:=Store(increment Yzp(n2w off))(RField field(Var Local YaFN)).
Definition Ycnx:prog 64:=match YaFU with If _(Seq _(Seq _ p))_=>p|_=>Skip end.
Local Example branch_payload_program:YaFU=If(Cmp Equal(RField 0(Var Local YaFN))(Const(n2w 0))) (Seq(Ycnw 160 1)(Seq(Ycnw 168 2)Ycnx))Skip.
Proof. reflexivity. Qed.
Local Example branch_occupancy_read_only:YmY(fun _=>false)Ycnx=true.
Proof. reflexivity. Qed.
Theorem Ycny {F}(s t:state 64 F)br tag ptr len total:code s=Yi ->YaFS s br ptr len(ValWord tag)(ValWord total) ->evaluate(YaFU,s)=(None,t) -> (forall a,a<>(br+n2w 160)%w ->a<>(br+n2w 168)%w ->memory t a=memory s a) /\ ((tag=n2w 0/\memory t(br+n2w 160)%w=panSem.Word ptr/\ memory t(br+n2w 168)%w=panSem.Word len) \/ (tag<>n2w 0/\memory t=memory s)).
Proof.
intros C(Node&Fields)Run.
assert(G:eval s(Cmp Equal(RField 0(Var Local YaFN))(Const(n2w 0)))=Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Fields;reflexivity. }
rewrite branch_payload_program,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
destruct(bool_decide(tag=n2w 0))eqn:Kind;cbn[ValWord]in Run.
- apply bool_decide_spec in Kind.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in Run;cbn[negb]in Run.
destruct(Ya5 _ _ _ _ Run)as(u&WritePtr&Rest).
destruct(Ya5 _ _ _ _ Rest)as(v&WriteLen&Finish).
assert(Ptr:eval s(RField 1(Var Local YaFN))=Some(ValWord ptr))by(cbn[eval];now rewrite Fields).
destruct(YbT s u _ _ _ _(Ybj s _ _(n2w 160)Node)Ptr WritePtr)as(_&Cell&KeepPtr).
destruct(Ybr _ _ _ _ WritePtr)as(L&_).
assert(N:Ya u Yzp br)by(unfold Ya;now rewrite L).
assert(Sz:eval u(RField 2(Var Local YaFN))=Some(ValWord len))by(cbn[eval];now rewrite L,Fields).
destruct(YbT u v _ _ _ _(Ybj u _ _(n2w 168)N)Sz WriteLen)as(_&Size&Other).
assert(Cv:code v=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ WriteLen) (eq_trans(evaluate_code_invariant _ _ _ _ WritePtr)C)). }
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)Ycnx branch_occupancy_read_only v t None Cv Finish)as Frame.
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
Import Qa0n QaWT QyP QtU Qar QaC QQ Qaa.
Definition Ycnz:prog 64:=match YaCc with Seq _(If _ _(Dec _ _ _ p))=>p|_=>Skip end.
Definition Yco0:prog 64:=match YaFW with Dec _ _ _(Seq _ p)=>p|_=>Skip end.
Local Example branch_value_scope_shape:Ycnz=DecCall YaFN(Comb[One;One;One;One])(strlit "rlp_item") (YcmW(strlit "arr2")16)YaFW.
Proof. reflexivity. Qed.
Local Example branch_value_tail_shape:YaFW=Dec YaFO One(panLang.Load One(increment(strlit "top")(n2w 40))) (Seq YaFU Yco0).
Proof. reflexivity. Qed.
Theorem Yco1 {F}(s t:state 64 F)hp fp sp arr br lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "arr2")arr ->Yrp s arr 17 lo hi ->hi<dimword 64 ->Ya s Yzp br ->w2n br+176<=w2n fp ->YcjZ lo hi 160(theWord(memory s(br+n2w 160)%w))(theWord(memory s(br+n2w 168)%w)) ->evaluate(Ycnz,s)=(None,t) ->exists(written last:state 64 F),YcjZ lo hi 160(theWord(memory written(br+n2w 160)%w))(theWord(memory written(br+n2w 168)%w)) /\ Ya written Yzp br/\code written=Yi/\ evaluate(Yco0,written)=(None,last) /\memory t=memory last/\ (forall key word,key<>YaFN ->key<>YaFO ->Ya last key word ->Ya t key word) /\ (forall key word,key<>YaFN ->key<>YaFO ->Ya s key word ->Ya written key word) /\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->a<>(br+n2w 160)%w ->a<>(br+n2w 168)%w ->memory written a=memory s a).
Proof.
intros Map Arena Ord Arr Rows Limit Node Before InitialSpan Run.
rewrite branch_value_scope_shape in Run.
destruct(Yhn _ _ _ _ _ _ _ Run)as(args&body&ls&rt&val&parsed&end_&Args&Look&Parse&Tail& ->).
destruct(YcmY s parsed(strlit "arr2")arr 16 17 lo hi args body ls rt val Map Arr Rows ltac:(lia)Limit Args Look Parse)as(tag&ptr&len&total& -> &Lo&Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:QtU.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(Y0d _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)as(Mapped&_&_& (_&_&Keep) &KeptAbove).
rewrite branch_value_tail_shape in Tail.
destruct(Yd3 _ _ _ _ _ _ Tail)as(occ&last&_&R& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(to_write:=st)in*end.
destruct(Ya5 _ _ _ _ R)as(written&Write&Finish).
assert(B:Ya to_write Yzp br)by(unfold to_write,Ya,Yzp,YaFN,YaFO;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Fields:YaFS to_write br ptr len(ValWord tag)(ValWord total)).
{ split;[exact B|unfold to_write,YaFN,YaFO;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]. }
assert(C:code to_write=Yi)by exact(proj1 Mapped).
pose proof(value_prefix_sound _ YaFV to_write written br ptr len(ValWord tag)(ValWord total)ltac:(pose proof(w2n_lt fp);lia)Fields Write)as Preserved.
pose proof(proj1(YaFT _ _ _ _ _ _ _ Preserved Fields))as Ws.
assert(Cw:code written=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Write)C).
destruct(Ycny to_write written br tag ptr len total C Fields Write)as(Frame&Choice).
exists written,last;split.
- destruct Choice as[(_&P&N)|(_&Mem)];[rewrite P,N;right;exact(conj Lo Hi)|].
rewrite Mem;change(YcjZ lo hi 160(theWord(memory parsed(br+n2w 160)%w))(theWord(memory parsed(br+n2w 168)%w))).
rewrite !Keep by(rewrite Yq by(pose proof(w2n_lt fp);lia);lia).
exact InitialSpan.
- split;[exact Ws|split;[exact Cw|split;[exact Finish|split;[reflexivity|]]]].
split.
+intros key w NotValue NotOcc W.
apply YcJ;[congruence|apply YcJ;[congruence|exact W]].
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
End QaWz.
Module QaX0.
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
Local Lemma branch_fields_suffix:exists guard,Yco0=Seq(If guard(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w 9)])Skip) (YaFD Yzp).
Proof. eexists;reflexivity. Qed.
Theorem Yco2 {F}(s t:state 64 F)hp fp sp arr branch top lo hi kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "arr2")arr ->Yrp s arr 17 lo hi ->hi<dimword 64 ->Ya s Yzp branch ->Ya s YbB top ->live branch ->kinds branch=branch_block ->Ykp s hp lo hi kinds live ->evaluate(Ycnz,s)=(None,t) ->Ykp t hp lo hi kinds live/\ (forall prev,w2n sp<=w2n top ->memory s top=panSem.Word prev ->Ya t YbB prev) /\ (forall a,w2n a<w2n hp \/w2n sp<=w2n a ->a<>(branch+n2w 8)%w ->a<>(branch+n2w 16)%w ->a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->memory t a=memory s a).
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
split.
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
Qed.
End QaX0.
Module QaX1.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaVZ QaQ QgL QAr Qaa QyY Qsr Ql0 Qda QaK QaZ Qr9 QU.
Open Scope N_scope.
Local Lemma Yco3(n:word 64)off kind limit:w2n n+Yc6 kind<=limit ->limit<=dimword 64 ->off+8<=Yc6 kind ->w2n(n+n2w off)%w=w2n n+off.
Proof. intros;apply Yq;lia. Qed.
Theorem Yco4(before after:YxU)limit kinds live(branch child:word 64)index lo hi:YjO limit live kinds ->limit<=dimword 64 ->holds(Ylx kinds live)before ->holds(YMN lo hi kinds live)before ->live branch ->kinds branch=branch_block ->index<16 ->YfX live child ->after(QyY.slot_address branch index)=panSem.Word child -> (forall a,a<>QyY.slot_address branch index ->after a=before a) ->holds(Ylx kinds live)after/\holds(YMN lo hi kinds live)after.
Proof.
intros(Fit&SeparatedRanges)Limit Graph Values Live Kind Index Child Put Keep.
assert(Width:forall n,live n ->forall off,off+8<=Yc6(kinds n) ->w2n(n+n2w off)%w=w2n n+off).
{ intros n In off H;exact(Yco3 n off(kinds n)limit(Fit n In)Limit H). }
assert(At:w2n(QyY.slot_address branch index)=w2n branch+32+index*8).
{ unfold QyY.slot_address;rewrite Width;[lia|exact Live|rewrite Kind;cbn[Yc6];lia]. }
assert(Different:forall n,live n ->n<>branch ->forall off,off+8<=Yc6(kinds n) -> (n+n2w off)%w<>QyY.slot_address branch index).
{ intros n In Ne off H Eq;apply(f_equal w2n)in Eq;rewrite(Width n In off H),At in Eq.
destruct(SeparatedRanges n branch In Live Ne)as[Earlier|Later];[lia|rewrite Kind in Later;cbn[Yc6]in Later;lia]. }
split.
- intros n In;destruct(Graph n In)as(Tag&Edges);split.
+rewrite Keep;[exact Tag|intro Eq;apply(f_equal w2n)in Eq;rewrite At in Eq].
destruct(decide(n=branch))as[->|Ne];[lia|].
destruct(SeparatedRanges n branch In Live Ne)as[E|E];[destruct(kinds n);cbn[Yc6]in E;lia|].
rewrite Kind in E;cbn[Yc6]in E;lia.
+destruct(kinds n)eqn:K;cbn[YET]in*;try exact I.
*rewrite Keep;[exact Edges|].
apply Different;[exact In|congruence|rewrite K;reflexivity].
*intros j J;unfold Ylm.
destruct(decide(QyY.slot_address n j=QyY.slot_address branch index))as[->|Ne].
-- rewrite Put;exact Child.
-- rewrite Keep;[exact(Edges j J)|exact Ne].
- apply(holds_local _ before after);[|exact Values].
intros a(n&off&In&Offset&Seat).
destruct(kinds n)eqn:K;cbn[YU3]in Offset;try discriminate Offset;injection Offset as<-.
all:destruct Seat as[->| ->];apply Keep.
all:try solve[apply Different;[exact In|congruence|rewrite K;cbn[Yc6];lia]].
all:destruct(decide(n=branch))as[->|Ne].
all:try solve[apply Different;[exact In|exact Ne|rewrite K;cbn[Yc6];lia]].
all:try solve[congruence].
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Width,At in Eq; [lia|exact Live|rewrite Kind;cbn[Yc6];lia].
Qed.
Definition Yco5:prog 64:=Store child_address(loc "result").
Theorem Yco6 {F}(s t:state 64 F)limit kinds live branch child index lo hi:YjO limit live kinds ->limit<=dimword 64 ->holds(Ylx kinds live)(memory s) ->holds(YMN lo hi kinds live)(memory s) ->live branch ->kinds branch=branch_block ->index<16 ->YfX live child ->Ya s(strlit "br")branch ->Ya s(strlit "i")(n2w index) ->Ya s(strlit "result")child ->evaluate(Yco5,s)=(None,t) ->holds(Ylx kinds live)(memory t) /\ holds(YMN lo hi kinds live)(memory t).
Proof.
intros Layout Limit Graph Values Live Kind Index Child Br I R Put.
destruct(YbT s t child_address(loc "result")_ child(YaFH s branch index Br I)R Put)as(_&Cell&Frame).
exact(Yco4(memory s)(memory t)limit kinds live branch child index lo hi Layout Limit Graph Values Live Kind Index Child Cell Frame).
Qed.
End QaX1.
Module QaX2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QaX0 Qa0n Ql0 Qa0w QZH QgX Qar Q53 QaX1 QaWd QaWS QaQ QAr Qr9 QQ QyP QaO QaK Qaa Qam QbC QaZ QU Qbg QaC QyY QeL QaWc QaWa.
Open Scope N_scope.
Local Opaque evaluate.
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
Definition Yco7 off:Prop:=off=8 \/off=16 \/off=160 \/off=168.
Theorem Yco8 {F}(s t:state 64 F) (hp fp sp branch top arr:word 64)slot lo hi kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s Yzp branch ->Ya s(strlit "i")(n2w slot) ->slot<16 ->memory s(top+n2w 24)%w=panSem.Word arr ->Yrp s arr 17 lo hi ->hi<dimword 64 ->live branch ->kinds branch=branch_block ->w2n sp<=w2n top ->w2n top+88<=dimword 64 ->Ykp s hp lo hi kinds live ->evaluate(YaCc,s)=(None,t) ->Ykp t hp lo hi kinds live/\ (forall prev,memory s top=panSem.Word prev ->Ya t YbB(if slot<? 15 then top else prev)) /\ (forall a,w2n a<w2n hp \/w2n sp<=w2n a -> (forall off,Yco7 off ->a<>(branch+n2w off)%w) ->a<>(top+n2w 32)%w ->memory t a=memory s a).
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
+split.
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
destruct(Yco2 entry v hp fp sp arr branch top lo hi kinds live M Arena Order A Rows Hi B' T' Live Kind Forest Rest)as(End&Parent&Keep).
split;[exact End|].
split.
+intros prev Link;change(Ya(YcX start v(strlit "arr2"))YbB prev).
apply YcJ;[discriminate|exact(Parent prev Above Link)].
+intros a Area Off _;apply Keep;[exact Area|apply Off;now left|apply Off;now right;left|apply Off;now right;right;left|apply Off;now right;right;right].
Qed.
Theorem Yco9 {F}(s t:state 64 F) (hp fp sp branch top child arr:word 64)slot lo hi kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s(strlit "result")child ->memory s(top+n2w 16)%w=panSem.Word branch ->YKw(memory s)top(BranchFrame slot) ->Ycmo s top arr 17 lo hi ->w2n arr+272<=w2n hp ->YEj(w2n arr)(w2n arr+272)kinds live ->hi<dimword 64 ->live branch ->kinds branch=branch_block ->YfX live child ->w2n sp<=w2n top ->w2n top+88<=dimword 64 ->Ykp s hp lo hi kinds live ->evaluate(YaFL,s)=(None,t) ->Ykp t hp lo hi kinds live/\ (forall prev,memory s top=panSem.Word prev ->Ya t YbB(if slot<? 15 then top else prev)) /\ (forall a,w2n a<w2n hp \/w2n sp<=w2n a -> (forall off,Yco7 off ->a<>(branch+n2w off)%w) ->a<>slot_address branch slot ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->memory t a=memory s a).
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
destruct(YbT entry linked child_address(Var Local(strlit "result"))_ child(YaFH entry branch slot B I)Ch PutChild)as(_&_&KeepChild).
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
destruct(Yco8 ready v hp fp sp branch top arr slot lo hi kinds live Map Ptrs Order(Locs _ _ Te)(Locs _ _ B)(Locs _ _ I)Index Saved ReadyRows Hi Live Kind Low Upper Forest Advance)as(End&Parent&Last).
split;[exact End|].
split.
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
Qed.
End QaX2.
Module QaX3.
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
Theorem YcoA {F}(s t:state 64 F) (hp fp sp top child db arr end_db:word 64)n lo hi slot rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s YeL(n2w 0) ->Ya s(strlit "result")child ->YfX live child ->witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->Ykp s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->separated_record_arrays(memory s)top(BranchFrame slot::rest)kinds live ->YCL s db arr n lo hi end_db ->YEj 0(w2n end_db)kinds live ->hi<=w2n hp ->w2n end_db<=w2n hp ->evaluate(YaFL,s)=(None,t) ->exists parent frames mode,Ya t YbB parent/\Ya t YeL(n2w mode) /\ YaH t hp fp sp/\ witness_chain(memory t)(w2n sp)scratchEnd parent frames/\ Ykp t hp lo hi kinds live/\ active_witness_records t hp lo hi kinds live parent frames/\ separated_record_arrays(memory t)parent frames kinds live/\ YCL t db arr n lo hi end_db/\ ((mode=0/\exists node,Ya t(strlit "result")node/\YfX live node) \/ (mode=2/\exists j,frames=BranchFrame j::rest/\Ya t(strlit "slot")(n2w j))).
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
destruct(Yco9 s t hp fp sp branch top child ds slot lo hi kinds live M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(pose proof(w2n_lt hp);lia)Branch Kind Live Low ltac:(lia)Forest Run)as(New&Parent&Keep).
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
End QaX3.
Module QaX4.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaWv QaWy QaX3 Qa0z Q53 QgX Qar Qad Q7F QaWd QaWc QaWu QaWb QAr Qr9 QaWq QaC QU QaN QQ.
Open Scope N_scope.
Theorem YcoB {F}(s t:state 64 F) (hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB top ->Ya s YeL(n2w 0) ->Ya s(strlit "result")child ->YfX live child ->Ya s(strlit "db")db ->Ya s go_key(n2w 1) ->witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->Ykp s hp lo hi kinds live ->active_witness_records s hp lo hi kinds live top(frame::rest) ->separated_record_arrays(memory s)top(frame::rest)kinds live ->YCL s db arr n lo hi end_db ->YEj 0(w2n end_db)kinds live ->hi<=w2n hp ->w2n end_db<=w2n hp ->evaluate(snd YhK,s)=(None,t) ->exists next parent frames mode ks more,w2n hp<=w2n next/\YaH t next fp sp/\YbD next fp sp/\ Ya t YbB parent/\Ya t YeL(n2w mode) /\ Ya t(strlit "db")db/\Ya t go_key(n2w 1) /\ witness_chain(memory t)(w2n sp)scratchEnd parent frames/\ Ykp t next lo hi ks more/\ active_witness_records t next lo hi ks more parent frames/\ separated_record_arrays(memory t)parent frames ks more/\ YCL t db arr n lo hi end_db/\ YEj 0(w2n end_db)ks more/\ ((mode=0/\exists node,Ya t(strlit "result")node/\YfX more node) \/ (mode=2/\exists f tail,frames=f::tail/\Ya t(strlit "slot")(n2w(YcnU f)))).
Proof.
intros M Arena Order Top Mode Child Live Db Go Chain Forest Records Separated Owned Prefix Hi End Run.
destruct(Ycnr s t hp fp sp top child db arr end_db n lo hi frame rest kinds live M Arena Order Top Mode Child Live Chain Forest Records Separated Owned Prefix Run)as(entry&last&Arm&Exit&Map&Ptrs&Ch&Trees&Records' &Sep&Owned' &Locals).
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
- destruct(Ycnv entry last hp fp sp top child db arr end_db n lo hi rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix End Arm)as(parent&Rise&A&O&P&Mode' &Result&C&New&Active&S&Database&Disjoint).
exists(Yac hp(n2w 56)),parent,rest,0,(Ygy kinds hp extension_block),(fun node=>live node \/node=hp).
split;[exact Rise|split;[rewrite Exit;exact A|split;[exact O|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Disjoint|]]].
left;split;[reflexivity|exists hp;split;[apply Final;[discriminate|exact Result]|right;right;reflexivity]].
- destruct(YcoA entry last hp fp sp top child db arr end_db n lo hi slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix Hi End Arm)as(parent&frames&mode&P&Mode' &A&C&New&Active&S&Database&Cases).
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
End QaX4.
Module QaX5.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaWk QaWq QaX4 QaWd QaWt QaWc QaWu QaVs QaWb Qa1I QcL Qa0X Q53 QgX Q7F Qar Qa0m QAr Qr9 QU Qbg QQ Qa72 QbC.
Open Scope N_scope.
Local Opaque evaluate.
Definition YcoC {F}(s:state 64 F)lo hi live frames mode:Prop:= (mode=0/\exists child,Ya s(strlit "result")child/\YfX live child) \/ (mode=1/\exists p n,Ya s(strlit "cur_p")p/\Ya s(strlit "cur_n")n/\ lo<=w2n p/\w2n p+w2n n<=hi) \/ (mode=2/\exists frame rest,frames=frame::rest/\ Ya s(strlit "slot")(n2w(YcnU frame))).
Record witness_assembly {F}(s:state 64 F)db arr end_db n lo hi fp hp sp top frames mode kinds live:Prop:={
assembly_mapped:mapped s;assembly_pointers:YaH s hp fp sp;assembly_order:YbD hp fp sp;assembly_top:Ya s YbB top;assembly_mode:Ya s YeL(n2w mode);assembly_go:Ya s go_key(n2w 1);assembly_db_word:Ya s(strlit "db")db;assembly_chain:witness_chain(memory s)(w2n sp)scratchEnd top frames;assembly_forest:Ykp s hp lo hi kinds live;assembly_records:active_witness_records s hp lo hi kinds live top frames;assembly_ranges:separated_record_arrays(memory s)top frames kinds live;assembly_db:YCL s db arr n lo hi end_db;assembly_db_range:YEj 0(w2n end_db)kinds live;assembly_end:w2n end_db<=w2n hp;assembly_cap:hi<=w2n hp;assembly_payload:YcoC s lo hi live frames mode }.
Definition YcoD {F}(s:state 64 F)db arr end_db n lo hi fp:Prop:=exists hp sp top frames mode kinds live,witness_assembly s db arr end_db n lo hi fp hp sp top frames mode kinds live.
Definition YcoE {F}(s:state 64 F) (end_db fp:word 64)lo hi:Prop:=exists hp sp kinds live root,YaH s hp fp sp/\YbD hp fp sp/\ Ykp s hp lo hi kinds live/\ YEj 0(w2n end_db)kinds live/\ Ya s go_key(n2w 0) /\Ya s(strlit "result")root/\YfX live root.
Local Lemma witness_database_rows_fit {F}(s:state 64 F)db arr n lo hi end_db:YCL s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_&_&_&_&_&_&_&Fit&_);exact Fit. Qed.
Theorem YcoF {F}(s t:state 64 F)db arr end_db n lo hi fp:YcoD s db arr end_db n lo hi fp ->evaluate(snd YhK,s)=(None,t) ->YcoD t db arr end_db n lo hi fp \/YcoE t end_db fp lo hi.
Proof.
intros(hp&sp&top&frames&mode&kinds&live& [M Arena Ord Top Mode Go DbWord Chain Forest Records Ranges Db DbRange End Cap Payload])Run.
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
split;[exact(Yat _ go_key(ValWord(n2w 0))(strlit "result")child ltac:(discriminate)Result)|exact Live].
+destruct(YcoB s t hp fp sp top child db arr end_db n lo hi frame rest kinds live M Arena Ord Top Mode Result Live DbWord Go Chain Forest Records Ranges Db DbRange Cap End Run)as(next&parent&frames&mode&ks&more&Rise&P&O&T&Md&D&G&Ch&Trees&Rs&S&Database&Sep&Choice).
left;exists next,sp,parent,frames,mode,ks,more.
constructor;try assumption;try lia.
destruct Choice as[Stop|Next];[now left|right;now right].
- assert(Config:Yro s hp fp sp top frames 1).
{ split;[exact M|split;[exact Arena|split;[exact Ord|split;[exact Top|split;[exact Mode|split;[exact Chain|]]]]]].
split;[exact(Ycnk s hp lo hi kinds live top frames Records(proj1 Forest))|].
right;right;reflexivity. }
destruct(YcnI s t hp fp sp db arr top p length n lo hi frames kinds live Config Owned DbFit Records Ranges Forest DbWord P N Lo Hi Cap Run)as(next&scratch&parent&frames' &mode&ks&more&Rise& (_&Ptr&Ord' &T&Md&Ch&_&_) &_&Rs&S&Trees&Added&Old&Same&Locals&Choice).
left;exists next,scratch,parent,frames',mode,ks,more.
constructor;try assumption;try lia.
+exact(Locals go_key(n2w 1)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Go).
+exact(Locals(strlit "db")db ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)DbWord).
+exact(KeepDb Old).
+exact(Ycmy 0(w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+destruct Choice as[Child|(-> &f&Frames&Shape&Slot)];[now left|right;right].
split;[reflexivity|exists f,frames;split;[exact Frames|]].
destruct Shape as[->| ->];exact Slot.
- destruct(YcnW s t hp fp sp db arr top n lo hi frame rest kinds live M Arena Ord Owned DbFit Chain Records Ranges Forest Top Mode DbWord Slot Run)as(next&ks&more&descends&Rise&P&O&T&Md&Ch&Rs&S&_&Trees&NewPayload&Added&Old&Same&DbWord' &Go').
left;exists next,sp,top,(frame::rest),(YaCa descends),ks,more.
constructor;try assumption;try lia.
+exact(Go' _ Go).
+exact(KeepDb Old).
+exact(Ycmy 0(w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+destruct descends.
*right;left;exact(conj eq_refl NewPayload).
*left;exact(conj eq_refl NewPayload).
Qed.
Local Lemma witness_assembly_after_tick {F}(s:state 64 F)db arr end_db n lo hi fp:YcoD s db arr end_db n lo hi fp ->YcoD(dec_clock s)db arr end_db n lo hi fp.
Proof.
intros(hp&sp&top&frames&mode&kinds&live&Inv).
exists hp,sp,top,frames,mode,kinds,live.
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(Ycmt s(dec_clock s)hp hp lo hi kinds live kinds live top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.
Theorem YcoG {F}(s t:state 64 F)db arr end_db n lo hi fp:YcoD s db arr end_db n lo hi fp ->evaluate(witness_scan,s)=(None,t) ->YcoE t end_db fp lo hi.
Proof.
remember(clock s)as ticks eqn:Tick;revert s t Tick.
induction ticks as[ticks IH]using(well_founded_induction N.lt_wf_0).
intros s t Clock Build Run.
pose proof Build as(_&_&_&_&_&_&_& [_ _ _ _ _ Go _ _ _ _ _ _ _ _ _ _]).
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
- destruct(YcoF(dec_clock s)u db arr end_db n lo hi fp(witness_assembly_after_tick _ _ _ _ _ _ _ _ Build)Body)as[Next|Finished].
+pose proof(evaluate_clock _ _ _ _ Body)as Used.
cbn[dec_clock set_clock clock]in Used.
exact(IH(clock u)ltac:(lia)u t eq_refl Next Run).
+destruct Finished as(hp&sp&ks&more&root&Arena&Ord&Forest&Sep&Stop&R&Live).
change(evaluate(witness_scan,u)=(None,t))in Run.
rewrite(YaA8 u Stop)in Run;injection Run as<-.
exists hp,sp,ks,more,root;exact(conj Arena(conj Ord(conj Forest(conj Sep(conj Stop(conj R Live)))))).
Qed.
End QaX5.
Module QaX6.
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
Import QaX5 Qa0X QcL Qa1I QaWd Qar Q53 QgX QaWu QaVs QaWc QAr Qr9 QT QU QQ QdH QaZ Qg2 Qa1.
Open Scope N_scope.
Local Opaque evaluate.
Definition YcoH {F}(s:state 64 F)program(initial fp:word 64)lo hi:Prop:=forall ret t,evaluate(program,s)=(Some(panSem.Return ret),t) ->exists hp sp kinds live root,ret=ValWord root/\YaH t hp fp sp/\YbD hp fp sp/\ Ykp t hp lo hi kinds live/\YEj 0(w2n initial)kinds live/\YfX live root.
Local Lemma YcoI {F} p(s:state 64 F)initial fp lo hi:after_declarations s p(fun u=>YcoH u(drop_declarations p)initial fp lo hi) ->YcoH s p initial fp lo hi.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations].
intros H ret t Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(arg&u&V&Eval& ->).
exact(IH p _(H _ V)ret u Eval).
Qed.
Theorem YcoJ {F}(s:state 64 F) (hp fp sp db arr input size:word 64)n lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->YcoH s(Yh guestFn__decode_witness_node_body)hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap.
apply YcoI.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold YcoH.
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
assert(Build:YcoD entry db arr hp n lo hi fp).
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
- destruct(YcoG entry u db arr hp n lo hi fp Build Loop)as(next&scratch&kinds&live&root&Pointers&ArenaOrder&Forest&Sep&_&Result&Live).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Result in Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run].
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Pointers(conj ArenaOrder(conj Forest(conj Sep Live))))).
Qed.
End QaX6.
Module QaX7.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaX6 Qa7N Qar Qad QaVs QaVt QaWc Qae QaWd Qa1 QU QT QN QQ QaA Qr9 Qax.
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
Theorem YcoK {F}(s:state 64 F) (hp fp sp db arr input size:word 64)n lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->YcoH s(Yh guestFn__decode_witness_node_mpt)hp fp lo hi.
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
destruct(YcoJ callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap value mid Call)as(next&scratch&kinds&live&root& -> &Ptrs&Ord&Forest&Sep&In).
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in*end.
assert(Ret:Ya returning(strlit "nd")root)by(unfold returning,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yb8m returning z(strlit "nd")root ret Ret Finish)as(-> & ->).
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Ptrs(conj Ord(conj Forest(conj Sep In))))).
Qed.
Theorem YcoL {F}(s t:state 64 F) (hp fp sp db arr input size:word 64)n lo hi ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return ret),t) ->exists next kinds live root,ret=ValWord root/\YaH t next fp sp/\YbD next fp sp/\ Ykp t next lo hi kinds live/\YEj 0(w2n hp)kinds live/\YfX live root.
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
destruct(YcoK callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap item parsed Parse)as(next&scratch&kinds&live&root& -> &Ptrs&Ord&Forest&Sep&In).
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
- split;[|exact(conj Sep In)].
change(Ykp done0 next lo hi kinds live);unfold Ykp in*.
rewrite Mem;exact Forest.
Qed.
End QaX7.
Module QaX8.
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
Import QaWi QaWd QaWr Qa7N QgX Qad QaO QaK Qae Qax QU QT QN QaZ QaC Qbg QaB Qbj QJ Qab Qr7 Qeu Qbe QAr Qr9 QaQ QaS QaWS.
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
Theorem YcoM {F}(s t:state 64 F) (hp node hash:word 64)lo hi kinds live ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "nd")node ->Ya s(strlit "root_hash")hash ->YfX live node ->Ykp s hp lo hi kinds live ->evaluate(YcnD,s)=(Some(panSem.Return ret),t) ->ret=ValWord node/\Ykp t hp lo hi kinds live/\YaJ(w2n hp)(globals t).
Proof.
intros C Hp Limit Nd Hash Live Forest Run.
rewrite witness_suffix_shape in Run.
destruct(YaG(If root_hash_guard root_hash_bind Skip) (panLang.Return(Var Local(strlit "nd")))s t ret eq_refl Run)as(u&Cache&Return).
assert(G:eval s root_hash_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1))).
{ unfold root_hash_guard;cbn[eval];rewrite Nd;cbn[ValWord word_cmp].
destruct(bool_decide(node=n2w 0));reflexivity. }
destruct(bool_decide(node=n2w 0))eqn:IsZero.
- rewrite Ynk in Cache by exact G.
rewrite(evaluate_eqn Skip)in Cache;injection Cache as<-.
destruct(Yb8m s t(strlit "nd")node ret Nd Return)as(-> & ->).
split;[reflexivity|split;[exact Forest|exists hp;exact(conj Hp(conj(N.le_refl _)Limit))]].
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
destruct(Ybr _ _ _ _ Put)as(Same&StoreG).
assert(Ret:Ya(YcX s finish(strlit "h"))(strlit "nd")node).
{ apply YcJ;[discriminate|unfold Ya;rewrite Same;exact Nc]. }
destruct(Yb8m _ t(strlit "nd")node ret Ret Return)as(-> & ->).
destruct Forest as(Layout&Graph&Values).
assert(OldHeap:forall a,w2n a+8<=w2n hp ->memory copied a=memory s a).
{ intros a Below;rewrite Keep;[change(memory z a=memory s a);rewrite Mem;reflexivity|now left]. }
split;[reflexivity|split].
+split;[exact Layout|].
exact(Ycnb(memory copied)(memory finish)(w2n hp)kinds live node 24 lo hi Layout ltac:(pose proof(w2n_lt hp);lia)In ltac:(destruct(kinds node);cbn[Yc6];lia)(or_intror(or_intror eq_refl)) (Ycn1 _ _ hp _ _ Layout Graph OldHeap) (YcmR _ _ hp lo hi _ _ Layout Values OldHeap)Write).
+exists(Yac hp(n2w 32));split;[|lia].
change(Yn finish(Yac hp(n2w 32))).
unfold Yn;rewrite StoreG,CopyG.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 32)))).
rewrite Global,FLOOKUP_UPDATE;reflexivity.
Qed.
End QaX8.
Module QaX9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaWi QaX7 QaX8 Qar QaVs QaWm QtU QaWd QAr Qr9 QaQ QaWc QQ QT QU QaS QaNY Qae.
Open Scope N_scope.
Theorem YcoN {F}(s t:state 64 F) (hp fp sp db hash arr:word 64)n lo hi ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->hi<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->exists bound kinds live root,ret=ValWord root/\YaJ(w2n bound)(globals t) /\ Ykp t bound lo hi kinds live/\YEj 0(w2n hp)kinds live/\YfX live root.
Proof.
intros M Arena Order Db Extent Cap D Hash Run.
destruct(decide(ret=ValWord(n2w 0)))as[->|Nonzero].
- exists hp,(fun _=>hashed_block),(fun _=>False),(n2w 0).
split;[reflexivity|split;[exact(YcRa s t hp fp sp _ M Arena Order Run)|]].
split;[|split;[intros node[]|now left]].
split;[split;[intros node[]|intros a b[]]|split;[intros node[]|intros node off[]]].
- destruct(YcnF s t db hash arr n lo hi ret(proj1 M)D Hash(Yckw s db arr n lo hi Db)Run Nonzero)as(en&decoded&p&length&child&post&closed&_&DbWord&P&N&Low&High&Decode&Frame&Nd&H&C&Mem&G&Tail&Memory&GlobalEnd).
pose proof(Frame hp fp sp M Arena Order)as Entry.
assert(Dbc:YoM en db arr n lo hi).
{ exact(YcnL s en hp fp sp db arr n lo hi(proj1 Arena)(proj1(proj2 Order))Extent Db Entry). }
destruct Entry as(Map&Ord&Pointers&_&_).
destruct(YcoL en decoded hp fp sp db arr p length n lo hi child Map Pointers Ord Dbc Extent DbWord P N Low High Cap Decode)as(next&kinds&live&root& -> &Ptrs&O&Forest&Sep&In).
assert(Heap:Yn post next)by(unfold Yn;rewrite G;exact(proj1 Ptrs)).
assert(AtPost:Ykp post next lo hi kinds live)by(unfold Ykp;rewrite Mem;exact Forest).
destruct(YcoM post closed next root hash lo hi kinds live ret C Heap(proj1(proj2 O))Nd H In AtPost Tail)as(-> &End&Alloc).
exists next,kinds,live,root;split;[reflexivity|split;[rewrite GlobalEnd;exact Alloc|]].
split;[|exact(conj Sep In)].
unfold Ykp;rewrite Memory;exact End.
Qed.
End QaX9.
Module QaXA.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaWd Qr9 QaWc QaWe QaS Qae Qaa.
Open Scope N_scope.
Definition Y6d {F}(s:state 64 F)(ws:word 64)lo hi:Prop:=exists bound kinds live child,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ memory s(ws+n2w 24)%w=panSem.Word child/\ YaJ(N.max(w2n ws+40)(w2n bound))(globals s) /\ Ykp s bound lo hi kinds live/\ YEj 0(w2n ws+40)kinds live/\ YfX live child.
Lemma YcoO {F}(s t:state 64 F)(ws hp:word 64)lo hi:Y6d s ws lo hi ->Yn s hp ->YaJ(w2n hp)(globals t) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y6d t ws lo hi.
Proof.
intros(bound&kinds&live&child&Ws&Root&Alloc&Forest&Sep&In)Heap(stop&Stop&NoShrink&Ceiling)Key Keep.
destruct Alloc as(base&Base&Space&_).
unfold Yn in Heap;rewrite Heap in Base;injection Base as<-.
exists bound,kinds,live,child;rewrite Key;split;[exact Ws|split].
- rewrite Keep;[exact Root| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exists stop;split;[exact Stop|lia]|split;[|exact(conj Sep In)]].
apply(Ycn5 s t bound(w2n ws+40)lo hi kinds live Forest Sep).
intros a Above Below;apply Keep;lia.
Qed.
End QaXA.
Module QaXB.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaXA QaS.
Open Scope N_scope.
Definition YHj {F}(s:state 64 F)(ws hp:word 64)lo hi:Prop:=forall t:state 64 F,YaJ(w2n hp)(globals t) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y6d t ws lo hi.
Lemma YcoP {F}(s t:state 64 F)(ws hp:word 64)lo hi:YHj s ws hp lo hi ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YHj t ws hp lo hi.
Proof.
intros Forest Key Keep u Alloc UKey UKeep.
apply(Forest u Alloc(eq_trans UKey Key)).
intros a Lo Hi;rewrite UKeep,Keep by assumption;reflexivity.
Qed.
End QaXB.
Module QaXC.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaXB QaXA QaWe QaWd Qr9 QaWc QaS Qae Qaa.
Open Scope N_scope.
Definition YsU {F}(s:state 64 F)ws bs lo hi:Prop:=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ YaJ(w2n bs)(globals s) /\ YHj s ws bs lo hi/\hi<=w2n ws.
Theorem YcoQ {F}(s:state 64 F)ws bs bound kinds live child lo hi:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YaJ(w2n bs)(globals s) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->memory s(ws+n2w 24)%w=panSem.Word child ->N.max(w2n ws+40)(w2n bound)<=w2n bs ->Ykp s bound lo hi kinds live ->YEj 0(w2n ws+40)kinds live ->YfX live child ->hi<=w2n ws ->YsU s ws bs lo hi.
Proof.
intros Bs Backed Ws Cell Extent Forest Sep Live InputEnd.
split;[exact Bs|split;[exact Backed|split;[|exact InputEnd]]].
intros t(hp&Hp&Grow&Limit)Key Keep.
exists bound,kinds,live,child;rewrite Key;split;[exact Ws|split].
- rewrite Keep;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
- split;[exists hp;split;[exact Hp|lia]|split;[|exact(conj Sep Live)]].
apply(Ycn5 s t bound(w2n ws+40)lo hi kinds live Forest Sep).
intros a Above Below;apply Keep;lia.
Qed.
Lemma YcoR {F}(s:state 64 F)ws bs lo hi:YsU s ws bs lo hi ->Y6d s ws lo hi.
Proof. intros(_&Alloc&Forest&_);exact(Forest s Alloc eq_refl(fun _ _ _=>eq_refl)). Qed.
Theorem Y4Z {F}(s t:state 64 F)ws bs hp lo hi:YsU s ws bs lo hi ->Yn s hp ->YaJ(w2n hp)(globals t) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YsU t ws bs lo hi.
Proof.
intros(Bs& (base&Base&Older&_) &Forest&InputEnd)Ptr(next&Next&Grow&Limit)Key Ws Keep.
unfold Yn in Ptr;rewrite Ptr in Base;injection Base as<-.
split;[now rewrite Key|split].
- exists next;split;[exact Next|lia].
- split;[|exact InputEnd].
apply(YcoP s t ws bs lo hi Forest Ws).
intros a Low High;apply Keep;lia.
Qed.
End QaXC.
Module QaXD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaNU Qcr Qo8 QaS QcB QLW QbX QaB QaO Qfn Qfq Qag QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma allocated_block_frontier {F}(s t:state 64 F)low ret:mapped s ->YaJ low(globals s) ->evaluate(YRl,s)=(Some(panSem.Return ret),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs/\ YaJ(w2n bs)(globals t).
Proof.
intros M(bs&Heap&Low&Ceiling)Run.
destruct(YaG(Ymm(strlit "bs")80)YB7 s t ret eq_refl Run)as(mid&Alloc&Fields).
destruct(Ytu s mid(strlit "bs")80 bs(proj1 M)Heap Ceiling eq_refl Alloc)as(_&_&_&Globals).
pose proof(YI _ _ _ _ Alloc M)as Map.
exists bs;split;[|split;[exact Low|]].
2:exact(Y4D s t YRl _ _ ltac:(vm_compute;reflexivity)M(ex_intro _ bs(conj Heap(conj(N.le_refl _)Ceiling)))Run(or_intror(ex_intro _ ret eq_refl))).
rewrite(Yao _ _ block_state_unchanged_by_tables(YB7,mid)(proj1 Map)ltac:(vm_compute;reflexivity)_ _ Fields).
change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs)).
rewrite Globals,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcoS {F}(s t:state 64 F)low ret:mapped s ->YaJ low(globals s) ->evaluate(YcRR,s)=(Some(panSem.Return ret),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs/\ YaJ(w2n bs)(globals t).
Proof.
intros M Floor Run.
rewrite witness_cache_initializer_shape in Run.
destruct(YaG(Store(YRF(strlit "ws")(n2w 24))(Var Local(strlit "root")))YcmJ s t ret eq_refl Run)as(cache&Install&Cache).
destruct(Ybr _ _ _ _ Install)as(_&RootGlobals).
pose proof(YI _ _ _ _ Install M)as MapCache.
destruct(Ysj _ _ _ _ _ _ _ _ _ _(reached_root _ cache)Cache)as(args&body&ls&shape&val&z&last&_&Lookup&_&Call&Scalar&_&Tail& ->).
destruct(YfI val Scalar)as(tab& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 MapCache),Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
set(continued:=set_var(strlit "t")(ValWord tab)(set_locals(locals cache)z))in Tail.
assert(Alloc:YaJ low(globals continued)).
{ exact(Y4D callee z(Yh guestFn_htab_new)_ low eq_refl MapCache ltac:(change(YaJ low(globals cache));now rewrite RootGlobals)Call(or_intror(ex_intro _ _ eq_refl))). }
destruct(YaG YcmI YRl continued last ret eq_refl Tail)as(block&Store&RunBlock).
destruct(Ybr _ _ _ _ Store)as(_&CacheGlobals).
assert(Mb:mapped block)by exact(YI _ _ _ _ Store(YI _ _ _ _ Call MapCache)).
exact(allocated_block_frontier block last low ret Mb ltac:(rewrite CacheGlobals;exact Alloc)RunBlock).
Qed.
End QaXD.
Module QaXE.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaWg Qo3 QaX9 QaWf QaNU QaNX QaNY QaS QaVs Qar Qad QT QU QQ QAr QaWd Qag QaXC QaXD Qaa.
Open Scope N_scope.
Theorem YcoT {F}(s t:state 64 F) (ws fp sp db hash descriptors:word 64)n lo hi ret:mapped s ->YaH s ws fp sp ->YbD ws fp sp ->YoM s db descriptors n lo hi ->w2n descriptors+16*n<=w2n ws ->hi<=w2n ws ->Ya s(strlit "nodedb")db ->Ya s(strlit "state_root")hash ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists bs,YsU t ws bs lo hi/\memory t ws=panSem.Word db.
Proof.
intros M Arena Order Db Extent Cap DbWord Hash Run.
destruct(YcnB s t ws db hash descriptors n lo hi ret M(proj1 Arena)(proj1(proj2 Order))Extent DbWord Hash Db Run)as(en&decoded&value&post&closed&_&DB&H&Owned&Decode&Map&Frame&Room&Ws&DbCell&LocalRoot&MapPost&Mem&G&Finish&FinalMem&FinalG).
set(base:=Yac ws(n2w 40))in*.
destruct(Frame fp sp Arena Order)as(Old&Ord).
destruct(YcoN en decoded base fp sp db hash descriptors n lo hi value Map Old Ord Owned ltac:(lia)ltac:(lia)DB H Decode)as(bound&kinds&live&root& -> &Alloc&Forest&Sep&In).
assert(W:YaJ(w2n ws+40)(globals post)).
{ rewrite G.
destruct(YcRa en decoded base fp sp _ Map Old Ord Decode)as(top&Ptr&Grow&Limit).
exists top;split;[exact Ptr|lia]. }
assert(A:YaJ(w2n bound)(globals post))by(rewrite G;exact Alloc).
assert(Post:Ya post(strlit "root")root)by exact LocalRoot.
assert(Where:FLOOKUP(globals post)(strlit "ws")=Some(ValWord ws)).
{ rewrite G;destruct decoder_keeps_ws as(Closed&Check).
rewrite(Yao _ _ Closed(Yh guestFn_decode_witness_to_mpt,en) (proj1 Map)Check _ _ Decode);exact Ws. }
assert(Graph:Ykp post bound lo hi kinds live)by(unfold Ykp;rewrite Mem;exact Forest).
destruct(YcnA post closed bound ws root(w2n base)lo hi kinds live ret MapPost A W Where Post Room Graph Sep Finish)as(Stored&FinalForest&Keeps).
assert(Floor:YaJ(N.max(w2n ws+40)(w2n bound))(globals post)).
{ destruct W as(h&Heap&WH&Limit);destruct A as(h' &OldHeap&Bound&_).
rewrite Heap in OldHeap;injection OldHeap as<-.
exists h;split;[exact Heap|lia]. }
destruct(YcoS post closed _ ret MapPost Floor Finish)as(bs&Bs&Older&Backed).
assert(DbCellFinal:memory t ws=panSem.Word db).
{ assert(Apart:forall off,0<off<40 ->ws<>(ws+n2w off)%w).
{ intros off SeparatedRanges E;apply(f_equal w2n)in E.
rewrite Yq in E by(pose proof(w2n_lt base);lia);lia. }
assert(BackedWs:YaJ(w2n ws+8)(globals post)).
{ destruct W as(front&HeapFront&Fit&CapTop);exists front;split;[exact HeapFront|lia]. }
assert(NonNull:ws<>(n2w 0+n2w 24)%w).
{ intro E;apply(f_equal w2n)in E;change(w2n ws=24)in E.
pose proof(proj1 Order)as Base;change(2701131776<=w2n ws)in Base;lia. }
rewrite FinalMem,(Keeps ws BackedWs(Apart 24 ltac:(lia))(Apart 32 ltac:(lia))),Mem.
rewrite(YcRZ en decoded base fp sp(ValWord root)ws Map Old Ord Decode ltac:(lia)NonNull);exact DbCell. }
exists bs;split;[|exact DbCellFinal].
apply(YcoQ t ws bs bound kinds live root lo hi).
- rewrite FinalG;exact Bs.
- rewrite FinalG;exact Backed.
- rewrite FinalG.
rewrite(Yao(strlit "ws")_ world_state_unchanged_by_tables(YcRR,post)(proj1 MapPost)ltac:(vm_compute;reflexivity)_ _ Finish);exact Where.
- rewrite FinalMem;exact Stored.
- exact Older.
- unfold Ykp;rewrite FinalMem;exact FinalForest.
- intros node Live;destruct(Sep node Live)as[Prev|Next];[now left|right;lia].
- exact In.
- exact Cap.
Qed.
End QaXE.
Module QaXF.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWg QaVs Qg8 Qac Qae Qad QQ QN QT QU Qdd QJ QaA QaY QaWi QTP QxR Qdi QY QaXE Qar QaWd QAr QaXC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Theorem YcoU {F}(s t:state 64 F) (hp db descriptors:word 64)n lo hi:mapped s ->YZ s ->Yn s hp ->w2n hp<=w2n Yy ->hi<=w2n hp ->w2n descriptors+16*n<=w2n hp ->Ya s(strlit "nodedb")db ->YoM s db descriptors n lo hi ->evaluate(discard "state_init"YFS,s)=(None,t) ->exists en last hash root,reached(discard "state_init"YFS)s witness_root_body en/\ code en=Yi/\Ya en(strlit "db")db/\Ya en(strlit "root_hash")hash/\ YoM en db descriptors n lo hi/\ evaluate(witness_root_body,en)=(Some(panSem.Return root),last) /\ exists bs,YsU t hp bs lo hi/\memory t hp=panSem.Word db.
Proof.
intros M(base&fp&sp&Arena&Ord)Hp Top Hi Descs Db Owner Run.
assert(base=hp)by(pose proof(proj1 Arena)as H;rewrite Hp in H;now injection H).
subst base.
destruct(YbP _ _ _ _ _ Run Logic.I)as(args&pc&ls&rt&val&u&Args&Look&Call&_& ->).
pose proof Args as ActualArgs.
cbn[YFS extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "nodedb")))with(FLOOKUP(locals s)(strlit "nodedb"))in Args.
change(eval s(Var Local(strlit "codedb")))with(FLOOKUP(locals s)(strlit "codedb"))in Args.
rewrite Db in Args;cbn[option.OPTION_BIND]in Args.
destruct(eval s(YjY(strlit "parent")32))as[h|]eqn:H in Args;[|discriminate Args].
destruct(YgT _ _ _ H)as(hash& ->).
destruct(FLOOKUP(locals s)(strlit "codedb"))as[c|]eqn:C in Args;[|discriminate Args].
injection Args as<-.
pose proof Look as EntryLook.
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YcnB entry u hp db hash descriptors n lo hi val M Hp Top Descs eq_refl eq_refl Owner Call)as(en&last&root&post&closed&At&D&Hash&Owned&Decode&_).
assert(First:reached(discard "state_init"YFS)s(Yh guestFn_state_init)entry).
{ eapply reached_child;[apply reached_root|eapply called_run].
exists[ValWord db;ValWord hash;c];split.
- exact ActualArgs.
- split;[exact EntryLook|exact(YkD _ _ _ _ Run)]. }
assert(Visit:reached(discard "state_init"YFS)s witness_root_body en)by(exact(reached_trans _ _ _ _ _ _ First At)).
exists en,last,hash,root.
split;[exact Visit|split;[exact(proj1(path_mapped _ _ _ _ M Visit))|]].
split;[exact D|split;[exact Hash|split;[exact Owned|split;[exact Decode|]]]].
destruct(YcoT entry u hp fp sp db hash descriptors n lo hi val M Arena Ord Owner Descs Hi eq_refl eq_refl Call)as(bs&Forest&Pointer).
exists bs;exact(conj Forest Pointer).
Qed.
End QaXF.
Module QaXG.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QaVs QaVt QaS Qae.
Open Scope N_scope.
Definition YcoV {F}(s:state 64 F) (floor db arr:word 64)(low count lo hi:N):Prop:=forall t:state 64 F,YaJ(w2n floor)(globals t) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,low<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->YoM t db arr count lo hi.
Theorem YcoW {F}(s:state 64 F)floor db arr low count lo hi:Yn s floor ->low<=w2n db -> (0<count ->low<=w2n arr) ->w2n arr+16*count<=w2n floor ->YoM s db arr count lo hi ->YcoV s floor db arr low count lo hi.
Proof.
intros Heap TableBase RowsBase RowsEnd Owner t Allocated Dom Endian Keep.
pose proof(Yckw s db arr count lo hi Owner)as(_&Rows).
refine(Yckz s t db arr count lo hi floor Owner Heap Allocated Dom Endian _ _).
- intros a Above Below;apply Keep;lia.
- destruct(N.eq_dec count 0)as[->|Positive];[intros i Below;lia|].
apply(Ycl0 s t arr floor count lo hi RowsEnd Rows).
specialize(RowsBase ltac:(lia));intros a Above Below;apply Keep;lia.
Qed.
Theorem YcoX {F}(s t:state 64 F)floor db arr low count lo hi:YcoV s floor db arr low count lo hi ->memaddrs t=memaddrs s ->be t=be s -> (forall a,low<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->YcoV t floor db arr low count lo hi.
Proof.
intros Registry Dom Byte Keep u Alloc EqDom EqByte Words.
refine(Registry u Alloc(eq_trans EqDom Dom)(eq_trans EqByte Byte)_).
intros a Low High;rewrite Words,Keep by assumption;reflexivity.
Qed.
End QaXG.
Module QaXH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qo3 QHC QaVs QaXG Qar Qad QaS Qae QQ QN QT QaA Qak QaY Qg8.
Open Scope N_scope.
Lemma YcoY {F}(s t:state 64 F)hp ret:mapped s ->YZ s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->YaJ(w2n hp)(globals t) /\memaddrs t=memaddrs s/\be t=be s/\ forall a,sourceBase<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Map Arena Heap Limit Run.
assert(Allocated:YaJ(w2n hp)(globals s)).
{ exists hp;split;[exact Heap|lia]. }
destruct(YcRq s t(w2n hp)ret Map Arena Allocated Run)as(_&Backed).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Keep:forall a,sourceBase<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low Fit;refine(YcRe s t a ret Map Arena Low _ Run).
exists hp;split;[exact Heap|lia]. }
exact(conj Backed(conj Domain(conj Byte Keep))).
Qed.
Local Opaque evaluate Yi.
Theorem YcoZ {F}(s t:state 64 F)hp db arr low n lo hi:mapped s ->YZ s ->Yn s hp ->w2n hp<=w2n Yy ->sourceBase<=low ->low<=w2n db ->(0<n ->low<=w2n arr) ->w2n arr+16*n<=w2n hp ->YoM s db arr n lo hi ->evaluate(discard "state_init"YFS,s)=(None,t) ->YoM t db arr n lo hi/\YcoV t hp db arr low n lo hi.
Proof.
intros Map Arena Heap Limit Base DbLow RowsLow RowsEnd Owner Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(args&body&ls&sh&ret&u&Args&Lookup&Call&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Map)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock s))in Call.
destruct(YcoY entry u hp ret Map Arena Heap Limit Call)as(Backed&Domain&Byte&Keep).
pose proof(YcoW s hp db arr low n lo hi Heap DbLow RowsLow RowsEnd Owner)as Registry.
assert(Scoped:forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory s a)by(intros a Above Below;apply Keep;lia).
change(YoM u db arr n lo hi/\YcoV u hp db arr low n lo hi).
exact(conj(Registry u Backed Domain Byte Scoped) (YcoX s u hp db arr low n lo hi Registry Domain Byte Scoped)).
Qed.
End QaXH.
Module QaXI.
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
Import QaWN QaVs QaWO QaXF QaXH QaXG Qhz QaWK QaWH Qbd Qg8 QaNS QaNT QaNL QaVb Qae Qad QQ QN QT QU Qbg Qaa QZ QxR QJ QaY QaWd QaXC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma witness_workspace_frontier {F}(s:state 64 F)low st pad out:Yqp s low st pad out ->exists hp,Yn s hp/\sourceBase<=w2n hp<=w2n Yy/\low<=w2n hp/\w2n hp mod 8=0.
Proof.
intros((hp&fp&sp& (Hp&_) &Base&_&_&_&_&Al&_) & (q&Q&Floor&Top) &_).
rewrite Hp in Q;injection Q as<-.
apply aligned_iff in Al.
exists hp;exact(conj Hp(conj(conj Base Top)(conj Floor Al))).
Qed.
Theorem Ycoa {F}(s u:state 64 F) (si descriptors st pad out:word 64)n m lo hi high p:mapped s ->Yqp s high st pad out ->Ya s(strlit "si")si ->Yl s si 40=panSem.Word descriptors ->Yl s si 48=panSem.Word(n2w n) ->Yl s si 64=panSem.Word(n2w m) ->n<1073741824 ->m<1073741824 ->YG2 s descriptors n lo hi ->sourceBase<=w2n si ->hi<=high ->w2n descriptors+16*n<=high -> (0<n ->w2n si+96<=w2n descriptors) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->reached(YcR8(strlit "nodedb"))s p u ->Yeg p=true ->exists tab z finish en last hash root,evaluate(discard "state_init"YFS,z)=(None,finish) /\ reached YcRr finish p u/\code finish=Yi/\ reached(discard "state_init"YFS)z(Yh guestFn_decode_witness_to_mpt)en/\ code en=Yi/\Ya en(strlit "db")tab/\Ya en(strlit "root_hash")hash/\ YoM en tab descriptors n lo hi/\ evaluate(Yh guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return root),last) /\ exists ws bs,YsU finish ws bs lo hi/\memory finish ws=panSem.Word tab/\ YoM finish tab descriptors n lo hi/\ w2n descriptors+16*n<=w2n ws/\ sourceBase<=w2n tab/\(0<n ->sourceBase<=w2n descriptors) /\ YcoV finish ws tab descriptors(w2n si)n lo hi.
Proof.
intros M W Si Ptr N Code SmallN SmallM Rows InputBase Hi Extent Older As Ap St Pad Out Size At Marker.
destruct(witness_workspace_frontier _ _ _ _ _ W)as(tab&Tab&TabRange&High&Al).
pose proof(proj2(proj2 W))as Scratch;destruct Scratch as(StG&PadG&OutG).
rewrite database_bindings_shape in At.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Marker At)as(pc&ls&rt&val&t&Entry&Run&R1).
destruct(Ycm0 s t si descriptors tab st pad out 40 n lo hi pc ls rt val M Si Ptr N SmallN ltac:(lia)Rows Tab TabRange Al StG PadG OutG As Ap ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Entry Run)as(-> &Owner).
lazymatch type of R1 with reached _ ?v _ _=>set(b:=v)in*end.
destruct(YcRL s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt(ValWord tab)M W Si N SmallN As Ap St Pad Out Entry Run)as(Mb&Wb&Frame&Locals).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Locals by discriminate;exact Si).
assert(Count:Yl b si 64=panSem.Word(n2w m)).
{ unfold Yl;rewrite Frame;[exact Code| |];rewrite Yq by(pose proof(w2n_lt tab);lia);lia. }
destruct(witness_workspace_frontier _ _ _ _ _ Wb)as(codebase&Base&CodeRange&CodeHigh&CodeAlign).
pose proof(proj2(proj2 Wb))as ScratchB;destruct ScratchB as(StB&PadB&OutB).
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Marker R1)as(pc2&ls2&rt2&codevalue&t2&Entry2&Run2&R2).
pose proof(Ycm1 b t2 si tab descriptors codebase st pad out n m lo hi pc2 ls2 rt2 codevalue Mb Sib Base CodeRange CodeAlign Count SmallM StB PadB OutB As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Owner Entry2 Run2)as Owner2.
lazymatch type of R2 with reached _ ?v _ _=>set(z:=v)in*end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run2 Mb).
pose proof(YcRK b t2 high st pad out _ pc2 ls2 rt2 codevalue(strlit "codedb")Mb Wb Entry2 Run2)as Wz.
destruct(witness_workspace_frontier _ _ _ _ _ Wz)as(hp&Hp&HpRange&HpHigh&_).
assert(DbZ:Ya z(strlit "nodedb")tab).
{ apply Yat;[discriminate|].
unfold Ya;change(FLOOKUP(locals b)(strlit "nodedb")=Some(ValWord tab)).
apply YaS. }
rewrite state_setup_shape in R2.
destruct(Ycll(discard "state_init"YFS)YcRr z p u eq_refl(proj1 Mz)eq_refl R2 Marker)as(finish&Init&Rest).
destruct(YcoU z finish hp tab descriptors n lo hi Mz(proj1 Wz)Hp(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(en&last&hash&root&Visit&C&Db&Hash&Owned&Decode&bs&Forest&Pointer).
exists tab,z,finish,en,last,hash,root.
split;[exact Init|split;[exact Rest|split]].
- exact(proj1(YI _ _ _ _ Init Mz)).
- split;[exact Visit|split;[exact C|split;[exact Db|split;[exact Hash|split;[exact Owned|split;[exact Decode|]]]]]].
assert(DbLow:sourceBase<=w2n tab)by exact(proj1 TabRange).
assert(RowsLow:0<n ->sourceBase<=w2n descriptors)by(intro Positive;specialize(Older Positive);lia).
assert(RowsFit:w2n descriptors+16*n<=w2n hp)by lia.
assert(SiTab:w2n si<=w2n tab)by lia.
assert(SiRows:0<n ->w2n si<=w2n descriptors)by(intro Positive;specialize(Older Positive);lia).
destruct(YcoZ z finish hp tab descriptors(w2n si)n lo hi Mz(proj1 Wz)Hp(proj2 HpRange)InputBase SiTab SiRows RowsFit Owner2 Init)as(Registry&Protect).
exists hp,bs;exact(conj Forest(conj Pointer(conj Registry(conj RowsFit(conj DbLow(conj RowsLow Protect)))))).
Qed.
End QaXI.
Module QaXJ.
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
Import QN QT QU Qaa QaM QJ QQ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR Qah Qbs QaS.
Local Opaque guestAst evaluate_decls.
Import Qan QaVL QaVS Qbd Qd4 QaVx QaW1 QaW0 QaWJ QaWK QaWL Qa6 QaNS QaVu QaXI QaVs QaXG QaWd QaXC.
Theorem Ycob input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev u ->exists si pl fin key,Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n si+96<=w2n pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YaJ(w2n fin)(globals u) /\YciV u pl fin/\ (exists lo ws bs,sourceBase<=lo/\YsU u ws bs lo(w2n si) /\ exists tab arr count,memory u ws=panSem.Word tab/\YoM u tab arr count lo(w2n si) /\ w2n arr+16*count<=w2n ws/\sourceBase<=w2n tab/\(0<count ->sourceBase<=w2n arr) /\ YcoV u ws tab arr(w2n si)count lo(w2n si) /\ (forall digits,Yn(YcC start)digits ->w2n digits+640<=w2n si) /\ (forall hash,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si)).
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yeg Yev=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yciu HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(YclD input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(YclF b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yqp v(w2n fin)YcZ YcY out)by(unfold Yqp;change(Yqp b(w2n fin)YcZ YcY out);unfold Yqp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YclH v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Yclt h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
pose proof(Ycl4 b db si arr fin count lo ltac:(lia)Extent Slots Rows)as(Small&RowPtr&RowCount&RowData&RowOrder).
destruct(Ycoa db u si arr YcZ YcY out count m lo(w2n si) (w2n fin)Yev Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)as(tab&z0&finish&en&last0&hash&decoded&_&Route&Code&_&_&_&_&_&_&ws&bs&Forest&Pointer&Registry&RegistryRange&RegistryLow&RowsLow&Protect).
pose proof(Yclw finish u Code Route)as Equal;subst finish.
destruct(Yclu db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Yclv z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Yclw last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,key;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[exact Gap|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Fl|]]]]].
split.
- apply(YciW b u pl fin fin Desc(N.le_refl _));intros;apply Keep;lia.
- exists lo,ws,bs;split;[exact Lo|split;[exact Forest|]].
exists tab,arr,count.
assert(HashFit:forall hash,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si).
{ intros YHL Binding.
change(FLOOKUP(globals(YcC(set_clock k s0)))(strlit "mpt_hash_scratch")=Some(ValWord YHL))in Binding.
rewrite OutStart in Binding;injection Binding as<-;exact OutRoom. }
exact(conj Pointer(conj Registry(conj RegistryRange(conj RegistryLow(conj RowsLow(conj Protect(conj DigitFit HashFit))))))).
Qed.
Theorem Ycoc input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev u ->exists si pl fin key,Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n si+96<=w2n pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YaJ(w2n fin)(globals u) /\YciV u pl fin/\ (exists lo ws bs,sourceBase<=lo/\YsU u ws bs lo(w2n si)).
Proof.
intros D start At.
destruct(Ycob input ctxt s0 k u D At)as(si&pl&fin&key&Si&Pl&Obj&Span&Key&Front&Room&Alloc&Desc&lo&ws&bs&Base&Forest&Registry).
exists si,pl,fin,key;repeat first[assumption|split].
exists lo,ws,bs;exact(conj Base Forest).
Qed.
Import QfN.
Definition Ycod {F}(s:state 64 F)pl hp:=w2n pl+136<=w2n hp/\exists arr n,memory s(pl+n2w 32)%w=Word arr/\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\ (0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp/\YcgS s arr hp n.
Theorem Ycoe input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev u ->exists si pl fin key,Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n si+96<=w2n pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YaJ(w2n fin)(globals u) /\Ycod u pl fin.
Proof.
intros D start At.
destruct(Ycoc input ctxt s0 k u D At)as(si&pl&fin&key&Si&Pl&Obj&Span&Key&Front&Room&Alloc&Desc&_).
destruct Desc as(Size&arr&n&Pa&Nu&N&Order&Fit& [Raw Bounds]).
exists si,pl,fin,key;repeat first[assumption|split];exists arr,n;repeat first[assumption|split].
Qed.
End QaXJ.
Module QaXK.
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
Import QU QiB QaM QaX QZ Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qd0 Qf0 QaQ QaZ QU QbC.
Import asm.
Import QxR Qdd.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Qd0 Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu Qdd QZ QbC.
Definition Ycof:exp 64:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "ntx")).
Definition Ycog:prog 64:=If(Cmp Equal(panLang.Load One Yc8h)(panLang.Const(n2w 0))) (Raise(strlit "BlockErr")(panLang.Const(n2w 4)))panLang.Skip.
Definition Ycoh:prog 64:=Seq Ycog(Assign Local(strlit "i")(Op Add[Var Local(strlit "i");panLang.Const(n2w 1)])).
Definition Y8a:prog 64:=While Ycof Ycoh.
Definition Ycoi {F}(s:state 64 F)arr n:=forall j,j<n ->exists w,memory s(Ynm arr j)=Word w/\ w<>n2w 0.
Lemma Ycoj {F}(s:state 64 F)i n:i<=n ->n<9223372036854775808 ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "ntx")(n2w n) ->eval s Ycof=Some(ValWord(if i<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I K;cbn[Ycof eval];rewrite I,K;cbn[word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N i)(Z.of_N n)),(N.ltb_spec i n);lia||reflexivity.
Qed.
Lemma Ycok {F}(s t:state 64 F)arr i:Ya s(strlit "txs")arr ->Ya s(strlit "i")(n2w i) ->evaluate(Ycoh,s)=(None,t) ->exists w,memory s(Ynm arr i)=Word w/\w<>n2w 0/\t=set_var(strlit "i")(ValWord(n2w(i+1)))s.
Proof.
intros A I E;destruct(Ya5 _ _ _ _ E)as(u&Check&Inc).
unfold Ycog in Check;rewrite evaluate_eqn in Check;cbn[evaluate_body]in Check.
assert(U:forall e:exp 64,eval s(Cmp Equal e(panLang.Const(n2w 0)))=match eval s e with Some(Val(Word w))=>Some(ValWord(if bool_decide(w=n2w 0)then n2w 1 else n2w 0))|_=>None end).
{ intro e;cbn[eval];destruct(eval s e)as[[[w]| |]|];reflexivity. }
rewrite U in Check.
destruct(eval s(panLang.Load One Yc8h))as[v|]eqn:R;[|discriminate Check].
destruct(YgT _ _ _ R)as(w& ->);cbn[ValWord word_cmp]in Check.
destruct(bool_decide(w=n2w 0))eqn:Z.
- change(evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 4)),s)=(None,u))in Check;rewrite evaluate_eqn in Check;cbn[evaluate_body eval]in Check;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));repeat match type of Check with context[if ?b then _ else _]=>destruct b eqn:? end;discriminate Check.
- change(evaluate(panLang.Skip,s)=(None,u))in Check;rewrite evaluate_eqn in Check;injection Check as<-.
exists w;split;[exact(YlY _ _ _ _(Yc8o s arr i A I)R)|split;[intro Eq;subst w;discriminate Z|]].
destruct(Yc5 _ _ _ _ Inc)as(val&Read& ->);cbn[eval extra.OPT_MMAP]in Read;rewrite I in Read;injection Read as<-;rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Theorem Ycol {F}(s t:state 64 F)arr n:n<9223372036854775808 ->Ya s(strlit "txs")arr ->Ya s(strlit "ntx")(n2w n) ->Ya s(strlit "i")(n2w 0) ->evaluate(Y8a,s)=(None,t) ->Ycoi t arr n/\memory t=memory s.
Proof.
intros Cap;assert(All:forall fuel st i,clock st=fuel ->i<=n ->Ya st(strlit "txs")arr ->Ya st(strlit "ntx")(n2w n) ->Ya st(strlit "i")(n2w i) ->Ycoi st arr i ->evaluate(Y8a,st)=(None,t) ->Ycoi t arr n/\memory t=memory st).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i<- Le A K I Prior E.
unfold Y8a in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ycoj st i n Le Cap I K)in E.
destruct(N.ltb_spec i n)as[Less|Done].
- cbn[ValWord bool_decide]in E;destruct(clock st=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ycoh,dec_clock st))as[[o|]u]eqn:Row;[pose proof(YfU Ycoh eq_refl _ _ _ Row)as Fw;destruct o;try contradiction;discriminate E|].
destruct(Ycok(dec_clock st)u arr i A I Row)as(w&Cell&Nz& ->).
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
End QaXK.
Module QaXL.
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
Import QN QT Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIw Qhu QaXK Qis QfN.
Theorem Ycom {F}(before after:state 64 F)arr h next n:YcgS before arr h n ->Ycoi after arr n ->w2n h<=w2n next ->w2n arr+16*n<=w2n next -> (forall j,j<n ->memory after(arr+n2w(16*j))%w=memory before(arr+n2w(16*j))%w/\memory after(Ynm arr j)=memory before(Ynm arr j)) ->YoT after arr next n.
Proof.
intros Raw Positive Grow Room Words j J;destruct(Raw j J)as(ptr&len&P&L&V);destruct(Positive j J)as(w&Cell&Nz);destruct(Words j J)as(Pj&Lj).
rewrite Lj,L in Cell;injection Cell as<-;exists ptr,len;rewrite Pj,Lj;exact(conj P(conj L(conj(YcgU h next ptr len Grow V)Nz))).
Qed.
End QaXL.
Module QgP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qaj QY QgW QaX.
Import SourceSemantics.
Import QaT Qbs.
Local Opaque guestAst Yi.
Example block_pointer_after_init:forallb(Qag.entry_ok(strlit "bs")YdE)(functions guestAst)=true/\keeps_key(strlit "bs")YdE Yev=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qg1 QaN Qdb QgW Qab Qaj.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaXK QU Qdd QZ.
Definition Ycon:=Seq panLang.Skip(Dec(strlit "txs")One(panLang.Load One(increment(strlit "pl")(n2w 32))) (Dec(strlit "ntx")One(panLang.Load One(increment(strlit "pl")(n2w 40))) (Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Y8a(Seq panLang.Skip Yy7))))).
Example checked_header_scan_shape:Yev=Ycon.
Proof. reflexivity. Qed.
Lemma Ycoo {F} p q(s sys:state 64 F):YKa(Seq p q)=false ->excludes_site YKa(fun _=>false)p=true ->code s=Yi ->reached(Seq p q)s system_body sys ->exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t/\reached q t system_body sys.
Proof.
intros Off Ex C Visit;destruct(Ya3 _ _ _ _ Visit)as[(Eq&_)|(r&st&Edge&Sub)].
{ assert(Bad:YKa system_body=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(YaR YKa(fun _=>false)ltac:(vm_compute;reflexivity)_ _ _ _ C Ex Sub);discriminate|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma Ycop {F} k e p(s sys:state 64 F):YKa(Dec k One e p)=false ->reached(Dec k One e p)s system_body sys ->exists v,eval s e=Some v/\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)system_body sys.
Proof.
intros Off Path;destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(r&st&Edge&Sub)].
{ assert(Bad:YKa system_body=true)by reflexivity;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem Ycoq {F}(s sys:state 64 F)pl arr n:code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<9223372036854775808 ->reached Yev s system_body sys ->exists h,reached Yev s Yy7 h/\reached Yy7 h system_body sys/\Ycoi h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold Ycon in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(Ycoo a b st sys eq_refl eq_refl C Path)as(s1&Skip&R1&P1)end;rewrite evaluate_eqn in Skip;injection Skip as<-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(Ycop k e b st sys eq_refl P1)as(v&Read&R2&P2)end.
destruct(YgT _ _ _ Read)as(w& ->);pose proof(YlY _ _ _ _(Ybj _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(Ycop k e b st sys eq_refl P2)as(v&ReadN&R3&P3)end.
destruct(YgT _ _ _ ReadN)as(w& ->);pose proof(YlY _ _ _ _(Ybj _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(Ycop k e b st sys eq_refl P3)as(v& [= <-] &R4&P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in*end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(Ycoo a b st sys eq_refl eq_refl C P4)as(mid&Scan&R5&Suffix)end.
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(Ycol entry mid arr n Cap T Nn I Scan)as(Pos&Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(Ycoo a b st sys eq_refl eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)Suffix)as(h&Final&R6&End)end;rewrite evaluate_eqn in Final;injection Final as<-.
exists mid;split;[rewrite checked_header_scan_shape;unfold Ycon;eapply reached_trans;[exact R1|];eapply reached_trans;[exact R2|];eapply reached_trans;[exact R3|];eapply reached_trans;[exact R4|];eapply reached_trans;[exact R5|exact R6]|].
pose proof(YgH _(@Yh3 F)Y8a eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybg(strlit "si")Y8a eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QgP.
Module QiY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qbd QY QaW QgW QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcN Qg1 QaW Qbd QfE QhI Qii QfN Qan QaXJ QaVL QaXL QgP.
Theorem Ycor input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->exists h hdr si pl arr n,reached QG.entry_call start Yy7 h/\ reached Yy7 h(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn h hdr/\w2n hdr<=w2n Yy/\YcO h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\w2n YG<=w2n pl/\w2n pl+48<=w2n hdr/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\ (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoT h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcU8 input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycoe input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room& (hp&Hp&Floor&_) &Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
unfold Yn in H;rewrite H in Hp;injection Hp as<-.
destruct(Ycoq st sys pl arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
exists h,hdr,si,pl,arr,n;split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]]]].
split;[apply(YqT st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia].
- split;[lia|apply(Ycom st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End QiY.
Module QaXM.
Import QaU Qai QiR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcN Qep QhI Qii QfN Qan Qjk Qjm.
Theorem Ycos input ctxt s0 k en fin hdr si pl arr n ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgG en ->Yn en hdr ->w2n hdr<=w2n Yy ->YcO en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoT en arr hdr n ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->exists u last,reached YgG en YMQ u/\evaluate(YMQ,u)=(Some(panSem.Return ret),last) /\ YaJ(w2n hdr)(globals u) /\YcO u hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
destruct(Ych9 input ctxt s0 k en fin hdr si pl arr n ret lower D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time)as(b&end_&wd&To&Phase&W&Low&Fit&Floor&Tab).
pose proof(YaP _ _ _ _ To)as Cut;rewrite Run,Phase in Cut;cbn[snd]in Cut.
destruct(YchC input ctxt s0 k b end_ hdr wd ret lower D(reached_trans _ _ _ _ _ _ Site To)Floor W Low ltac:(pose proof(w2n_lt Yy);lia)Tab Prior Saved Phase ltac:(lia))as(u&last&Next&End&Credit&Final).
exists u,last;split;[exact(reached_trans _ _ _ _ _ _ To Next)|auto].
Qed.
End QaXM.
Module QaXN.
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
Import QaM Qwt Qav Qbs QmQ Qmo QG Qlc.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import Qu3 QmQ QaSt QDf QC4.
Definition Ycot(p:prog 64):=match p with|Seq(panLang.Call(Some(None,None))f _)_=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Example early_hash_suffix_exclusion:forallb(YaD Ycot YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycou {F} a b(s u:state 64 F):code s=Yi ->Ycot(Seq a b)=false ->excludes_site Ycot YL6 a=true ->reached(Seq a b)s after_request_encoding u ->exists t,evaluate(a,s)=(None,t) /\reached b t after_request_encoding u.
Proof.
intros C NotHere Clean Path;destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)].
{ rewrite Eq in NotHere;discriminate NotHere. }
inversion Edge;subst;[pose proof(YaR _ _ early_hash_suffix_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem Ycov {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s after_request_encoding u ->YMC u YSj YUX.
Proof.
intros M Base Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x after_request_encoding u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
destruct(Ycou YgO _ entry u(proj1 M)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;change(code a=code entry)in Ca.
destruct(Ycou YnI _ a u(eq_trans Ca(proj1 M))eq_refl eq_refl T1)as(b&Sha&T2).
exact(YceE entry a b M Base Mem Sha _ u T2).
Qed.
End QaXN.
Module QaXO.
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
Import QaM Qwt Qbs Qan QmQ QcB Qmo QG Qlc.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import alignment.
Import QmQ QaSt QaXN QcB Qan.
Theorem Ycow {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s after_request_encoding u ->Yb5 u YcZ YcY YG.
Proof.
intros M Base Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x after_request_encoding u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
destruct(Ycou YgO _ entry u(proj1 M)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;change(code a=code entry)in Ca.
destruct(Ycou YnI _ a u(eq_trans Ca(proj1 M))eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ycou Yn3 _ b u(eq_trans Cb(proj1 M))eq_refl eq_refl T2)as(c&Sponge&T3).
exact(YbLQ entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End QaXO.
Module QaXP.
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
Import QN QT QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIw QWQ QaSb QaSt QiJ QiG Qep QaM QhI Qav QJ.
Definition Ycox(p:prog 64):=match p with|Seq(Call(Some(None,None))f(RField 0 _::_))_=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Definition Ycoy:=map strlit["rh";"bh";"h"].
Example header_hash_spine:forallb(YaD Ycox YcdB)(functions guestAst)=true/\ checked_spine Ycox YcdB YgG=true/\ checked_spine Ycox YcdB indexed_transactions=true/\ forallb(fun key=>spine_slot Ycox key indexed_transactions)Ycoy=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycoz {F}(pre u:state 64 F):mapped pre ->reached indexed_transactions pre after_request_encoding u ->YCO Ycoy pre u.
Proof.
intros M P;destruct header_hash_spine as(Closed&_&Spine&Keys).
pose proof(YX0 Ycox YcdB Closed indexed_transactions Spine pre u after_request_encoding(proj1 M)P eq_refl)as Path.
intros key In;apply(Yzk _ _ _ _ _ _ Path);rewrite forallb_forall in Keys;exact(Keys key In).
Qed.
End QaXP.
Module QaXQ.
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
Import QN QT QU QaB QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qdd QaY QaIw.
Import QcN QcB QVE QaM ProtectedGlobal Qa4 QTP QaA.
Definition header_keccak_args:list(exp 64):=[YjY(strlit "pl")64;YjY(strlit "pl")72;loc "bh"].
Definition header_final_keccak:prog 64:=Seq(discard "keccak256" header_keccak_args)(panLang.Return(loc "h")).
Theorem Ycp0 {F}(s t:state 64 F)hdr dst ret:mapped s ->Yb5 s YcZ YcY YG ->Ya s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->YcO s hdr ->evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->FLOOKUP(locals s)(strlit "h")=Some ret/\YcO t hdr.
Proof.
intros M(St&Pad&As&Ap&Rs&Rp)Dst Low Fit Table E.
destruct(YaG(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u&Hash&End).
pose proof(Yil _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(YjY(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbP _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&rv&z&Args&_).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(YjY(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(YjY(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(YgT s _ _ V)as(w&Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n&Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[exact H|change(YcO u hdr);apply(YqT s u hdr hdr Table(N.le_refl _))].
- exact(YbU(strlit "bs")_(@YbM F _ 6) (discard "keccak256" header_keccak_args)eq_refl s u None(proj1 M)Hash).
- exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a Above Before;eapply(Ybnh s u(YjY(strlit "pl")64)(YjY(strlit "pl")72)(loc "bh")_ _ dst n a(proj1 M)St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
End QaXQ.
Module QaXR.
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
Import QN QT QU QaB QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSO QC4 QDf Qan QaY Qad QaIw QaSb QaXQ QaSt QcB QcN Qae.
Theorem Ycp1 {F}(s t:state 64 F)base hp n rh bh hdr ret:mapped s ->YMC s YSj YUX ->Yb5 s YcZ YcY YG ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->Ycdd s base n(w2n hp) ->YcO s hdr ->evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->FLOOKUP(locals s)(strlit "h")=Some ret/\YcO t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Table E.
destruct(YaG(discard "compute_requests_hash" header_request_args)header_final_keccak _ _ _ eq_refl E)as(u&Hash&End).
destruct(Ycej s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Table Hash)as(G&Tu).
pose proof(Yil _ _ _ _ Hash)as L.
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite L;exact B).
assert(LayoutU:Yb5 u YcZ YcY YG)by(unfold Yb5;rewrite G;exact Layout).
destruct(Ycp0 u t hdr bh ret(YI _ _ _ _ Hash M)LayoutU Bu Blow Bfit Tu End)as(K&T);rewrite L in K;auto.
Qed.
End QaXR.
Module QaXS.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qlc Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qae Qad.
Import alignment.
Import QaS Qqp Qfd.
Import QiG QaO3 QaM QhZ Qep Qac QhI Qi8 QiJ.
Definition Ycp2(which:bool):=if which then strlit "rh" else strlit "bh".
Definition Ycp3 which(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=Ycp2 which/\ f=strlit "alloc")|_=>false end.
Definition Ycp4 which:=match prefix_target(Ycp3 which) []byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition Ycp5 which:=DecCall(Ycp2 which)One(strlit "alloc")[panLang.Const(n2w 32)](Ycp4 which).
Example digest_steps which:prefix_target(Ycp3 which) []byte_tail=Some(Ycp5 which) /\ prefix_target Ycd8[Ycp2 which] (Ycp4 which)=Some indexed_transactions/\ forallb(YaD(Ycp3 which)writer_family)(functions guestAst)=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Theorem Ycp6 {F} which(s t:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(YgG,s)=(Some(panSem.Return ret),t) ->exists pre last dst,reached YgG s indexed_transactions pre/\ evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(Ycp2 which)dst/\ w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run;destruct(digest_steps which)as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb9Y _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached YgG s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaJ(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Yom YgG s(w2n hdr) (proj1 M)_(Ycp3 which)Closed Marks Pure _ _ entry At ltac:(destruct which;reflexivity)).
- intros q y args Visit Here;pose proof(YaR _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcUr s entry z YgG(Ycp2 which) (Ycp4 which)32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&_&Room&Limit&Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre&last&Next&Slots&End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity.
Qed.
Theorem Ycp7 {F} which(s t pre:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(YgG,s)=(Some(panSem.Return ret),t) ->reached YgG s indexed_transactions pre ->exists dst,Ya pre(Ycp2 which)dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M Hp Cap E Site.
destruct(Ycp6 which s t hdr ret M Hp Cap E)as(p&last&dst&At&Tail&Facts).
assert(U:p=pre)by(eapply(YcdA Ycd8 YcdB(proj1 header_trie_single_site)YgG s p pre indexed_transactions(proj2 header_trie_single_site)(proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End QaXS.
Module QaXT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU QcN Qep Qac Qaj Qi0 QhZ QiU QiG Qja QiJ Qh7 Qai QTP QiT QaSq QaSm QaSt QaXN QaXO QaXP QaXR QaXS QhI QfX QaU QaM.
Theorem Ycp8 input ctxt s0 k en fin hdr ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgG en ->Yn en hdr ->w2n hdr<=w2n Yy ->YcO en hdr ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->exists pre post,reached YgG en indexed_transactions pre/\reached indexed_transactions pre Yyu post/\ ((exists u,reached YgG en after_request_encoding u/\YcO u hdr) \/ ((eval pre(YjY(strlit "pl")40)=Some(ValWord(n2w 0)) /\eval post(YjY(strlit "pl")56)=Some(ValWord(n2w 0))) \/ (YC QG.entry_call start lower/\YB QG.entry_call start lower/\ (forall h,w2n hdr<=w2n h ->Ycf1 start h hdr lower))) ->YcO fin hdr).
Proof.
intros D start Site Ptr Upper Table Run Clock;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YcV5 start en M(Yaa _ _ _ D)Site)as Layout.
destruct(YcV0 en fin ret hdr _ _ Me Ptr Upper Table Layout Run)as(p&z&At&Tail&Key&Row).
pose proof(YcV2 en p(w2n hdr) (proj1 Me)ltac:(exists hdr;split;[exact Ptr|lia])At)as Floor.
destruct(YcVX p z hdr ret(path_mapped _ _ _ _ Me At)Key Upper Row Floor Tail)as(pre&last&size&Next&End&Actual&Small&Credit&T).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To.
destruct(YcdC en fin pre hdr ret Me Ptr Upper Run To)as(dst&Dest&Low&End32).
destruct(YceR en fin pre hdr ret Me Ptr Upper Run To)as(wd&W&WL&WF).
pose proof(reached_trans _ _ _ _ _ _ Site To)as Pre.
pose proof(YaP _ _ _ _ To)as Ct;rewrite Run,End in Ct;cbn[snd]in Ct.
destruct(YceN input ctxt s0 k pre last hdr dst wd ret lower D Pre End Credit T Dest Low End32 W ltac:(lia))as(post&A&B&Wpost&Fpost&Empty&Filled).
pose proof(reached_trans _ _ _ _ _ _ Pre A)as Post.
destruct(Ycf7 input ctxt s0 k post last hdr wd ret D Post Fpost Wpost WL ltac:(pose proof(w2n_lt Yy);lia)B)as(b&lastb&Hit&Phase&Fb&Transfer).
pose proof(reached_trans _ _ _ _ _ _ Post Hit)as Bs.
destruct(YcfA b lastb hdr ret(path_mapped _ _ _ _ M Bs)Fb Phase)as(base&hp&n&u&lastu&HitU&U&SmallN&Reqs&Hp&LowBase&Space&Prefix&_&Keep).
pose proof(reached_trans _ _ _ _ _ _ Bs HitU)as Us.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ A Hit)HitU)as PU.
pose proof(Ycoz pre u(path_mapped _ _ _ _ M Pre)PU)as Slots.
destruct(Ycp7 true en fin pre hdr ret Me Ptr Upper Run To)as(rh&R&RL&RF).
destruct(Ycp7 false en fin pre hdr ret Me Ptr Upper Run To)as(bh&BH&BL&BF).
assert(Ru:Ya u(strlit "rh")rh)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact R).
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact BH).
exists pre,post;split;[exact To|split;[exact A|]];intro Cases.
assert(Tu:YcO u hdr).
{ destruct Cases as[(v&AtV&Tv)|Cases].
- destruct header_hash_spine as(Closed&Spine&_).
assert(Eq:v=u)by(eapply(YcdA Ycox YcdB Closed YgG en v u after_request_encoding Spine(proj1 Me)eq_refl);[exact AtV|exact(reached_trans _ _ _ _ _ _ To PU)]).
subst v;exact Tv.
- apply Keep;destruct Cases as[(X&Y)|(Prior&Saved&Inputs)].
+exact(proj1(Transfer(Empty X))Y).
+pose proof(Filled Prior Saved(fun h L=>Ycf2 start h hdr lower M(Yaa _ _ _ D)L Prior Saved(Inputs h L)))as Tp.
exact(proj2(Transfer Tp)lower ltac:(lia)Prior Saved Inputs). }
destruct(Ycp1 u lastu base hp n rh bh hdr ret(path_mapped _ _ _ _ M Us) (Ycov start u M(Yaa _ _ _ D)Us)(Ycow start u M(Yaa _ _ _ D)Us)Hp(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)RL ltac:(pose proof(w2n_lt Yy);lia)BL ltac:(pose proof(w2n_lt Yy);lia)Prefix Tu U)as(_&Out).
destruct header_hash_spine as(Closed&Spine&_).
pose proof(YX0 Ycox YcdB Closed YgG Spine en u after_request_encoding(proj1 Me) (reached_trans _ _ _ _ _ _ To PU)eq_refl)as Path.
destruct(YsJ _ _ _ _ _ Path _ _ U)as(zf&Same&Data);rewrite Run in Same;injection Same as<-.
unfold Yx in Data;injection Data as Mem G.
apply(YqT lastu fin hdr hdr Out(N.le_refl _));[rewrite G;reflexivity|rewrite(proj2(YI _ _ _ _ Run Me)),(proj2(YI _ _ _ _ U(path_mapped _ _ _ _ M Us)));reflexivity|intros;rewrite Mem;reflexivity].
Qed.
End QaXT.
Module Qi6.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcN Qep Qac QhI Qii QfN Qan QaXM QaXT QaSt.
Theorem Ycp9 input ctxt s0 k en fin hdr si pl arr n ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgG en ->Yn en hdr ->w2n hdr<=w2n Yy ->YcO en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoT en arr hdr n ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->YcO fin hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
destruct(Ycos input ctxt s0 k en fin hdr si pl arr n ret lower D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time)as(b&last&To&Phase&Floor&Tb).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site To)as Bs.
destruct(YcfA b last hdr ret(path_mapped _ _ _ _ M Bs)Floor Phase)as(base&hp&count&u&lastu&Hit&U&Small&Requests&H&Low&Space&Prefix&_&Keep).
destruct(Ycp8 input ctxt s0 k en fin hdr ret lower D Site Hp Cap Table Run Time)as(pre&post&_&_&Out).
apply Out;left;exists u;split;[exact(reached_trans _ _ _ _ _ _ To Hit)|exact(Keep Tb)].
Qed.
End Qi6.
Module Qcw.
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
Import QaM Qwt Qav QbH Qlc Qaq Qce.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qce Qaq QbH Qav Qe3.
Import alignment.
Import QaS Qqp QdD Qfd.
Import Qep Qdc Qlc QhZ.
Theorem Yie {F} p(s t:state 64 F)low ret:code s=Yi ->check_marks[]p=true ->Yg8 p=true ->excludes_site Ynb Yno p=true ->YaJ low(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Marks Pure No Init E.
assert(NoInit:forall q y args,reached p s q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbeE p s low 0).
{ apply(YbeH p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbeA p s lower(YlB low)C(Y33 p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(Ybe7 p s 0(YlB low)C(Y33 p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Logic.I(N.le_0_l _)Init).
Qed.
Corollary YcpA {F}(s t:state 64 F)low ret:code s=Yi ->YaJ low(globals s) ->evaluate(YgG,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof. intros C Floor Run;destruct payload_floor_checks as(_&Marks&Pure&No);exact(Yie _ _ _ _ _ C Marks Pure No Floor Run). Qed.
End Qcw.
Module Qjs.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcN Qg1 Qhp Qep Qbs Qac Qak QeV QhI QaI QiY Qi6 Qcw.
Theorem YcpB input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->exists h hdr ret fin,reached QG.entry_call start Yy7 h/\ let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)in reached QG.entry_call start constructor_tail out/\reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\YaJ(w2n hdr)(globals out) /\ (forall lower,lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcO out hdr).
Proof.
intros D start Root;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycor input ctxt s0 k sys D Root)as(h&hp&si&pl&arr&n&Site&Path&H&Hi&Table&Si&Obj&PlLo&PlHi&Arr&Count&Bound&Ord&Room&V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaR _ _(proj1 header_excludes_system)YgG(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(YgG,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;exists h,hp,rv,last;assert(At:reached QG.entry_call start YgG entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]);assert(S:Ya entry(strlit "si")si)by reflexivity;split;[exact Site|];split;[eapply reached_child;[exact Site|exact Edge]|];split;[exact Tail|split;[exact(YcpA entry last(w2n hp)rv(proj1 Mh)ltac:(exists hp;split;[exact H|lia])E)|]];intros lower Cut Prior Saved;pose proof(Yas _ _ _ _ Tail)as Cl;change(clock sys<=clock last)in Cl;exact(Ycp9 input ctxt s0 k entry last hp si pl arr n rv lower D At H Hi Table S Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved E ltac:(lia))end.
Qed.
End Qjs.
Module QPM.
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
Import QbY QcT QaW Qdk QbW QaI Qa3 Qf0 QaP.
Definition YcpC(p:prog 64):=match p with DecCall k _ f _(Seq panLang.Skip(Seq(panLang.Call _ g _)_))=>bool_decide(k=strlit "tx")&&bool_decide(f=strlit "decode_transaction")&&bool_decide(g=strlit "process_transaction")|_=>false end.
Definition YcpD(p:prog 64):=match p with While _ b=>YcpC b|_=>false end.
Example transaction_loop_origins:Yq5 YcpC Yeb/\ YBi YcpD(YjT YcpD)Ymx/\ Ye1(YjT YcpD)QG.entry_call=[Seq Yeb Yfs;Yeb].
Proof. vm_compute;repeat split;reflexivity. Qed.
Inductive earlier_transactions {F}:state 64 F ->state 64 F ->nat ->Prop:= |YcpE s:earlier_transactions s s O|next_transaction initial prior s j:earlier_transactions initial prior j ->Yam tx_guard prior=true ->evaluate(YdC,dec_clock prior)=(None,s) ->earlier_transactions initial s(S j).
Theorem YcpF {F}(start s:state 64 F):mapped start ->reached QG.entry_call start Yeb s ->exists initial j,reached QG.entry_call start(Seq Yeb Yfs)initial/\earlier_transactions initial s j.
Proof.
intros M Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct transaction_loop_origins as(_& (Decl&Parents) &Listed).
destruct(Ygm YcpD(YjT YcpD)Ymx Decl Parents QG.entry_call start s Yeb(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Listed in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity).
subst s;exists before,O;split;[exact At|constructor].
- inversion Edge;subst.
assert(Eval:evaluate(YdC,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YaiB _ _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Eval)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(Yas _ _ _ _ At)as Cap.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as(initial&j&First&Prior).
exists initial,(S j);split;[exact First|eapply next_transaction;[exact Prior| |exact Eval]].
unfold Yam;match goal with G:eval before tx_guard=Some _|- _=>rewrite G end.
apply Bool.andb_true_iff;split;apply Bool.negb_true_iff;[unfold bool_decide;destruct(decide _);congruence|apply N.eqb_neq;assumption].
Qed.
End QPM.
Module QEX.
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
Import QbY QlY QaX QbN.
Definition YcpG(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "process_transaction")|_=>false end.
Example iteration_dispatch_route:unique_route[binding_tail;seq_second;seq_first]YcpG YdC YHy.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcpH {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YHy u ->exists iter ls rv last,reached QG.entry_call start YdC iter/\reached YdC iter YHy u/\ QJ.entry_call iter(strlit "decode_transaction")decode_args Yln ls One/\ evaluate(Yln,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\ globals u=globals last/\memory u=memory last/\memaddrs u=memaddrs last/\ FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(YeX _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)as(iter&At&p&cont& [= <-] &Bind&q&mid& [= <-] &Sk&q2&z& [= <-] &Left&_& <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as<-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Ymq[seq_second;seq_first]YcpG _ _ _ _ _ YHy iter cont iteration_dispatch_route(proj1 Mi)Bind)as(pc&ls&rt&rv&last&Enter&Eval& ->).
destruct Enter as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yln,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QEX.
Module QaXU.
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
Import ProtectedGlobal.
Import QaM Qar Qwt Qav QG Qlc QiZ QCF Quj QAR Qf7.
Import FrameIterationWork Qa3.
Import QCl Qcc Qcy Qb6 Qak.
Definition YcpI(p:prog 64):=match p with Seq(panLang.Call _ f[])_=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example tx_init_external:forallb(YaD YcpI Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example tx_init_after_entry:forallb(YaD YcpI Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcpJ {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start Yae u ->YZ u.
Proof.
intros M B Saved Site;destruct(Yfa _ M B(Yfb _(proj1 M)Saved))as(Standalone&Pairs).
refine(Yld YcpI start u Yae 0 tx_init_external tx_init_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QaXU.
Module QP4.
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
Import Qaq QcT Qav QbY Qdk Qda.
Definition Yw7(p:prog 64):=match p with Seq(panLang.Call _ f[])(Seq(Assign Global k _)_)=>bool_decide(f=strlit "state_fresh_tx") &&bool_decide(k=strlit "bal_index")|_=>false end.
Definition YcpK(f:mlstring):=bool_decide(f=strlit "process_transaction").
Definition YcpL(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>YcpK f&&negb(bool_decide(p=YHy))|_=>false end.
Example process_entry_origins:forallb(Yrq Yw7 YcpK)(functions guestAst)=true/\ forallb(YaD(Yiw Yw7 Ymx)(fun _=>true))(functions guestAst)=true/\ forallb(YaD YcpL(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;try reflexivity;match goal with|-context[?d(?left= ?right)] =>let P:=constr:(left=right)in destruct(d P);[reflexivity|congruence]end. Qed.
Lemma YcpM p args:YJ p(strlit "process_transaction")args ->YcpL p=false ->p=YHy/\args=[loc "tx";loc "i"].
Proof.
destruct p;cbn[YJ];try contradiction;intros[-> <-]Check;unfold YcpL,YcpK in Check;change(bool_decide(strlit "process_transaction"=strlit "process_transaction"))with true in Check;rewrite Bool.andb_true_l in Check;apply Bool.negb_false_iff in Check;apply bool_decide_spec in Check;first[discriminate Check|split;[exact Check|injection Check;auto]].
Qed.
Theorem YcpN {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yae en ->exists u,reached QG.entry_call start YHy u/\child_run YHy u Yae en/\ globals en=globals u/\memory en=memory u/\memaddrs en=memaddrs u/\ FLOOKUP(locals en)(strlit "index")=FLOOKUP(locals u)(strlit "i").
Proof.
intros M Site;destruct process_entry_origins as(Decl&Parents&Calls).
destruct(Ygm Yw7 Ymx YcpK Decl Parents QG.entry_call start en Yae(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaR YcpL(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(YcpM p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[exact Edge|repeat split;try reflexivity]].
cbn[extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals u)(strlit "tx"))as[tx|]in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "i"))as[idx|]eqn:Ix in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yae,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
cbn[set_locals locals];rewrite Ix;reflexivity.
Qed.
End QP4.
Module QII.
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
Import QbY Qdo QcQ QU QaP QT Qda.
Open Scope N_scope.
Lemma YcpO {F} (s:state 64 F)i n:Ya s(strlit "i")i ->Ya s(strlit "ntx")n ->eval s tx_guard=Some(ValWord(if Z.ltb(Zs i) (Zs n)then n2w 1 else n2w 0)).
Proof.
intros I Ntx;unfold tx_guard,loc;cbn[eval];rewrite I,Ntx;cbn[word_cmp ValWord];rewrite word_lt_Zs;destruct(Z.ltb _ _);reflexivity.
Qed.
Theorem YcpP {F} (s t:state 64 F)ds js i n:block_transactions s t ds js ->Ya s(strlit "i")i ->Ya s(strlit "ntx")n ->N.of_nat(List.length ds)=YeS n-YeS i.
Proof.
intro Trace;revert i;induction Trace;intros i I Ntx;pose proof(YcpO _ _ _ I Ntx)as G;pose proof(signed_index_Z i);pose proof(signed_index_Z n).
- rewrite G in H;destruct(Z.ltb_spec(Zs i) (Zs n));[discriminate H|cbn;lia].
- unfold Yam in H;rewrite G in H;destruct(Z.ltb_spec(Zs i) (Zs n));[|discriminate H].
pose proof(YhI(strlit "i")YdC 1 eq_refl(dec_clock s)i I)as A.
pose proof(YhI(strlit "ntx")YdC 0 eq_refl(dec_clock s)n Ntx)as B.
rewrite H0 in A,B;rewrite(proj1 WORD_ADD_0)in B.
specialize(IHTrace _ A B).
assert(Cap:YeS n<dimword 64)by(apply N.mod_lt;discriminate).
rewrite(YO9 i 1(YeS n))in IHTrace by lia.
cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition YI0(n:word 64) := (n*n2w 16+n2w 16)%w.
  End QII.
Module QnG.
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
Import QII QbY Qdh QaM QJ QiF QT QU QN Qda.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Definition YcpQ:exp 64:=Op Add[Panop Mul[loc "ntx";Const(n2w 16)];Const(n2w 16)].
Definition Yj8:=match find_binding(strlit "rcs")Yjs with|Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition YuL:=DecCall(strlit "rcs")One(strlit "alloc") [YcpQ]Yj8.
Definition YcpR:=Store(Op Add[Var Global(strlit "bo");Const(n2w 24)]) (loc "txs").
Definition YvV key(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=key)|_=>false end.
Definition index_site:=Dec(strlit "i")One(Const(n2w 0)) (Seq Yeb Yfs).
Lemma YcpS {F} (s:state 64 F)vs:extra.OPT_MMAP(eval s) [YcpQ]=Some vs ->exists n,Ya s(strlit "ntx")n/\ vs=[ValWord(YI0 n)].
Proof.
cbn[extra.OPT_MMAP YcpQ eval loc];destruct(FLOOKUP(locals s) (strlit "ntx"))as[[[w]|fs|nm fs]|]eqn:L;try discriminate.
intros[= <-];exists w;split;[exact L|].
change([ValWord((w*n2w 16)+(n2w 16+n2w 0))%w]=[ValWord(YI0 w)]).
unfold YI0;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
End QnG.
Module QnE.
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
Import QPM QEX QP4 QbY Qbb QnG QaX QbW Qdo QaP QlY QY.
Open Scope N_scope.
Definition Yk8(p:prog 64):=match p with Seq loop _=>YcpD loop|_=>false end.
Example txn_zero_origin:Yq5 Yk8 index_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcpT {F}(start s:state 64 F):mapped start ->reached QG.entry_call start(Seq Yeb Yfs)s ->Ya s(strlit "i")(n2w 0).
Proof.
intros M At;destruct(YkM _ _ _ _ _ txn_zero_origin(proj1 M)At eq_refl)as(x&_&Edge).
unfold index_site in Edge;inversion Edge;subst.
match goal with C:eval _(Const _) =Some _|- _=>injection C as<- end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YcpU {F}(s t:state 64 F)j:earlier_transactions s t j ->Ya s(strlit "i")(n2w 0) ->Ya t(strlit "i")(n2w(N.of_nat j)).
Proof.
intro P;induction P;intro I;[exact I|].
pose proof(YhI(strlit "i")YdC 1 eq_refl(dec_clock prior)(n2w(N.of_nat j)) (IHP I))as A.
rewrite H0,word_add_n2w in A;rewrite Nat2N.inj_succ;replace(N.succ(N.of_nat j))with(N.of_nat j+1)by lia;exact A.
Qed.
Lemma YcpV {F}(s t:state 64 F)j:earlier_transactions s t j ->memaddrs s=ordinaryDomain ->memaddrs t=ordinaryDomain/\N.of_nat j+YaiD t<=YaiD s.
Proof.
intro P;induction P;intro D;[split;[exact D|lia]|].
destruct(IHP D)as(Dp&Bound);pose proof(YaiE prior s Dp H0)as Step.
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ H0))Dp)|rewrite Nat2N.inj_succ;lia].
Qed.
Lemma Y1U {F}(s t:state 64 F)j:earlier_transactions s t j ->reached Yeb s Yeb t.
Proof.
intro P;induction P as[st|initial prior finish j Past IH H H0];[apply reached_root|].
unfold Yam in H;destruct(eval prior tx_guard)as[[[w]| | ]|]eqn:E;try discriminate H.
apply andb_true_iff in H as(Nz&Tick);apply negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(W:w<>n2w 0)by(intro Eq;subst;discriminate Nz).
eapply reached_child;[exact IH|eapply while_next_run;[exact E|exact W|exact Tick|exact H0|now left]].
Qed.
Theorem YJp {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yae en ->exists initial head j ls rv last,reached QG.entry_call start(Seq Yeb Yfs)initial/\reached(Seq Yeb Yfs)initial Yae en/\earlier_transactions initial head j/\ Yam tx_guard head=true/\ Ya en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=YaiF/\ QJ.entry_call(dec_clock head)(strlit "decode_transaction")decode_args Yln ls One/\ evaluate(Yln,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\ globals en=globals last/\memory en=memory last/\memaddrs en=memaddrs last.
Proof.
intros M Site;destruct(YcpN start en M Site)as(u&Dispatch&CallEdge&G&Mem&Dom&Index).
destruct(YcpH start u M Dispatch)as(iter&ls&rv&last&At&DispatchPath&Call&Run&G2&Mem2&Dom2&I).
destruct(YkM _ _ _ _ _(proj1 transaction_loop_origins) (proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcpF start head M Loop)as(initial&j&Init&Earlier).
pose proof(YcpU _ _ _ Earlier(YcpT _ _ M Init))as Ordinal.
destruct(YcpV _ _ _ Earlier(proj2(path_mapped _ _ _ _ M Init)))as(_&Rank).
exists initial,head,j,ls,rv,last;split;[exact Init|split;[|split;[exact Earlier|]]].
{ eapply reached_child;[|exact CallEdge]. eapply reached_trans;[|exact DispatchPath].
eapply reached_child;[|exact Edge]. eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(Y1U _ _ _ Earlier)]. }
assert(Guard:Yam tx_guard head=true).
{ unfold Yam;match goal with E:eval head tx_guard=Some _|- _=>rewrite E end.
apply Bool.andb_true_iff;split;apply Bool.negb_true_iff;[unfold bool_decide;destruct(decide _);congruence|apply N.eqb_neq;assumption]. }
split;[exact Guard|split;[unfold Ya;rewrite Index,I;exact Ordinal|split;[pose proof(YaiG initial);lia|]]].
repeat split;try assumption;congruence.
Qed.
Theorem YcpW {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yae en ->exists initial head j ls rv last,reached QG.entry_call start(Seq Yeb Yfs)initial/\earlier_transactions initial head j/\ Yam tx_guard head=true/\ Ya en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=YaiF/\ QJ.entry_call(dec_clock head)(strlit "decode_transaction")decode_args Yln ls One/\ evaluate(Yln,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\ globals en=globals last/\memory en=memory last/\memaddrs en=memaddrs last.
Proof.
intros M R;destruct(YJp start en M R)as(initial&head&j&ls&rv&last&At&_&Fields).
exists initial,head,j,ls,rv,last;exact(conj At Fields).
Qed.
End QnE.
Module QaXV.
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
Import QPM QbY Qbb QnG QaX Qdo QaP QII.
Open Scope N_scope.
Import QnE Qdy QbN.
Definition YcpX:=spine_route Yk8 YuL.
Example array_loop_path:unique_route YcpX Yk8 YuL(Seq Yeb Yfs) /\slot_route(strlit "ntx")YcpX YuL=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcpY {F}(s t:state 64 F)j n:earlier_transactions s t j ->Ya s(strlit "ntx")n ->Ya t(strlit "ntx")n.
Proof.
intro P;induction P;intro Ntx;[exact Ntx|].
pose proof(YhI(strlit "ntx")YdC 0 eq_refl(dec_clock prior)n(IHP Ntx))as Next.
rewrite H0,(proj1 WORD_ADD_0)in Next;exact Next.
Qed.
Lemma YcpZ {F}(start init head:state 64 F)j n:mapped start ->reached QG.entry_call start(Seq Yeb Yfs)init ->earlier_transactions init head j ->Ya init(strlit "ntx")n ->Yam tx_guard head=true ->N.of_nat j<w2n n.
Proof.
intros M At Prefix Ntx Guard.
destruct(YcpV _ _ _ Prefix(proj2(path_mapped _ _ _ _ M At)))as(_&Rank);pose proof(YaiG init)as Cap;rewrite transaction_capacity_value in Cap.
pose proof(YcpO head _ _(YcpU _ _ _ Prefix(YcpT _ _ M At)) (YcpY _ _ _ _ Prefix Ntx))as G.
unfold Yam in Guard;rewrite G in Guard;destruct(Z.ltb_spec(Zs(n2w(N.of_nat j):word 64))(Zs n))as[L|L];[|discriminate Guard].
unfold Zs in L;rewrite w2n_n2w,N.mod_small in L by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808 in L;change(dimword 64)with 18446744073709551616 in L.
assert(Small:(9223372036854775808<=?N.of_nat j)=false)by(apply N.leb_gt;lia).
rewrite Small in L;destruct(9223372036854775808<=?w2n n)in L;lia.
Qed.
Theorem Ycpa {F}(start init:state 64 F):mapped start ->reached QG.entry_call start(Seq Yeb Yfs)init ->exists pub,reached QG.entry_call start YuL pub/\ follows_route YcpX YuL pub(Seq Yeb Yfs)init/\ FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals pub)(strlit "ntx").
Proof.
intros M At;destruct array_loop_path as(Route&Slot).
destruct(YeX _ _ _ _ start init Route(proj1 M)At)as(pub&Site&Steps).
exists pub;split;[exact Site|split;[exact Steps|exact(YnB _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Site))Steps)]].
Qed.
End QaXV.
Module QaXW.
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
Import Qiw Qar QT QN QQ QaA QUi QJ QaM QbY.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qb9 Qad QmJ.
Import lemmas.
Lemma allocated_block_frontier {F} (s t:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(Yup,s)=(None,t) ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\ YaH t(Yac hp(n2w 88))fp sp/\YbD(Yac hp(n2w 88))fp sp/\ w2n hp+88<=w2n(Yac hp(n2w 88)).
Proof.
intros M P O E;unfold Yup in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
rewrite(proj1 M)in E;cbn[option.OPTION_BIND]in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
destruct(YAE _ _ _ _(dec_clock s)z hp fp sp _(proj1 M)P O L B)as(-> &Room&Ptr&Ok&_).
split;[cbn[set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exact(YbDr(set_locals(locals s)z) (strlit "bo") (ValWord hp)_ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ptr).
- split;[exact Ok|exact Room].
Qed.
Lemma Ycpb {F} (s t:state 64 F)bo:code s=Yi ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->aligned 3 bo ->w2n bo+88<=dimword 64 ->evaluate(Yq9,s)=(None,t) ->globals t=globals s.
Proof.
intros C Ptr A Room E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
exact(proj1(Y9D s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity)eq_refl C Look A Room Body)).
Qed.
Import QaP Qf0.
Import Parameters SourceSemantics.
End QaXW.
Module QQw.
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
Import QaO.
Import asm.
Import Qam QaK Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar Qwt Qav QG Qlc QiZ QCF Quj QAR Qf7.
Import FrameIterationWork Qa3.
Import QCl Qcc Qcy Qb6 Qae Qb9 QnG QbY QaXW Qac QaX QbN QII QaK QaO QU Qam Qa4 QZ Qda Qiw.
Definition Ycpc(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "rcs")&&bool_decide(f=strlit "alloc")|_=>false end.
Definition allocation_route:=[seq_second;seq_second;binding_tail;seq_second].
Example block_array_path:unique_route allocation_route Ycpc Yaq YuL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example output_observer_external:forallb(YaD YiI Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_observer_init:forallb(YaD YiI Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycpd {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start YuL u ->exists bo array n top,(exists init,reached QG.entry_call start Yaq init/\Yn init bo) /\Ya u(strlit "txs")array/\Ya u(strlit "ntx")n/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ memaddrs u(bo+n2w 24)%w/\Yl u bo 24=panSem.Word array/\ w2n bo+88<=w2n array/\w2n array+w2n(YI0 n)<=w2n top/\Yn u top/\w2n top<=w2n Yy.
Proof.
intros M B Saved Site.
destruct(YeX _ _ _ _ start u block_array_path(proj1 M)Site)as(s&Begin&q&a& [= <-] &Ea&q2&b& [= <-] &Eb&q3&c& [= <-] &Ec&q4&d& [= <-] &Ed&_& <-).
destruct(Yfa _ M B(Yfb _(proj1 M)Saved))as(Stand&Pair).
assert(Arenas:YZ s).
{ refine(Yld YiI start s Yaq 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B Stand Pair eq_refl Begin(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo&fp&sp&P&O);pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(Yup,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(Yq9,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo&Pa&Oa&Gap).
assert(G:globals b=globals a)by(apply(Ycpb a b bo(proj1(YI _ _ _ _ Alloc Ms))Bo);[exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))|pose proof(w2n_lt(Yac bo(n2w 88)));lia|exact Clear]).
set(array:=Yac bo(n2w 88))in*.
assert(Pb:YaH b array fp sp)by(unfold YaH;rewrite G;exact Pa).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Clear(YI _ _ _ _ Alloc Ms))).
destruct(Ymq[seq_second]Ycpc _ _ _ _ _ YuL b c(proj2(proj2 block_array_path)) (proj1 Mb)Ec)as(pc&ls&rt&val&mid& (vs&Args&L&_) &Run& ->).
destruct(YcpS b vs Args)as(n&Ntx& ->);set(top:=Yac array(YI0 n)).
rewrite(proj1 Mb)in L;destruct(YAE _ _ _ _(dec_clock b)mid array fp sp val(proj1 Mb)Pb Oa L Run)as(-> &Space&Pm&Om&Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Qa4.YbM(strlit "bo")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);change(globals(set_locals ls(dec_clock b)))with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid))in*.
assert(Wrote:evaluate(YcpR,bound)=(None,d))by(inversion Ed;subst;assumption).
assert(V:Ya bound(strlit "txs")array)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbT bound d _(loc "txs")_ array(YdQ bound _ _ 24 Gb)V Wrote)as(D&Value&_).
destruct(Ybr _ _ _ _ Wrote)as(Ld&Gd).
exists bo,array,n,top;split;[exists s;exact(conj Begin(proj1 P))|];split;[unfold Ya;rewrite Ld;exact V|];split;[unfold Ya;rewrite Ld;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ntx|].
split;[rewrite Gd;exact Gb|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Wrote));exact D|split;[exact Value|split;[exact Gap|split;[exact Space|split;[unfold Yn;rewrite Gd;exact(proj1 Pm)|exact(proj1(proj2 Om))]]]]]].
Qed.
End QQw.
Module QiC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad QN QT QQ QJ QaA Qar QmJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ Qaa Qad QaX.
Import extra.
Import option.
Import asm.
Import QaB Qiw QUi QdV QaGT Qbl QaO QaZ.
Lemma Ycpe {F} (s t:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(YavG,s)=(None,t) ->FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\ YaH t(Yac hp(n2w 120))fp sp/\YbD(Yac hp(n2w 120))fp sp/\ w2n hp+120<=w2n(Yac hp(n2w 120)) /\memory t=memory s.
Proof.
intros M P O E;unfold YavG in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
rewrite(proj1 M)in E;cbn[option.OPTION_BIND]in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
destruct(YAE _ _ _ _(dec_clock s)z hp fp sp _(proj1 M)P O L B)as(-> &Room&Ptr&Ok&Mem).
split;[cbn[set_kvar set_global set_globals set_locals globals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exact(YbDr(set_locals(locals s)z) (strlit "be") (ValWord hp)_ _ _ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ptr).
- split;[exact Ok|split;[exact Room|exact Mem]].
Qed.
Definition environment_stores:=match YavF with Seq _ q=>q|_=>panLang.Skip end.
Definition Ycpf:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[Var Global(strlit "be");panLang.Const(n2w 120)].
Definition Ycpg(p:prog 64):=forall F(s t:state 64 F)be,mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->evaluate(p,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n be ->memory t a=memory s a.
Lemma Ycph off e:off<120 ->Ycpg(panLang.Store(be_address off)e).
Proof. intros K F s t be M B Fit Run;split;[exact(proj2(Ybr _ _ _ _ Run))|].
intros a Low;apply(YtE s t(be_address off)e(be+n2w off)%w(w2n be)M(YbyC s be off B));[rewrite Yq by lia;lia|exact Run|lia]. Qed.
Lemma Ycpi p q:Ycpg p ->Ycpg q ->Ycpg(Seq p q).
Proof. intros P Q F s t be M B Fit Run;destruct(Ya5 _ _ _ _ Run)as(u&X&Y).
destruct(P F s u be M B Fit X)as(G&W);destruct(Q F u t be(YI _ _ _ _ X M)ltac:(rewrite G;exact B)Fit Y)as(G' &W').
split;[congruence|intros a Low;rewrite W',W by exact Low;reflexivity]. Qed.
Definition Ycpj:=before_mark(Ylo "execute_block")environment_stores.
Lemma Ycpk:Ycpg Ycpj.
Proof. repeat first[apply Ycpi|apply Ycph;lia|solve[intros F s t be M B Fit E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;auto]]. Qed.
Theorem Ycpl {F}(s t:state 64 F)be fp sp:mapped s ->YaH s be fp sp ->YbD be fp sp ->evaluate(before_mark(Ylo "execute_block")Ypi,s)=(None,t) ->forall a,w2n a+8<=w2n be ->memory t a=memory s a.
Proof.
intros M P O Run a Low.
change(evaluate(Seq panLang.Skip(Seq YavG(Seq Ycpf Ycpj)),s)=(None,t))in Run.
destruct(Ya5 _ _ _ _ Run)as(i&S&R);rewrite evaluate_eqn in S;injection S as<-.
destruct(Ya5 _ _ _ _ R)as(b&Alloc&Rest).
destruct(Ya5 _ _ _ _ Rest)as(c&Clear&Writes).
destruct(Ycpe s b be fp sp M P O Alloc)as(B&_&_&Fit&Mem).
assert(Mb:=YI _ _ _ _ Alloc M).
destruct(YbP _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&sh&val&mid&Args&Look&Body&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y9D b mid 120 be pc ls sh val ltac:(vm_compute;reflexivity)eq_refl(proj1 Mb)Look(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yac be(n2w 120)));lia)Body)as(G&W).
destruct(Ycpk F(set_locals(locals b)mid)t be(YI _ _ _ _ Clear Mb)ltac:(change(FLOOKUP(globals mid)(strlit "be")=Some(ValWord be));rewrite G;exact B)ltac:(pose proof(w2n_lt(Yac be(n2w 120)));lia)Writes)as(_&Win).
rewrite Win by exact Low;change(memory mid a=memory s a);rewrite W,Mem;[reflexivity|left;lia].
Qed.
End QiC.
Module QaXX.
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
Import Qaq QcT Qav QbY Qdk Qda QaB QQw QaX.
Definition Ycpm:=YLk[declaration_tail;declaration_tail](YLk allocation_route Ycpc).
Definition Ycpn(f:mlstring):=bool_decide(f=strlit "execute_block").
Definition Ycpo(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>Ycpn f&&negb(bool_decide(p=YpB))|_=>false end.
Example execute_entry_origins:forallb(Yrq Ycpm Ycpn)(functions guestAst)=true/\ forallb(YaD(Yiw Ycpm Ymx)(fun _=>true))(functions guestAst)=true/\ forallb(YaD Ycpo(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;try reflexivity;match goal with|-context[?d(?left= ?right)] =>let P:=constr:(left=right)in destruct(d P);[reflexivity|congruence]end. Qed.
Lemma Ycpp p args:YJ p(strlit "execute_block")args ->Ycpo p=false ->p=YpB/\args=[loc "si";loc "hdr"].
Proof.
destruct p;cbn[YJ];try contradiction;intros[-> <-]Check;unfold Ycpo,Ycpn in Check;change(bool_decide(strlit "execute_block"=strlit "execute_block"))with true in Check;rewrite Bool.andb_true_l in Check;apply Bool.negb_false_iff in Check;apply bool_decide_spec in Check;first[discriminate Check|split;[exact Check|injection Check;auto]].
Qed.
End QaXX.
Module QaXY.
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
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QbN QQw QaQ QaX Qb9.
Example count_read_path:unique_route[declaration_tail;declaration_tail] (YLk allocation_route Ycpc)Yjs Yaq/\ slot_route(strlit "ntx")[seq_second;binding_tail;seq_second](Seq Yq9 Ytm)=true.
Proof. split.
- vm_compute;repeat split;reflexivity.
- reflexivity.
Qed.
End QaXY.
Module Qiz.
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
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import Qdy QbN QaQ QaX QaB QeT.
Definition Ycpq(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Definition YAn:=Seq YpB YavI.
Definition Ycpr:=spine_route(Ylo "execute_block")Ypi.
Definition Y6W:=spine_route(Ylo "execute_block")YavF.
Example execute_from_setup:unique_route[seq_first]Ycpq YAn YpB/\ unique_route Ycpr(Ylo "execute_block")Ypi YAn/\ spine_check Ycpr(Ylo "execute_block")(Ylo "execute_block")Ypi=true/\ slot_route(strlit "si")Y6W YavF=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qiz.
Module QaXZ.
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
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ QaX.
Lemma Ycps {F}(start head:state 64 F):reached QG.entry_call start Yeb head ->Yam tx_guard head=true ->reached QG.entry_call start YdC(dec_clock head) /\ forall u,evaluate(YdC,dec_clock head)=(None,u) ->reached QG.entry_call start Yeb u.
Proof.
intros Site G;unfold Yam in G;destruct(eval head tx_guard)as[[[w]| | ]|]eqn:E;try discriminate G.
apply Bool.andb_true_iff in G as(Nz&Tick);apply Bool.negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(W:w<>n2w 0)by(intro Eq;subst;discriminate Nz).
split;[eapply reached_child;[exact Site|eapply while_body_run;eassumption]|intros u Run;eapply reached_child;[exact Site|eapply while_next_run;[exact E|exact W|exact Tick|exact Run|now left]]].
Qed.
End QaXZ.
Module QOO.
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
Import ProtectedGlobal.
Import QaM Qar Qwt Qav QG Qlc QiZ QCF Quj QAR Qf7.
Import FrameIterationWork Qa3.
Import QCl Qcc Qcy Qb6 QlY.
Definition Ycpt(p:prog 64):=match p with Dec k _ _(Dec r _ _ _) =>bool_decide(k=strlit "tx") &&bool_decide(r=strlit "rc")|_=>false end.
Example decoder_entry_external:forallb(YaD Ycpt Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_entry_after_entry:forallb(YaD Ycpt Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decoder_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start Yln u ->YZ u.
Proof.
intros M B Saved Site;destruct(Yfa _ M B(Yfb _(proj1 M)Saved))as(Standalone&Pairs).
refine(Yld Ycpt start u Yln 0 decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QOO.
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
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QaC Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX Q6Q Q1G QaQ.
Lemma Ycpu(tx a:word 64)d:w2n tx+400<=dimword 64 ->w2n a+8<=w2n tx ->d<400 ->a<>(tx+n2w d)%w.
Proof. intros Fit Low Small Eq;subst a;rewrite Yq in Low by lia;lia. Qed.
Lemma Ycpv {F} (s t:state 64 F)tx hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->evaluate(YbCi,s)=(None,t) ->forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Low.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbBc,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YbCQ(set_locals ls(dec_clock s))mid _ hp fp sp M P O Call)as(Frame&p&n&ws& -> &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCm _ _ _ _ _ Tb Pair Body)as(_&_&_&Clean).
change(memory last a=memory s a);rewrite(Clean a);try(apply Ycpu;[pose proof(w2n_lt hp);lia|exact Low|lia]).
apply(Frame(Yjx a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
End QaXa.
Module QaXb.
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
Import QeM Qiv Qa1 QU QaM Qak Qda QJ.
Local Opaque evaluate Yi.
Import QaC QbC QaZ QQ Qaj QhC.
Import Parameters SourceSemantics.
Import QjB QVa Qad Qax Q7j QWx Qa7 QgI Qiw Qf0 Qar QaA Q5z Q0t QtU QbX.
Import Qa3A Qeu Qix Qr7 Qbe QhC ProtectedGlobal QaN QU Qdo.
Definition blob_row:=YadR guestFn_decode_blob_hashes.
Definition Ycpw:exp 64:=RField 1(loc "lst").
Definition Ycpx:=While(Cmp asm.Lower(loc "i")Ycpw)blob_row.
Lemma Ycpy {F} (s t:state 64 F)buf i a:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "i")i ->w2n buf+32*w2n i+32<=dimword 64 ->w2n a+8<=w2n buf ->evaluate(blob_row,s)=(None,t) ->globals t=globals s/\memory t a=memory s a.
Proof.
intros C Buf Idx Room Below E;destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Body& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YadN L)as ->.
pose proof(YbBr(set_locals ls(dec_clock s))_ _ C Call)as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya5 _ _ _ _ Body)as(u&Copy&Advance);destruct(Yc5 _ _ _ _ Advance)as(x&_& ->).
assert(B:Ya start(strlit "buf")buf)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(I:Ya start(strlit "i")i)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Idx).
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
assert(Addr:w2n(Yg1 buf i 32)=w2n buf+32*w2n i).
{ unfold Yg1,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32;rewrite(N.mod_small(w2n i*32))by lia;rewrite N.mod_small by lia;lia. }
pose proof(Qix.copy_call_range start u(indexed_address(strlit "buf")(strlit "i")32) (loc "h") (Const(n2w 32)) (Yg1 buf i 32)32 Cs(Yvy _ _ _ _ _ _ B I)eq_refl ltac:(vm_compute;reflexivity)ltac:(rewrite Addr;lia)Copy)as[_ Clean].
lazymatch type of Copy with evaluate(?pr,_)=_=>pose proof(Ql3.globals_check_sound _ YC2 pr eq_refl start u _ Cs Copy)as G end.
split;[exact(eq_trans G(f_equal snd Data))|exact(eq_trans(Clean a ltac:(left;rewrite Addr;lia)) (f_equal(fun mg=>fst mg a)Data))].
Qed.
Lemma Ycpz {F} (s t:state 64 F)buf i count a:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "i")i ->eval s Ycpw=Some(ValWord count) ->w2n buf+32*w2n count<=dimword 64 ->w2n a+8<=w2n buf ->evaluate(Ycpx,s)=(None,t) ->globals t=globals s/\ memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->C Buf I Count Room Below E;unfold Ycpx in E;rewrite evaluate_eqn in E;cbn[evaluate_body loc eval]in E;rewrite I in E;fold(eval s Ycpw)in E;rewrite Count in E.
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n count))as[Lt|Ge];[|injection E as<-;auto].
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(blob_row,dec_clock s))as[[res|]u]eqn:Step.
{ pose proof(Ys8 blob_row eq_refl _ _ _ Step)as Flow;destruct res;contradiction||discriminate E. }
destruct(Ycpy(dec_clock s)u buf i a C Buf I ltac:(lia)Below Step)as[G Mem].
pose proof(YhI(strlit "i")blob_row 1 eq_refl(dec_clock s)i I)as Next;rewrite Step in Next.
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite(QaN.Ybg(strlit "buf")blob_row eq_refl _ _ _ Step Logic.I);exact Buf).
assert(Cu:eval u Ycpw=Some(ValWord count)).
{ change(eval(dec_clock s)Ycpw=Some(ValWord count))in Count;cbn[Ycpw loc eval]in Count|-*.
rewrite(QaN.Ybg(strlit "lst")blob_row eq_refl _ _ _ Step Logic.I);exact Count. }
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock set_clock dec_clock]in Used.
destruct(IH(clock u)ltac:(lia)u t _ eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Bu Next Cu Room Below E)as[G' Mem'].
exact(conj(eq_trans G' G)(eq_trans Mem' Mem)).
Qed.
Definition Ycq0:prog 64:=panLang.Return(panLang.RStruct[loc "buf";Ycpw]).
Theorem Ycq1 {F} (s t:state 64 F)ret hp fp sp a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->w2n a+8<=w2n hp ->evaluate(Yh guestFn_decode_blob_hashes,s)=(Some(panSem.Return ret),t) ->exists p count next,ret=panSem.RStruct[ValWord p;ValWord count] /\w2n hp<=w2n p/\ w2n p+32*w2n count<=w2n next/\YaH t next fp sp/\YbD next fp sp/\memory t a=memory s a.
Proof.
intros M P0 O0 Low E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&slices&mid&last&A&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi YbBY=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YbBo(set_locals ls(dec_clock s))mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord& (_&_&SlicesLow) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc' &ls' &sh&array&allocated&last' &Args&Look&Alloc&Tail& ->).
change(OPT_MMAP(eval bound)[Panop Mul[Ycpw;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;destruct(eval bound Ycpw)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as<-.
assert(Eq:eval bound Ycpw=Some(ValWord n))by(unfold bound,Ycpw,loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as<-.
rewrite C in Look;set(p:=Yac hp(n2w(w2n count*16)))in*.
destruct(YAE _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> &Room&Ptr&Ok&AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_& [= <-] &B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq Ycpx Ycq0,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@YaMa F(fun _=>False)Ycpx)by(intros st fin val Q;exact(Ys8 Ycpx eq_refl _ _ _ Q)).
destruct(YdO Ycpx Ycq0 entry end_ ret No B)as(finish&Loop&Done).
assert(P:Ya entry(strlit "buf")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MapB:mapped bound)by exact(YI _(set_locals ls(dec_clock s))_ _ Call M).
assert(Map:mapped entry)by exact(YI _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry Ycpw=Some(ValWord count))by(unfold Ycpw,loc in*;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
assert(Pf:Ya finish(strlit "buf")p)by(unfold Ya;rewrite(QaN.Ybg(strlit "buf")Ycpx eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish Ycpw=Some(ValWord count)).
{ unfold Ycpw,loc in*;cbn[eval]in Cnt|- *;rewrite(QaN.Ybg(strlit "lst")Ycpx eq_refl _ _ _ Loop Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
pose proof(Yvs _ _ _ _ Done)as V;cbn[Ycq0 eval OPT_MMAP loc]in V;fold(eval finish Ycpw)in V;rewrite Pf,Nf in V;injection V as<-.
assert(Size:w2n(count*n2w 32)%w=w2n count*32).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*32<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room.
pose proof(w2n_lt(Yac p(count*n2w 32)%w))as Max.
destruct(Ycpz entry finish p(n2w 0)count a(proj1 Map)P I Ne ltac:(lia)ltac:(lia)Loop)as(G&Stable).
assert(Mem:Yx end_=Yx finish).
{ rewrite evaluate_eqn in Done;cbn[Ycq0 evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_<=? _)in Done;[injection Done as _<-;reflexivity|discriminate Done]. }
exists p,count,(Yac p(count*n2w 32)%w);split;[reflexivity|split;[lia|split;[lia|split;[|split;[exact Ok|]]]]].
- change(YaH end_(Yac p(count*n2w 32)%w)fp sp);unfold YaH;rewrite(f_equal snd Mem:globals end_=globals finish),G;exact Ptr.
- change(memory end_ a=memory s a);rewrite(f_equal fst Mem:memory end_=memory finish),Stable.
change(memory allocated a=memory s a);rewrite AllocMem;apply SlicesLow;lia.
Qed.
End QaXb.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaC QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX Qo0 Q1G.
Theorem Ycq2 {F} (s t:state 64 F)hp fp sp tx tag:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "tx")tx ->Ya s(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(YCk,s)=(None,t) ->YbCo t tx hp fp sp.
Proof.
intros M P O Tx Tag Nonzero Before E;unfold YCk in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Tag in E.
cbn[ValWord asm.word_cmp]in E;rewrite(bool_decide_eq_false_2 _ Nonzero)in E.
change(evaluate(YbCj,s)=(None,t))in E.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L.
assert(Pre:QtU.framed(set_locals ls(dec_clock s)) (set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBy _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_&_&Pm&_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
exact(YbCn bound last _ _ _ _(YI _(set_locals ls(dec_clock s))_ _ Call M)Pm O Tb Before Body).
Qed.
Import QaN.
Lemma Ycq3 {F} (s:state 64 F)tag value arm:Ya s(strlit "t")tag ->tag<>value ->evaluate(If(Cmp asm.Equal(Var Local(strlit "t"))(Const value))arm Skip,s)=(None,s).
Proof.
intros T Other;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite T;cbn[ValWord asm.word_cmp].
rewrite(bool_decide_eq_false_2 _ Other);change(evaluate(Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity.
Qed.
End QaXc.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak Qda QJ.
Local Opaque evaluate Yi.
Import QaC QbC QaZ Qaa QQ QZ.
Import Parameters SourceSemantics.
Import Q7j QWx Qa7 QaO QaK QgI Qf0 Qar QtU QbX Qo0 Qa7X Q1G.
Import Qr7 Qbe ProtectedGlobal QU.
Import QaXb Q0P Qa7Z QcI.
Definition Ycq4:prog 64:=Seq(Store(YbCD 256)(RField 0(loc "bh"))) (Seq(Store(YbCD 264)(RField 1(loc "bh")))(Assign Local(strlit "k")(increment(strlit "k")(n2w 2)))).
Lemma Ycq5 {F} (s t:state 64 F)tx p n a:Ya s(strlit "tx")tx ->FLOOKUP(locals s)(strlit "bh")=Some(panSem.RStruct[ValWord p;ValWord n]) ->a<>(tx+n2w 256)%w ->a<>(tx+n2w 264)%w ->evaluate(Ycq4,s)=(None,t) ->globals t=globals s/\memory t a=memory s a.
Proof.
intros Tx Pair N1 N2 E;destruct(Ya5 _ _ _ _ E)as(u&A&Tail);destruct(Ya5 _ _ _ _ Tail)as(v&B&End).
destruct(Yc5 _ _ _ _ End)as(x&_& ->).
destruct(Ybr _ _ _ _ A)as(Lu&Gu);destruct(Ybr _ _ _ _ B)as(_&Gv).
assert(V:eval s(RField 0(loc "bh"))=Some(ValWord p))by(cbn[eval loc];rewrite Pair;reflexivity).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Lu;exact Tx).
assert(W:eval u(RField 1(loc "bh"))=Some(ValWord n))by(cbn[eval loc];rewrite Lu,Pair;reflexivity).
destruct(YbT _ _ _ _ _ _(Ybj _ _ _ _ Tx)V A)as(_&_&Af).
destruct(YbT _ _ _ _ _ _(Ybj _ _ _ _ Tu)W B)as(_&_&Bf).
exact(conj(eq_trans Gv Gu)(eq_trans(Bf a N2)(Af a N1))).
Qed.
Theorem Ycq6 {F} (s t:state 64 F)cell tx:mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "t")(n2w 3) -> (forall d,224<=d<=264 ->cell<>(tx+n2w d)%w) ->evaluate(YRk,s)=(None,t) ->YbBv s t cell.
Proof.
intros M Tx Tag Outside E hp fp sp Ptr O Low.
change(evaluate(If(Cmp asm.Equal(loc "t")(Const(n2w 3)))(match YRk with If _ a _=>a|_=>Skip end)Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval loc]in E;rewrite Tag in E.
change(evaluate(match YRk with If _ a _=>a|_=>Skip end,s)=(None,t))in E.
destruct(Ya5 _ _ _ _ E)as(a&Scalar&Tail).
destruct(Ya5 _ _ _ _ Tail)as(b&Put&Rest).
destruct(YbCZ _ _ _ _(proj1 M)Tx Scalar)as(Ta&MG&val&V&Len).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(proj1(Ybr _ _ _ _ Put));exact Ta).
assert(Gb:globals b=globals s)by exact(eq_trans(proj2(Ybr _ _ _ _ Put))(f_equal snd MG)).
assert(Mb:mapped b)by exact(YI _ _ _ _ Put(YI _ _ _ _ Scalar M)).
assert(CleanB:memory b cell=memory s cell).
{ change(evaluate(YbCY 224,a)=(None,b))in Put;unfold YbCY,YbCD in Put;rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put;rewrite(Ybj _ _ _ _ Ta),V in Put.
cbn[ValWord]in Put;destruct(mem_stores(tx+n2w 224)%w(flatten val) (memaddrs a) (memory a))as[m|]eqn:Write;[injection Put as<-|discriminate Put].
cbn[set_memory memory];rewrite(YEB _ _ _ _ _ _(YbCa tx 224(flatten val)cell ltac:(rewrite Len;intros;apply Outside;lia))Write);exact(f_equal(fun mg=>fst mg cell)MG). }
destruct(Yhn _ _ _ _ _ _ _ Rest)as(vs&pc&ls&rt&val' &mid&last&_&L&Call&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(bl:=st)in*end.
assert(Mbl:mapped bl)by exact(YI _(set_locals ls(dec_clock b))_ _ Call Mb).
assert(Pb:YaH b hp fp sp)by(unfold YaH;rewrite Gb;exact Ptr).
rewrite(proj1 Mb)in L;destruct(YbC0(strlit "tx_list_item")_ _ _ _(set_locals ls(dec_clock b))mid _ cell ltac:(unfold prefix_callee;apply bool_decide_spec;auto)L Mb Call hp fp sp Pb O Low)as(q&Pq&Oq&Grow&CleanL).
destruct(Yhn _ _ _ _ _ _ _ Body)as(args&fn&ls' &sh&pair&z&u&_&Look&Decode&Writes& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_blob_hashes")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_blob_hashes,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mbl)Fn Look)as ->.
destruct(Ycq1(set_locals ls'(dec_clock bl))z pair q fp sp cell Mbl Pq Oq ltac:(lia)Decode)as(p&n&next& -> &Mid&End&Pz&Oz&CleanD).
lazymatch type of Writes with evaluate(_,?st)=_=>set(bh:=st)in*end.
assert(TxH:Ya bh(strlit "tx")tx)by(unfold bh,bl,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Pair:FLOOKUP(locals bh)(strlit "bh")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bh;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ycq5 bh u tx p n cell TxH Pair(Outside 256 ltac:(lia))(Outside 264 ltac:(lia))Writes)as[Gu Cu].
exists next;split;[change(YaH u next fp sp);unfold YaH;rewrite Gu;exact Pz|split;[exact Oz|split;[lia|]]].
exact(eq_trans Cu(eq_trans CleanD(eq_trans CleanL CleanB))).
Qed.
Lemma Ycq7 {F} (s t:state 64 F)tx hp fp sp:mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "t")(n2w 3) ->w2n tx+400<=w2n hp ->YbCo s tx hp fp sp ->evaluate(YRk,s)=(None,t) ->YbCo t tx hp fp sp.
Proof.
intros M Tx Tag Before(p&n&ws&B&Nn&Len&Size&Stored&next&Ptr&Ord&Start&Region)E.
assert(Preserve:forall cell,w2n cell+8<=w2n next ->(forall d,224<=d<=264 ->cell<>(tx+n2w d)%w) ->exists q,YaH t q fp sp/\YbD q fp sp/\w2n next<=w2n q/\memory t cell=memory s cell).
{ intros cell Low Outside;exact(Ycq6 s t cell tx M Tx Tag Outside E next fp sp Ptr Ord Low). }
assert(Field:forall k,k<224 ->exists q,YaH t q fp sp/\YbD q fp sp/\w2n next<=w2n q/\Yl t tx k=Yl s tx k).
{ intros k K;apply Preserve.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros d Hd Eq;apply(proj1(YdI tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in Eq;lia. }
destruct(Field 208 ltac:(lia))as(q&Q&Ok&Grow&F1);destruct(Field 216 ltac:(lia))as(_&_&_&_&F2).
exists p,n,ws;split;[congruence|split;[congruence|split;[exact Len|split;[exact Size|split]]]].
- apply(YbCl(memory s));[exact Stored|intros j J].
assert(Id:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt n);lia).
pose proof(Region(n2w j)ltac:(rewrite Id;lia))as(Lo&Hi).
assert(Ne:forall d,224<=d<=264 ->Ymu p(n2w j)<>(tx+n2w d)%w)by(intros d D Eq;rewrite Eq in Lo;rewrite Yq in Lo by(pose proof(w2n_lt hp);lia);lia).
destruct(Preserve _ Hi Ne)as(_&_&_&_&Clean);exact Clean.
- exists q;split;[exact Q|split;[exact Ok|split;[lia|intros j J;specialize(Region j J);lia]]].
Qed.
End QaXd.
Module QaXe.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaB QQ Qaj QZ.
Import Parameters SourceSemantics.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX Qo0 Qa7X Q1G.
Import Qr7 Qbe ProtectedGlobal QaN QU.
Import Q0P Qa7Z QaXd QaXc.
Definition Ycq8 {F} (s:state 64 F)tx:=exists p n ws,Yl s tx 208=panSem.Word p/\Yl s tx 216=panSem.Word n/\ list.LENGTH ws=w2n n/\slots ws<=92274688/\stored_widths(memory s)p 0 ws/\YbD9 s tx p n/\ (forall j,w2n j<w2n n ->w2n tx+400<=w2n(Ymu p j)).
Lemma Ycq9 {F} (s t:state 64 F)tx:Yx t=Yx s ->Ycq8 s tx ->Ycq8 t tx.
Proof. intro MG;unfold Ycq8,YbD9,YaH,Yl;rewrite(f_equal fst MG:memory t=memory s),(f_equal snd MG:globals t=globals s);auto. Qed.
Lemma YcqA {F} (pre post last:state 64 F)ret hp fp sp tx tag:mapped pre ->YaH pre hp fp sp ->YbD hp fp sp ->Ya pre(strlit "tx")tx ->Ya pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(YCk,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->ret=ValWord tx/\Ycq8 last tx.
Proof.
intros M P O Tx Tag Typed Size Arm Run.
pose proof(Ycq2 _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm)as Table.
pose proof(YI _ _ _ _ Arm M)as Mp.
assert(Tp:Ya post(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YCk eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:Ya post(strlit "t")tag)by(unfold Ya;rewrite(QaN.Ybg(strlit "t")YCk eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in Run;destruct(YaG YRk _ _ _ _ eq_refl Run)as(b&Blob&Tail).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YRk eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:Ya b(strlit "t")tag)by(unfold Ya;rewrite(QaN.Ybg(strlit "t")YRk eq_refl _ _ _ Blob Logic.I);exact Tagp).
assert(B:YbCo b tx hp fp sp).
{ destruct(classical_dec(tag=n2w 3))as[->|Other];[exact(Ycq7 _ _ _ _ _ _ Mp Tp Tagp Size Table Blob)|].
assert(SkipB:evaluate(YRk,post)=(None,post))by(apply(Ycq3 post tag(n2w 3));assumption);rewrite SkipB in Blob;injection Blob as<-;exact Table. }
destruct(YaG YZz _ _ _ _ eq_refl Tail)as(z&Auth&Done).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YZz eq_refl _ _ _ Auth Logic.I);exact Tb).
pose proof(YI _ _ _ _ Blob Mp)as Mb.
assert(Z:YbCo z tx hp fp sp).
{ destruct(classical_dec(tag=n2w 4))as[->|Other];[exact(YbD6 _ _ _ _ _ _ Mb Tb Tagb Size B Auth)|].
assert(SkipA:evaluate(YZz,b)=(None,b))by(apply(Ycq3 b tag(n2w 4));assumption);rewrite SkipA in Auth;injection Auth as<-;exact B. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb))as Cz.
destruct(YbCp z last tx hp fp sp ret Cz Tz Size Z Done)as(Val&_&p&n&ws&Base&Count&Len&Bound&Stored).
destruct Z as(p0&n0&ws0&P0&N0&_&_&_&next&Ptr&Ord&Start&Region).
assert(Field:forall k,k<288 ->Yl last tx k=Yl z tx k).
{ intros k K;eapply(proj2(YbCe z last tx ret(tx+n2w k)%w _ Cz Tz Done)).
Unshelve. intros d D Eq;apply(proj1(YdI tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in Eq;lia. }
rewrite(Field 208 ltac:(lia)),P0 in Base;injection Base as<-.
rewrite(Field 216 ltac:(lia)),N0 in Count;injection Count as<-.
split;[exact Val|exists p0,n0,ws;split;[rewrite Field by lia;exact P0|split;[rewrite Field by lia;exact N0|split;[exact Len|split;[exact Bound|split;[exact Stored|]]]]]].
split;[|intros j J;specialize(Region j J);lia].
exists next,fp,sp;split;[unfold YaH;rewrite(YbD8 _ _ _ _ Cz Tz Done);exact Ptr|split;[exact Ord|split;[lia|intros;apply Region;assumption]]].
Qed.
End QaXe.
Module QaXf.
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
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX Q1G.
Import Qr7 Qbe ProtectedGlobal QU.
Lemma YcqB {F} (s t:state 64 F):evaluate(YCk,s)=(None,t) ->exists tag,Ya s(strlit "t")tag.
Proof.
unfold YCk;rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(locals s)(strlit "t"))as[[[w]| |]|]eqn:T;try discriminate.
intros _;exists w;exact T.
Qed.
End QaXf.
Module QaXg.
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
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QaC QaZ Q3N Qaa QQ Qaj Qdb.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QaO Q6k QgI Qf0 Qar QaA QtU QbX Qo0 Qa7X Q1G Qbl QlY Qa1B Qg2 QUi QdV QgM QaN.
Import alignment.
Definition YcqC {F} (pr:prog 64):=forall(s t:state 64 F)tx hp fp sp,mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->evaluate(pr,s)=(None,t) ->YaH t hp fp sp/\ forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Lemma region_read {F} p:YmY no_reads p=true ->@YcqC F p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(YgH _(@Yh3 F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaH;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Lemma region_store {F} off e:off<400 -> @YcqC F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Off s t tx hp fp sp M P O T A Room E;split;[unfold YaH;rewrite(proj2(Ybr _ _ _ _ E));exact P|].
intros a Low;eapply(YtE s t _ _(tx+n2w off)%w(w2n tx)M(Ybj _ _ _ _ T));[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact E|lia].
Qed.
Lemma region_clear {F}:@YcqC F(Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]).
Proof.
intros s t tx hp fp sp M P O T A Room E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&mid&Args&L&Run&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
destruct(Y9D s mid 400 tx pc ls sh val ltac:(vm_compute;reflexivity)eq_refl(proj1 M)L A ltac:(pose proof(w2n_lt hp);lia)Run)as(G&Cells).
split;[change(YaH mid hp fp sp);unfold YaH;rewrite G;exact P|].
intros a Low;apply Cells;left;lia.
Qed.
Lemma region_seq {F} p q:QaN.framed tx_key p=true -> @YcqC F p ->@YcqC F q ->@YcqC F(Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(Ya5 _ _ _ _ E)as(u&Part&End).
destruct(L _ _ _ _ _ _ M P O T A Room Part)as(Pu&Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(Ybg _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _(YI _ _ _ _ Part M)Pu O Tu A Room End)as(Pt&Ct).
split;[exact Pt|intros a Low;rewrite(Ct a Low);apply Cu;exact Low].
Qed.
Lemma YcqD {F} key sh e p:key<>tx_key ->@YcqC F p ->@YcqC F(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;destruct(Yd3 _ _ _ _ _ _ E)as(v&u&_&Run& ->).
apply(IH(set_var key v s)u tx hp fp sp M P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact A|exact Room|exact Run].
Qed.
Lemma region_if {F} e p q:@YcqC F p ->@YcqC F q ->@YcqC F(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Lemma YcqE {F} key f args:@frame_call F f -> @YcqC F(Call(Some(Some(Local,key),None))f args).
Proof.
intros Pure s t tx hp fp sp M P O T A Room E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&_&L&Run& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtU.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_&_&Q& (_&_&Below) &_).
split;[exact Q|intros a Low;apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Theorem YcqF {F}:@YcqC F(before_mark(YfK "lst")YPo).
Proof.
cbv[YPo YbDY YbDZ prefix_target YfK YxM Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply region_read;reflexivity|apply region_store;vm_compute;reflexivity|apply region_clear|apply region_seq;[reflexivity| |]|apply region_if|apply YcqD;[discriminate|]|apply YcqE;exact(@YaHR F)].
Qed.
Lemma YcqG {F} f args body rt:FLOOKUP Yi f=Some(args,(body,rt)) -> (forall(s t:state 64 F)v,code s=Yi ->evaluate(body,s)=(Some(panSem.Return v),t) ->Yx t=Yx s) -> @frame_call F f.
Proof.
intros Fn Pure vs pc ls sh L orig s t hp fp sp v(M&O&P&Low&High)E.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Be&_).
pose proof(Pure _ _ _(proj1 M)E)as Same;unfold Yx in Same;injection Same as Mem G.
split;[exact(YI _ _ _ _ E M)|split;[exact O|split;[unfold YaH;rewrite G;exact P|split]]].
- apply(YaCS _ s _ _ Low);repeat split;try assumption;intros;rewrite Mem;reflexivity.
- intros a H;rewrite Mem;exact(High a H).
Qed.
Import Qa7Y.
Lemma YcqH {F}:@frame_call F(strlit "tx_scalar_u256").
Proof. eapply(YcqG _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_u256)(Comb[One;One;One;One]));[vm_compute;reflexivity|exact YbCW]. Qed.
Lemma YcqI {F}:@frame_call F(strlit "tx_scalar_word").
Proof.
assert(S:@frame_call F(strlit "tx_scalar_item")).
{ eapply(YcqG _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_item)(Comb[One;One]));[vm_compute;reflexivity|exact YbBi]. }
apply(YaF6 _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)] (Yh guestFn_tx_scalar_word)One);[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_tx_scalar_word body];rlp_frame_effect S.
Qed.
Lemma YcqJ {F}:@frame_call F(strlit "tx_to_item").
Proof.
apply(YaF6 _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_to_item)One);[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_tx_to_item body];rlp_frame_effect(@Y0d F).
Qed.
Lemma YcqK {F}:@frame_call F(strlit "tx_bytes_item").
Proof.
apply(YaF6 _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_bytes_item) (Comb[One;One]));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_tx_bytes_item body];rlp_frame_effect(@Y0d F).
Qed.
Lemma YcqL {F} key shape f args q:key<>tx_key ->@frame_call F f ->@YcqC F q -> @YcqC F(DecCall key shape f args q).
Proof.
intros Ne Callee IH s t tx hp fp sp M P O T A Room E.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Body& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtU.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm&_&Q& (_&_&Below) &_).
set(bound:=set_var key val(set_locals(locals s)mid))in*.
assert(Tb:Ya bound tx_key tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
destruct(IH bound last tx hp fp sp Mm Q O Tb A Room Body)as(Pt&Clean).
split;[exact Pt|intros a Low;change(memory last a=memory s a);rewrite(Clean a Low);apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Theorem YcqM {F}:@YcqC F(before_mark YbCk after_slices).
Proof.
cbv[after_slices YbDa YPo YbDY YbDZ prefix_target YfK YbCk YxM Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply region_read;reflexivity|apply region_store;vm_compute;reflexivity|apply region_seq;[reflexivity| |]|apply region_if|apply YcqD;[discriminate|]|apply YcqE;first[exact(@YcqI F)|exact(@YcqH F)|exact(@YbBz F)|exact(@YcqJ F)]|apply YcqL;[discriminate|exact(@YcqK F)|]].
Qed.
End QaXg.
Module QaXh.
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
Import QU QaM Qak Qa5 QJ.
Local Opaque evaluate Yi.
Import Q3N QQ QfX Qaj Qdb Qbb.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qiw Qf0 Qar Q5z QtU QbX Qa7X Q1G Qbl QlY Qg2 QcA QgM.
Import alignment.
Import QaXg QaQ.
Lemma YcqN {F} mark q(u:state 64 F)p s tx hp fp sp:caller_path mark q u p s ->@YcqC F(before_mark mark p) ->mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->YaH u hp fp sp/\forall a,w2n a+8<=w2n tx ->memory u a=memory s a.
Proof.
intros Path Check M P O Tx A Room;destruct(YfS _ _ _ _ _ Path)as(t&E&Mg).
destruct(Check _ _ _ _ _ _ M P O Tx A Room E)as(Pt&Cells).
unfold YaH in*;rewrite<-(f_equal snd Mg:globals t=globals u),<-(f_equal fst Mg:memory t=memory u);auto.
Qed.
Theorem YcqO {F} (s t:state 64 F)tx fp sp ret:mapped s ->YaH s tx fp sp ->YbD tx fp sp ->evaluate(YxM,s)=(Some(panSem.Return ret),t) ->exists pre last hp,reached YxM s(Seq YCk after_access)pre/\ evaluate(Seq YCk after_access,pre)=(Some(panSem.Return ret),last) /\ Yx t=Yx last/\Ya pre tx_key tx/\YaH pre hp fp sp/\ YbD hp fp sp/\w2n tx+400<=w2n hp/\ forall frame,owned_below frame tx ->holds frame(memory s) ->holds frame(memory pre).
Proof.
intros M P O E.
destruct(Yhh _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&_&Bind1).
destruct(YfS _ _ _ _ _ Path1)as(at_alloc&Cut&MG).
assert(Pure:YmY no_reads(before_mark(YfK "tx")YxM)=true)by reflexivity.
pose proof(eq_trans(eq_sym MG)(YgH _(@Yh3 F)_ Pure _ _ _(proj1 M)Cut))as Ma0.
assert(Ma:mapped a)by(split;[rewrite(YlT _ _ _ _ R1);apply M|rewrite(YbH _ _ _ _ R1);apply M]).
assert(Pa:YaH a tx fp sp)by(unfold YaH;rewrite(f_equal snd Ma0:globals a=globals s);exact P).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAE _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)Pa O L Alloc)as(-> &Room&P1&O1&AllocMem).
change(w2n tx+400<=w2n(Yac tx(n2w 400)))in Room.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 O))))))as Align.
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YI _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first tx_key tx)by(unfold first,Ya,tx_key;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yhh _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
destruct(YcqN _ _ _ _ _ _ _ _ _ Path2 YcqF M1 P1 O1 T1 Align Room)as(Pb&Low1).
assert(Tb:Ya b tx_key tx)by(unfold Ya,tx_key;rewrite(Slots _(or_introl eq_refl));exact T1).
assert(Mb:mapped b)by(split;[rewrite(YlT _ _ _ _ Rb);apply M|rewrite(YbH _ _ _ _ Rb);apply M]).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
assert(Fn:FLOOKUP Yi YbBY=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbBo(set_locals params(dec_clock b))mid _ _ _ out Mb Pb O1 Slices)as(n& -> &_&SliceRoom&P2&O2& (_&_&Low2) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YI _(set_locals params(dec_clock b))_ _ Slices Mb).
assert(T2:Ya second tx_key tx)by(unfold second,Ya,tx_key;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(Yhh _ _ _ _ after_slices_path _ _ _ _ _ R3 Body)as(pre&last&Path3&R&Slots3&End).
destruct(YcqN _ _ _ _ _ _ _ _ _ Path3 YcqM M2 P2 O2 T2 Align ltac:(lia))as(P3&Low3).
assert(Tp:Ya pre tx_key tx)by(unfold Ya,tx_key;rewrite(Slots3 _(or_introl eq_refl));exact T2).
exists pre,last,(Yac(Yac tx(n2w 400))(n2w(w2n n*16)));split;[exact R|split;[exact End|split]].
- destruct(YsJ _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YsJ _ _ _ _ _ Path2 _ _ Bind2)as(end2&End2&Mem2);rewrite Tail in End2;injection End2 as<-.
destruct(YsJ _ _ _ _ _ Path3 _ _ End)as(end3&End3&Mem3);rewrite Body in End3;injection End3 as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
rewrite SliceArgs in A';injection A' as<-.
assert(fn'=Yh guestFn_rlp_list_to_slices)by congruence;assert(params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as<- <-;fold second in Tail';rewrite Body in Tail';injection Tail' as<-.
exact(eq_trans Mem1(eq_trans Mem2 Mem3)).
- split;[exact Tp|split;[exact P3|split;[exact O2|split;[lia|]]]].
intros frame Fitted;apply(YbCO frame tx);[|exact Fitted];intros addr Low.
rewrite(Low3 addr Low);change(memory mid addr=memory s addr);rewrite(Low2 addr ltac:(lia)).
change(memory b addr=memory s addr);rewrite(Low1 addr Low);change(memory allocated addr=memory s addr).
rewrite AllocMem;exact(f_equal(fun mg=>fst mg addr)Ma0).
Qed.
End QaXh.
Module QaXi.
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
Import QU QaM Qda QJ.
Local Opaque evaluate Yi.
Import QaC QaB QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX Qo0 Qa7X Qa7Z Q1G QaQ Q0P QaXa QaXd QaXc QaXf.
Lemma YcqP {F} (s t:state 64 F)hp fp sp tx tag:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "tx")tx ->Ya s(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->evaluate(YCk,s)=(None,t) ->forall a,w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros M P O Tx Tag Nz Fit E a Low;unfold YCk in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Tag in E.
cbn[ValWord asm.word_cmp]in E;rewrite(bool_decide_eq_false_2 _ Nz)in E.
change(evaluate(YbCj,s)=(None,t))in E.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L.
assert(Pre:QtU.framed(set_locals ls(dec_clock s)) (set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBy _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_&_&Pm& (_&_&Below) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
change(memory last a=memory s a);rewrite(Ycpv bound last _ _ _ _(YI _(set_locals ls(dec_clock s))_ _ Call M)Pm O Tb Fit Body a Low).
apply Below;destruct O as(_&H&H' &_);lia.
Qed.
Theorem YcqQ {F} (s t:state 64 F)tx hp fp sp ret a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate(Seq YCk after_access,s)=(Some(panSem.Return ret),t) ->exists final,YaH t final fp sp/\YbD final fp sp/\w2n hp<=w2n final/\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;destruct(YaG YCk after_access s t ret eq_refl E)as(post&Arm&End).
destruct(YcqB _ _ Arm)as(tag&Tag).
assert(Pass:exists next,YaH post next fp sp/\YbD next fp sp/\w2n hp<=w2n next/\memory post a=memory s a).
{ destruct(classical_dec(tag=n2w 0))as[->|Nz].
- unfold YCk in Arm;rewrite evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite Tag in Arm.
change(evaluate(Skip,s)=(None,post))in Arm;rewrite evaluate_eqn in Arm;injection Arm as<-;exists hp;split;[assumption|split;[assumption|split;reflexivity]].
- destruct(Ycq2 _ _ _ _ _ _ _ M P O Tx Tag Nz Fit Arm)as(p&n&ws&_&_&_&_&_&next&Ptr&Ord&Start&_).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|exact(YcqP _ _ _ _ _ _ _ M P O Tx Tag Nz Fit Arm a Low)]]]. }
destruct Pass as(next&Ptr&Ord&Grow&A).
assert(Away:forall d,d<400 ->a<>(tx+n2w d)%w)by(intros;apply Ycpu;[pose proof(w2n_lt hp);lia|exact Low|assumption]).
assert(Mp:=YI _ _ _ _ Arm M).
assert(Tp:Ya post(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YCk eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:Ya post(strlit "t")tag)by(unfold Ya;rewrite(QaN.Ybg(strlit "t")YCk eq_refl _ _ _ Arm Logic.I);exact Tag).
rewrite following_access in End;destruct(YaG YRk _ post t ret eq_refl End)as(b&Blob&Tail).
assert(B:exists q,YaH b q fp sp/\YbD q fp sp/\w2n next<=w2n q/\memory b a=memory post a).
{ destruct(classical_dec(tag=n2w 3))as[->|Other].
- exact(Ycq6 _ _ _ _ Mp Tp Tagp ltac:(intros;apply Away;lia)Blob next fp sp Ptr Ord ltac:(lia)).
- change(evaluate(If(Cmp asm.Equal(loc "t")(Const(n2w 3)))(match YRk with If _ arm _=>arm|_=>Skip end)Skip,post)=(None,b))in Blob;rewrite(Ycq3 post tag(n2w 3)_ Tagp Other)in Blob;injection Blob as<-;exists next;split;[assumption|split;[assumption|split;reflexivity]]. }
destruct B as(q&Q&Ok&Gq&MemB).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YRk eq_refl _ _ _ Blob Logic.I);exact Tp).
assert(Tagb:Ya b(strlit "t")tag)by(unfold Ya;rewrite(QaN.Ybg(strlit "t")YRk eq_refl _ _ _ Blob Logic.I);exact Tagp).
destruct(YaG YZz YbCK b t ret eq_refl Tail)as(u&Auth&Sig).
assert(U:exists final,YaH u final fp sp/\YbD final fp sp/\w2n q<=w2n final/\memory u a=memory b a).
{ destruct(classical_dec(tag=n2w 4))as[->|Other].
- exact(YbD5 _ _ _ _(YI _ _ _ _ Blob Mp)Tb Tagb(Away 272 ltac:(lia)) (Away 280 ltac:(lia))Auth q fp sp Q Ok ltac:(lia)).
- unfold YZz,YbCI in Auth;rewrite(Ycq3 b tag(n2w 4)_ Tagb Other)in Auth;injection Auth as<-;exists q;split;[assumption|split;[assumption|split;reflexivity]]. }
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YZz eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mu:=YI _ _ _ _ Auth(YI _ _ _ _ Blob Mp)).
destruct U as(final&Pf&Ofn&Growth&U);exists final;split;[unfold YaH;rewrite(YbD8 _ _ _ _(proj1 Mu)Tu Sig);exact Pf|split;[exact Ofn|split;[lia|]]].
rewrite(proj2(YbCe _ _ _ _ a ltac:(intros;apply Away;lia) (proj1 Mu)Tu Sig)),U,MemB,A;reflexivity.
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
Import QN QT QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ QaX.
Import QtU ProtectedGlobal.
Import QbY.
Local Lemma normal_entry_checks {F} key sh f args tail(s t:state 64 F)vs body ls rt val z:evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->QJ.entry_call s f args body ls rt/\shape_of val=sh/\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,L in E.
destruct(clock s=?0)eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_&&_)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X&Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
End QaXj.
Module QB1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QQ Qac QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP QlY.
Open Scope N_scope.
Import QaQ QaX.
Import QaXi QaXh QtU ProtectedGlobal QQ.
Theorem YcqR {F}(s t:state 64 F)tx fp sp ret a:mapped s ->YaH s tx fp sp ->YbD tx fp sp ->w2n a+8<=w2n tx ->evaluate(Yln,s)=(Some(panSem.Return ret),t) ->exists final,YaH t final fp sp/\YbD final fp sp/\w2n tx+400<=w2n final/\memory t a=memory s a.
Proof.
intros Ms P O Low Run.
destruct(YbDc _ _ _ Ms Run)as(entry&finish&Call&Me&Mi&Mo).
assert(Pe:YaH entry tx fp sp)by(unfold YaH;rewrite(f_equal snd Mi:globals entry=globals s);exact P).
destruct(YcqO _ _ _ _ _ _ Me Pe O Call)as(pre&last&hp&At&Tail&Mg&Tx&Pp&Op&Fit&Frame).
pose proof(path_mapped _ _ _ _ Me At)as Mp.
destruct(YcqQ _ _ _ _ _ _ _ a Mp Pp Op Tx Fit Low Tail)as(final&Pf&Ofn&Grow&Clean).
assert(Head:holds(Yjx a(memory s a))(memory pre)).
{ apply Frame;[intros addr ->;exact Low|exact(f_equal(fun x=>fst x a)Mi)]. }
exists final;split;[unfold YaH;rewrite(f_equal snd Mo:globals t=globals finish),(f_equal snd Mg:globals finish=globals last);exact Pf|].
split;[exact Ofn|split;[lia|rewrite(f_equal fst Mo:memory t=memory finish),(f_equal fst Mg:memory finish=memory last),Clean;exact Head]].
Qed.
End QB1.
Module QaXk.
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
Import QaM Qak QJ.
Local Opaque evaluate Yi.
Import QQ Qaj Qdb.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QaQ QB1 QlY Qg2 Qdb.
Definition YcqS {F}(orig s:state 64 F)(floor fp sp:word 64):=mapped s/\ exists hp,YaH s hp fp sp/\YbD hp fp sp/\w2n floor<=w2n hp/\ forall a,w2n a+8<=w2n floor ->memory s a=memory orig a.
Definition YcqT {F}(p:prog 64):=forall(orig s t:state 64 F)floor fp sp r,YcqS orig s floor fp sp ->evaluate(p,s)=(r,t) ->successful r ->YcqS orig t floor fp sp.
Definition prefix_call {F} f:=forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi f vs=Some(p,(ls,rt)) ->forall(orig s t:state 64 F)floor fp sp ret,YcqS orig s floor fp sp ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YcqS orig t floor fp sp.
Lemma prefix_read {F} p:@Y59 F p ->@YcqT F p.
Proof.
intros Read orig s t floor fp sp r(M&hp&P&O&G&Cells)E _.
pose proof(Read _ _ _(proj1 M)E)as Mg;split;[exact(YI _ _ _ _ E M)|exists hp].
split;[unfold YaH;rewrite(f_equal snd Mg:globals t=globals s);exact P|].
split;[exact O|split;[exact G|intros a Low;rewrite(f_equal fst Mg:memory t=memory s);apply Cells,Low]].
Qed.
Lemma prefix_seq {F} p q: @YcqT F p -> @YcqT F q -> @YcqT F(Seq p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:A;destruct o;[injection E as<- <-;exact(P _ _ _ _ _ _ _ Pre A ok)|exact(Q _ _ _ _ _ _ _(P _ _ _ _ _ _ _ Pre A Logic.I)E ok)].
Qed.
Lemma YcqU {F} key shape e p: @YcqT F p -> @YcqT F(Dec key shape e p).
Proof.
intros P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[o u]eqn:A;injection E as<- <-.
match type of A with evaluate(_,?st)=_=>exact(P orig st u hp fp cap o Pre A ok)end.
Qed.
Lemma YcqV {F} key shape fn args p: @prefix_call F fn -> @YcqT F p -> @YcqT F(DecCall key shape fn args p).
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
Lemma YcqW {F} g p: @YcqT F p -> @YcqT F(While g p).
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
Lemma YcqX {F}:@prefix_call F(strlit "decode_transaction").
Proof.
intros vs p ls rt L orig s t floor fp sp ret(M&hp&P&O&G&Cells)D.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yln,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 M)Fn ltac:(rewrite(proj1 M);exact L))as ->.
assert(Z:w2n(n2w 0:word 64)+8<=w2n hp)by(destruct O as(Low&_);change sourceBase with 2701131776 in Low;change(8<=w2n hp);lia).
destruct(YcqR s t hp fp sp ret(n2w 0)M P O Z D)as(final&Pf&Ofn&Grow&_).
split;[exact(YI _ _ _ _ D M)|exists final;split;[exact Pf|split;[exact Ofn|split;[lia|]]]].
intros a Low;destruct(YcqR s t hp fp sp ret a M P O ltac:(lia)D)as(_&_&_&_&W);rewrite W;apply Cells,Low.
Qed.
Definition YcqY:=grant(strlit "tx_is_blob")(grant(strlit "memeq")no_reads).
Lemma YcqZ {F}:@read_env F YcqY.
Proof.
assert(M:@Y58 F(strlit "memeq"))by(eapply(Ya8h no_reads(strlit "memeq") [(strlit "a",One);(strlit "b",One);(strlit "n",One)] (Yh guestFn_memeq)One);[vm_compute;reflexivity|apply Yh3|reflexivity]).
assert(B:@Y58 F(strlit "tx_is_blob"))by(eapply(Ya8h no_reads(strlit "tx_is_blob") [(strlit "tx",One)] (Yh guestFn_tx_is_blob)One);[vm_compute;reflexivity|apply Yh3|reflexivity]).
exact(Ya8i _ _(Ya8i _ _ Yh3 M)B).
Qed.
Theorem Ycqa {F}:@YcqT F(Yh guestFn_is_valid_versioned_hashes).
Proof.
do 7 apply YcqU;apply prefix_seq.
- apply YcqW,YcqV;[apply YcqX|apply prefix_read,(YgH YcqY YcqZ);vm_compute;reflexivity].
- apply prefix_read,(YgH no_reads Yh3);reflexivity.
Qed.
End QaXk.
Module Q71.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QbN QaQ QaB QeT Qbl QaJ7 Qdh QaM Qaj Qdb QaX.
Definition Ycqb {F}(s:state 64 F)(si:word 64):=exists hp fp sp pl,YaH s hp fp sp/\YbD hp fp sp/\w2n si+8<=w2n hp/\memory s si=panSem.Word pl/\ w2n(pl+n2w 40)%w+8<=w2n hp/\Yc9V(memory s)pl 40.
Definition YsF:=match find_binding(strlit "vvh")attempt_body with Some b=>b|_=>panLang.Skip end.
Definition Ycqc(p:prog 64):=match p with Seq panLang.Skip(Seq(panLang.Call(Some(Some(Global,k),None))f _)_)=>bool_decide(k=strlit "be") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition Ycqd:=[binding_tail;seq_second;seq_second;seq_second].
Definition Ycqe:=match YsF with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example count_validation_path:unique_route[seq_second]Ycqc Yn2 Ypi/\ unique_route Ycqd(Ylo "validate_header")YsF Yn2/\ slot_route(strlit "si")Ycqd YsF=true/\ spine_check[seq_second;seq_second;seq_second](Ylo "validate_header")(Ylo "validate_header")Ycqe=true/\ YmY no_reads(before_mark(Ylo "validate_header")Ycqe)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Q71.
Module QaXl.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ QdH Qa2k QgI QaA Qr7 QbY QaOA.
Import alignment.
Import Qfe QcB QgF QaQ QaY.
Import QaOD ProtectedGlobal Qa4 Qar QT QaA.
Example header_frame_keys key:List.In key[strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->call_global_check key(preserves_key key 12)(Yh guestFn_header_hash)=true.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.
Theorem Ycqf {F}(s t:state 64 F)hdr dst hp fp sp st pad frontier out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s st pad frontier ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->evaluate(discard "header_hash"[hdr;dst],s)=(None,t) ->YaH t hp fp sp/\Yb5 t st pad frontier/\ forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n out ->memory t a=memory s a.
Proof.
intros M Ptr O Scratch Dest Ro Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Call&_& ->).
cbn[OPT_MMAP]in Args;destruct(eval s hdr)as[v|]in Args;[|discriminate Args];rewrite Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "header_hash")=Some([(strlit "h",One);(strlit "out",One)],(Yh guestFn_header_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Out:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcVW entry mid hp st pad frontier out ret M(proj1 Ptr) (proj1(proj2 O))Scratch Out Ro Call)as(Hp&Frame).
assert(Keys:forall key,List.In key[strlit "frame_mem_ptr";strlit "scratch_ptr";strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key)by(intros key K;exact(YbU key _(@YbM F key 12)_(header_frame_keys key K)entry mid _(proj1 M)Call)).
destruct Ptr as(_&Fp&Sp);destruct Scratch as(St&Pad&As&Ap&Gap&Room).
split;[split;[exact Hp|change(globals(set_locals(locals s)mid))with(globals mid);rewrite !Keys by(simpl;auto);auto]|split].
- unfold Yb5;change(globals(set_locals(locals s)mid))with(globals mid);rewrite !Keys by(simpl;auto);auto 8.
- intros a Above Low OutLow;apply(Frame(Yjx a(memory s a)));[intros b ->;exact Low| |reflexivity].
unfold YzR,YiR,Yok;cbn[cells Yjx];repeat split;intros b ->;lia.
Qed.
End QaXl.
Module QnI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa6 QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Example block_pointer_after_init:forallb(Qag.entry_ok(strlit "bs")YdE)(functions guestAst)=true/\keeps_key(strlit "bs")YdE Yev=true.
Proof. vm_compute;split;reflexivity. Qed.
End QnI.
Module QhL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QbN QaQ QaB QeT Qbl QaJ7 Qdh QaM Qaj QaX Q71 QcB QaXk.
Import extra.
Definition YqJ:=match find_binding(strlit "bh")attempt_body with Some p=>p|_=>panLang.Skip end.
Definition Ycqg:=[binding_tail;seq_second;binding_tail;seq_second;seq_second].
Definition Ycqh:=match YqJ with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition Ycqi(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "vvh")&&bool_decide(f=strlit "is_valid_versioned_hashes")|_=>false end.
Example allocated_hash_route:unique_route Ycqg Ycqi YqJ YsF/\ slot_route(strlit "si")Ycqg YqJ=true/\ spine_check[binding_tail;seq_second;seq_second]Ycqi Ycqi Ycqh=true/\ YmY YcqY(before_mark Ycqi Ycqh)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ycqj {F}(s:state 64 F)si:=exists hp fp sp pl st pad frontier,YaH s hp fp sp/\YbD hp fp sp/\Yb5 s st pad frontier/\ w2n frontier<=w2n si/\w2n si+8<=w2n hp/\memory s si=panSem.Word pl/\ w2n frontier<=w2n(pl+n2w 40)%w/\w2n(pl+n2w 40)%w+8<=w2n hp/\Yc9V(memory s)pl 40.
Lemma Ycqk {F}(s:state 64 F)si:Ycqj s si ->Ycqb s si.
Proof. intros(hp&fp&sp&pl&st&pad&fr&P&O&_&_&Hi&Obj&_&Pi&Cell).
exists hp,fp,sp,pl;auto 7. Qed.
End QhL.
Module QaXm.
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
Import QaM Qar Qwt Qav Qbs Qan QmQ QcB Qmo QG Qlc.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import Qu3 Qan QmQ QcB QhL Qcc Qai QCl Quj.
Definition Ycql(p:prog 64):=match p with|DecCall k One f _(Seq(panLang.Call _ h _)_) =>bool_decide(k=strlit "bh" /\f=strlit "alloc" /\h=strlit "header_hash")|_=>false end.
Example early_buffer_exclusion:forallb(YaD Ycql YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycqm {F} a b(s u:state 64 F):code s=Yi ->excludes_site Ycql YL6 a=true ->reached(Seq a b)s YqJ u ->exists t,evaluate(a,s)=(None,t) /\reached b t YqJ u.
Proof.
intros C Clean Path;destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[discriminate Eq|].
inversion Edge;subst;[pose proof(YaR _ _ early_buffer_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem Ycqn {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s YqJ u ->Yb5 u YcZ YcY YG.
Proof.
intros M Base Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x YqJ u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ycqm YgO _ entry u C eq_refl Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ycqm YnI _ a u Ca eq_refl T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ycqm Yn3 _ b u Cb eq_refl T2)as(c&Sponge&T3).
exact(YbLQ entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
Theorem Ycqo {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YqJ s ->lower<=clock s ->YZ s.
Proof.
intros M B Prior Saved At Cut.
eapply(Yld Ycql start s YqJ lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity].
Qed.
End QaXm.
Module QiW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QgW Qhy QbN QaX QG.
Import SourceSemantics.
Import QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbs.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeV QhL QaX Q71.
Definition Ycqp(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),code s=Yi ->reached from s sysbody sys ->exists t,follows_route ds from s target t/\reached target t sysbody sys.
Lemma Ycqq ds a b target:YKa(Seq a b)=false ->excludes_site YKa YY7 a=true ->Ycqp ds b target ->Ycqp(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(Ya3 _ _ _ _ R)as[(Eq&_)|(q&t&Edge&Tail)].
{ assert(M:YKa sysbody=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(YaR _ _(proj1 header_excludes_system)_ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys(YfE _ _ _ _ C Edge)Tail)as(last&Path&Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma Ycqr ds key sh f args q target:YY7 f=true ->Ycqp ds q target ->Ycqp(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(Ya3 _ _ _ _ R)as[(Eq&_)|(cmd&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _(proj1 header_excludes_system)_ _ _ _ _ _ C E Allowed)as No end.
pose proof(YaR _ _(proj1 header_excludes_system)_ _ _ _(YfE _ _ _ _ C Edge)No Tail);discriminate.
- destruct(Next F _ sys(YfE _ _ _ _ C Edge)Tail)as(last&Path&Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma Ycqs p:Ycqp[]p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem Ycqt:Ycqp Ycqg YqJ YsF.
Proof. unfold Ycqg;repeat first[apply Ycqs|apply Ycqq;[reflexivity|vm_compute;reflexivity|]|apply Ycqr;[reflexivity|]]. Qed.
Theorem Ycqu:Ycqp Ycqd YsF Yn2.
Proof. unfold Ycqd;repeat first[apply Ycqs|apply Ycqq;[reflexivity|vm_compute;reflexivity|]|apply Ycqr;[reflexivity|]]. Qed.
End QiW.
Module QaXn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qam QN QT QU QQ QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ QaB QaZ Qdh QaM Qaj QaX QU Qda QaY QaXl QcB QaXk.
Import extra.
Import QHh Qbj QpL QaN Qam.
Definition Ycqv:=match find_binding(strlit "tmp")YyA with Some p=>p|_=>panLang.Skip end.
Definition Ycqw:=match Ycqv with|DecCall _ _ _ _(Seq _(Seq _(Seq _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition Ycqx:=match Ycqw with Seq _(Seq q _)=>q|_=>panLang.Skip end.
Example validation_digest_checks:framed(strlit "mark")Ycqx=true.
Proof. vm_compute;auto. Qed.
Theorem Ycqy {F}(s t:state 64 F)hp fp sp st pad frontier tmp mark ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s st pad frontier ->Ya s(strlit "tmp")tmp ->Ya s(strlit "mark")mark ->w2n tmp+32<=dimword 64 ->evaluate(Ycqw,s)=(Some(panSem.Return ret),t) ->YaH t mark fp sp/\Yb5 t st pad frontier/\ forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(YaG(discard "header_hash"[loc "parent";loc "tmp"])_ s t ret eq_refl Run)as(u&Hash&Rest).
destruct(Ycqf s u(loc "parent")(loc "tmp")hp fp sp st pad frontier tmp M P O Sc Tmp Fit Hash)as(Pu&Su&Words).
destruct(YaG Ycqx _ u t ret eq_refl Rest)as(v&Cmp&After).
destruct(YaG(discard "heap_release"[loc "mark"])_ v t ret eq_refl After)as(r&Release&Exit).
destruct(YPm _ _ _ _ _ _ _ Exit)as(_&End).
apply YbW5 in End;subst t.
assert(C:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(proj1 M))).
destruct(Ydh u v(Some(strlit "eq")) (strlit "memeq")_ Cmp)as(pc&ls&sh&val&mid& (vs&_&L&_) &Eval&Frame&_).
rewrite C in L.
pose proof(YcqZ(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ C Eval)as Data.
assert(Same:Yx v=Yx u)by(exact(eq_trans(f_equal(@Yx F)Frame)Data)).
assert(Mv:Ya v(strlit "mark")mark)by(unfold Ya;rewrite(Ybg _ _ validation_digest_checks _ _ _ Cmp Logic.I),(proj1(Yy4 _ _ _ _ Hash));exact Mark).
destruct(YbVx _ _ mark(eq_trans(evaluate_code_invariant _ _ _ _ Cmp)C)Mv Release)as(_&Mem&Gr).
pose proof(f_equal fst Same)as Vm;pose proof(f_equal snd Same)as Vg;change(memory v=memory u)in Vm;change(globals v=globals u)in Vg.
destruct Pu as(_&Fp&Sp);destruct Su as(St&Pad&Geom).
split;[unfold YaH;change(globals(empty_locals r))with(globals r);rewrite Gr,Vg,!FLOOKUP_UPDATE;auto|split].
- unfold Yb5;change(globals(empty_locals r))with(globals r);rewrite Gr,Vg,!FLOOKUP_UPDATE;auto.
- intros a A B D;change(memory r a=memory s a);rewrite Mem,Vm;auto.
Qed.
End QaXn.
Module QaXo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ QaB QaZ QaM Qaj QaX QU Qda QaY QcB QaXk.
Import extra.
Import Qbj QaXn.
Definition Ycqz:=match Ycqv with DecCall _ _ _ _(Seq _(Seq _ p))=>p|_=>panLang.Skip end.
Definition Ycr0:=match Ycqz with Seq c _=>c|_=>panLang.Skip end.
Lemma Ycr1 {F} g p eid arg(s t:state 64 F):evaluate(If g(Seq p(Raise eid arg))panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|];try discriminate.
destruct(negb _);[intro Run;destruct(Ya5 _ _ _ _ Run)as(u&_&Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(FLOOKUP _ _),(eval u arg);try discriminate Bad;destruct(_&&_)%bool;discriminate Bad|rewrite(evaluate_eqn panLang.Skip);intro E;injection E as<-;reflexivity].
Qed.
Lemma Ycr2 {F} g eid arg tail(s t:state 64 F)ret:evaluate(Seq(If g(Seq(discard "heap_release"[loc "mark"])(Raise eid arg))panLang.Skip)tail,s)=(Some(panSem.Return ret),t) ->evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intro E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If _ _ _,s))as[[res|]u]eqn:B.
- injection E as -> ->;rewrite(evaluate_eqn(If _ _ _))in B;cbn[evaluate_body]in B.
destruct(eval s g)as[[[w]| |]|];try discriminate B.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip)in B;discriminate B].
destruct(YaG(discard "heap_release"[loc "mark"])_ _ _ _ eq_refl B)as(z&_&Bad).
rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(FLOOKUP _ _),(eval z arg);try discriminate Bad;destruct(_&&_)%bool;discriminate Bad.
- apply Ycr1 in B;subst;exact E.
Qed.
Theorem Ycr3 {F}(s t:state 64 F)hp fp sp st pad frontier tmp mark ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s st pad frontier ->Ya s(strlit "tmp")tmp ->Ya s(strlit "mark")mark ->w2n tmp+32<=dimword 64 ->evaluate(Ycqz,s)=(Some(panSem.Return ret),t) ->YaH t mark fp sp/\Yb5 t st pad frontier/\ forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(YaG Ycr0 _ s t ret eq_refl Run)as(u&Cmp&Rest).
pose proof(Ycr2 _ _ _ Ycqw u t ret Rest)as Tail.
destruct(Ydh s u(Some(strlit "eq")) (strlit "memeq")_ Cmp)as(pc&ls&sh&val&mid& (vs&_&L&_) &Eval&Frame&Loc).
rewrite(proj1 M)in L.
pose proof(YcqZ(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock s))mid _(proj1 M)Eval)as Data.
assert(Same:Yx u=Yx s)by(exact(eq_trans(f_equal(@Yx F)Frame)Data)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gr;change(memory u=memory s)in Mem;change(globals u=globals s)in Gr.
destruct(Ycqy u t hp fp sp st pad frontier tmp mark ret(YI _ _ _ _ Cmp M)ltac:(unfold YaH;rewrite Gr;exact P)O ltac:(unfold Yb5;rewrite Gr;exact Sc)ltac:(unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Tmp)ltac:(unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Mark)Fit Tail)as(A&B&W).
split;[exact A|split;[exact B|intros;rewrite W by assumption;rewrite Mem;reflexivity]].
Qed.
End QaXo.
Module QaXp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ QJ QaA Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ Qaa QaB QaM QaX QU Qda Qa4 QaY QcB.
Import extra.
Import QaXn QaXo Qbe QvV QaGG QgF QaQ Qfe.
Definition Ycr4:=match Ycqv with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition Ycr5:prog 64:=discard "keccak256"[loc "tmp";Const(n2w 1);Op asm.Add[loc "tmp";Const(n2w 32)]].
Definition Ycr6:=List.map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"].
Example empty_hash_keys key:List.In key Ycr6 ->call_global_check key(preserves_key key 8)Ycr5=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
Theorem Ycr7 {F}(s t:state 64 F)hp fp sp st pad frontier tmp mark ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s st pad frontier ->Ya s(strlit "tmp")tmp ->Ya s(strlit "mark")mark ->w2n tmp+64<=dimword 64 ->evaluate(Ycr4,s)=(Some(panSem.Return ret),t) ->YaH t mark fp sp/\Yb5 t st pad frontier/\ forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n tmp ->memory t a=memory s a.
Proof.
intros M P O Sc Tmp Mark Fit Run.
destruct(YdO _ _ s t ret(fun a b v R=>Y40(StoreByte(loc "tmp")(Const(n2w 192)))eq_refl a b _ R)Run)as(u&Store&Rest).
destruct(YaG Ycr5 Ycqz u t ret eq_refl Rest)as(v&Hash&Tail).
destruct(YG3(loc "tmp")_ s u tmp(w2n tmp)1 Tmp ltac:(lia)Store)as(Lu&Gu&Byte).
assert(Mu:mapped u)by exact(YI _ _ _ _ Store M).
assert(Mv:mapped v)by exact(YI _ _ _ _ Hash Mu).
assert(Keys:forall key,List.In key Ycr6 ->FLOOKUP(globals v)key=FLOOKUP(globals s)key)by(intros key K;rewrite(YbU key _(@Qa4.YbM F key 8)Ycr5(empty_hash_keys key K)u v _(proj1 Mu)Hash),Gu;reflexivity).
assert(Pv:YaH v hp fp sp)by(unfold YaH;rewrite !Keys by(simpl;auto);exact P).
assert(Sv:Yb5 v st pad frontier)by(unfold Yb5;rewrite !Keys by(simpl;auto 6);exact Sc).
assert(Lv:locals v=locals s)by(exact(eq_trans(Yil _ _ _ _ Hash)Lu)).
destruct(Ycr3 v t hp fp sp st pad frontier tmp mark ret Mv Pv O Sv ltac:(unfold Ya;rewrite Lv;exact Tmp)ltac:(unfold Ya;rewrite Lv;exact Mark)ltac:(lia)Tail)as(A&B&W).
split;[exact A|split;[exact B|]];intros a High Low Old;rewrite W by assumption.
transitivity(memory u a);[|apply Byte;left;exact Old].
destruct Sc as(St&Pad&As&Ap&Gap&Room).
set(out:=(tmp+n2w 32)%w).
assert(Pos:w2n out=w2n tmp+32)by(unfold out;apply Yq;lia).
assert(Tu:Ya u(strlit "tmp")tmp)by(unfold Ya;rewrite Lu;exact Tmp).
apply(Ybwz u v(loc "tmp")(Const(n2w 1))(Op asm.Add[loc "tmp";Const(n2w 32)])st pad out 1(proj1 Mu)ltac:(rewrite Gu;exact St)ltac:(rewrite Gu;exact Pad) (Ybj _ _ _ _ Tu)eq_refl ltac:(vm_compute;reflexivity)As Ap ltac:(pose proof(w2n_lt pad);lia)ltac:(pose proof(w2n_lt frontier);lia)ltac:(lia)Hash(Yjx a(memory u a))).
- unfold YzR,YiR,Yok;cbn[cells Yjx];repeat split;intros b ->;lia.
- reflexivity.
Qed.
End QaXp.
Module QaXq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad QN QT QU QQ QJ Qak Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ Qad QaB Qdh QaM QaX QU Qa4 QcB Qiw.
Import extra.
Import Qex QaXp Qgh Qak Qax.
Definition Ycr8:=match find_binding(strlit "mark")YyA with Some p=>p|_=>panLang.Skip end.
Theorem Ycr9 {F}(s t:state 64 F)hp fp sp st pad frontier ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s st pad frontier ->evaluate(Ycr8,s)=(Some(panSem.Return ret),t) ->YaH t hp fp sp/\Yb5 t st pad frontier/\ forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M P O Sc Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&mark&z&last&_&L&Read&Body& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)YPK L)as ->.
destruct(YmR(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark(proj1 P)Read)as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&alloc&ps&sh&val&mid&end_&Args&Find&Allocate&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;change(code marked)with(code s)in Find;rewrite(proj1 M)in Find.
destruct(YAE _ _ _ _(dec_clock marked)mid hp fp sp val(proj1 M)P O Find Allocate)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YI _(set_locals ps(dec_clock marked))_ _ Allocate M).
assert(Tmp:Ya b(strlit "tmp")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mark:Ya b(strlit "mark")hp)by(unfold b,marked,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Sb:Yb5 b st pad frontier).
{ destruct Sc as(St&Pad&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid); [rewrite(Qa4.YbM(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ Find(set_locals ps(dec_clock marked))mid _(proj1 M)Allocate);exact St|rewrite(Qa4.YbM(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ Find(set_locals ps(dec_clock marked))mid _(proj1 M)Allocate);exact Pad]. }
set(next:=Yac hp(n2w 64))in*;change(w2n hp+64<=w2n next)in Fit.
destruct(Ycr7 b end_ next fp sp st pad frontier hp hp ret Mb Pm Om Sb Tmp Mark ltac:(pose proof(w2n_lt next);lia)Tail)as(A&B&W).
split;[exact A|split;[exact B|]];intros a High Low;change(memory end_ a=memory s a);rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaXq.
Module QaXr.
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
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ QaM QaX.
Import extra.
Import Qfc Qab Qqb.
Definition YcrA f:=bool_decide(f=strlit "u256_to_digits") ||bool_decide(f=strlit "digits_divmod").
Definition YRz(p:prog 64):=match p with panLang.Primitive _ _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Lemma YcrB {F} root(start:state 64 F)P p:YRz p=true ->YHg root start P p.
Proof. destruct p;try discriminate;intros _ s t r R E Good Init;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;try solve[injection E as<- <-;exact Init];destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as<- <-;exact Init. Qed.
Fixpoint fees_checked(depth:nat)(f:mlstring):bool:=if YcrA f||bool_decide(f=strlit "trap_with")then true else match depth with O=>false|S d=>match FLOOKUP Yi f with Some(_,(p,_))=>checked_frame_control YRz(fees_checked d)p|None=>false end end.
Definition digest_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "mark") &&bool_decide(f=strlit "heap_mark")|_=>false end.
Lemma YcrC {F} root(start:state 64 F)P d:code start=Yi ->Yyp root start P YcrA ->Yyp root start P(fees_checked d).
Proof.
intros C Writes;induction d as[|d IH];intros f vs p ls rt Safe L;cbn[fees_checked]in Safe;destruct(YcrA f||bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply Bool.orb_true_iff in Leaf as[W|T];[exact(Writes _ _ _ _ _ W L)|apply bool_decide_spec in T;subst f;unfold lookup_code in L;rewrite YPi in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t ret R Run;exact(False_rect _(YRb _ _ _ Run))].
- discriminate Safe.
- destruct(FLOOKUP Yi f)as[[args[b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
intros s t ret R Run;exact(YNH root start P C YRz(fees_checked d)IH(YcrB root start P)b Safe s t _ R Run Logic.I).
Qed.
End QaXr.
Module QaXs.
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
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ QaB Qbl QaM QaX.
Import extra.
Import Qfc Qaf Qab Qqb QaXq QaXr.
Lemma YcrD {F} (root:prog 64)(start:state 64 F)P:code start=Yi ->Yyp root start P YcrA ->forall target u p s,caller_path digest_mark target u p s ->reached root start p s ->checked_frame_control YRz(fees_checked 9)(before_mark digest_mark p)=true ->P(Yj s) ->P(Yj u).
Proof.
intros C Writers target u p s Path;induction Path;intros Reach Safe Initial;[exact Initial| | |].
- apply IHPath;[eapply reached_child;[exact Reach|eapply dec_run;eassumption]| |exact Initial].
cbn[before_mark]in Safe;rewrite H in Safe;exact Safe.
- cbn[before_mark]in Safe;rewrite H in Safe;cbn[checked_frame_control YRz]in Safe;apply andb_true_iff in Safe as(A&B).
apply IHPath;[eapply reached_child;[exact Reach|eapply seq_right_run;eassumption]|exact B|].
eapply(YNH root start P C YRz(fees_checked 9) (YcrC root start P 9 C Writers)(YcrB root start P)a A s mid None);[eapply reached_child;[exact Reach|apply seq_left_run]|exact H0|exact Logic.I|exact Initial].
- cbn[before_mark]in Safe;rewrite H in Safe;cbn[checked_frame_control YRz]in Safe;apply andb_true_iff in Safe as(A&B).
apply IHPath;[eapply reached_child;[exact Reach|eapply continuation_run;eassumption]|exact B|].
destruct H0 as(vs&Args&L&Cl);pose proof(YN _ _ C _ _ Reach)as Code;rewrite Code in L.
eapply(YcrC root start P 9 C Writers f vs pc ls rt A L(set_locals ls(dec_clock s))mid v);[eapply reached_child;[exact Reach|eapply bound_run with(rt:=rt);exists vs;rewrite Code;repeat split;assumption]|exact H1|exact Initial].
Qed.
Example installed_header_fee_prefix:prefix_target digest_mark[]YyA=Some Ycr8/\ checked_frame_control YRz(fees_checked 9)(before_mark digest_mark YyA)=true.
Proof. vm_compute;auto. Qed.
End QaXs.
Module QaXt.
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
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ QaM QaX Qa4.
Import extra.
Import Qab Qqb.
Import ProtectedGlobal Qa4.
Lemma YcrE key:List.In key[strlit "keccak_st";strlit "keccak_pad"] ->call_global_check key(preserves_key key 14)(Yh guestFn_is_valid_versioned_hashes)=true.
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
End QaXt.
Module Qjg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad QN QT QU QQ Qac QG QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaI QaP.
Open Scope N_scope.
Import QbN QaQ QaS Qad QcA QeT QaM Qaj QaX QU Qda Qa4 QaY Q71 QaXl QcB QaXk Qiw Qac.
Import extra.
Import Qag QnI QY ProtectedGlobal Qan QhL QaXm QiW QcN Qai QCl QaI.
Theorem YcrF {F}(start s sys:state 64 F)hdr lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YqJ s ->reached YqJ s(Yh guestFn_process_unchecked_system_transaction)sys ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->exists t,reached QG.entry_call start YsF t/\reached YqJ s YsF t/\reached YsF t(Yh guestFn_process_unchecked_system_transaction)sys/\ YZ t/\YaJ(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) /\YcO t hdr.
Proof.
intros M Base At Sys(floor&Ptr&Low&Cap)Tab Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ycqt F s sys(proj1 Ms)Sys)as(t&Path&End).
assert(To:reached YqJ s YsF t).
{ destruct Path as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&q5&t5&_&E5&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(Ycqo start s lower M Base Prior Saved At ltac:(pose proof(Yas _ _ _ _ Sys);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(Ycqn start s M Base At)as Scratch.
destruct allocated_hash_route as(U&Slot&Check&Pure).
pose proof(YnB _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(Ymq[seq_second;binding_tail;seq_second;seq_second]Ycqi _ _ _ _ _ YsF s b U(proj1 Ms)Al)as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YAE _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YI _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb5 b YcZ YcY YG).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid); [rewrite(Qa4.YbM(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa4.YbM(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yac hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(Ycqf b u(loc "hdr")(loc "bh")next fp sp YcZ YcY YG hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]Ycqi Ycqh YsF)by(exact(proj2(proj2 U))).
pose proof(YI _ _ _ _ Hash Mb)as Mu.
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yx t=Yx u)by(rewrite<-Mg;exact(YgH _ YcqZ _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
exists t;split;[exact(reached_trans _ _ _ _ _ _ At To)|split;[exact To|split;[exact End|split]]].
- exists next,fp,sp;split;[unfold YaH;rewrite Gt;exact Pu|exact Om].
- split.
+exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]].
+split;[exact Si|split;[exact Keep|]].
apply(YqT s t hdr hdr Tab(N.le_refl _));[|rewrite(proj2(path_mapped _ _ _ _ Ms To));exact(eq_sym(proj2 Ms))|exact Keep].
rewrite Gt;transitivity(FLOOKUP(globals b)(strlit "bs")).
*exact(Yao _ _(proj1 block_pointer_after_init)(discard "header_hash"[loc "hdr";loc "bh"],b)(proj1 Mb)eq_refl _ _ Hash).
*change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
exact(Qa4.YbM(strlit "bs")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run).
Qed.
Theorem YcrG {F}(start s sys:state 64 F)hdr lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YqJ s ->reached YqJ s(Yh guestFn_process_unchecked_system_transaction)sys ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->exists t,reached QG.entry_call start YsF t/\reached YsF t(Yh guestFn_process_unchecked_system_transaction)sys/\ YZ t/\YaJ(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) /\YcO t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(YcrF start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)as(t&Reach&_&Path&Arenas&Credit&Si&Keep&Table).
exists t;exact(conj Reach(conj Path(conj Arenas(conj Credit(conj Si(conj Keep Table)))))).
Qed.
Theorem YcrH {F}(start s sys:state 64 F)hdr lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YqJ s ->reached YqJ s(Yh guestFn_process_unchecked_system_transaction)sys ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->exists t,reached QG.entry_call start YsF t/\reached YsF t(Yh guestFn_process_unchecked_system_transaction)sys/\ YZ t/\YaJ(w2n hdr)(globals t) /\YcO t hdr.
Proof.
intros M Base At Sys Floor Tab Prior Saved Cut.
destruct(YcrG start s sys hdr lower M Base At Sys Floor Tab Prior Saved Cut)as(t&Reach&Path&Arenas&Fw&_&_&Result);exists t;auto 8.
Qed.
End Qjg.
Module Qjh.
Import Qan QbN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QQ Qac QG QJ Qak Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QbN QaQ QaS QaB QcA QeT QaM Qaj Qdb QaX Q71 QaXk Qac.
Import extra.
Import Qag QnI QY ProtectedGlobal QiW QcN.
Theorem YcrI {F}(start b sys:state 64 F)hdr:mapped start ->reached QG.entry_call start YsF b ->reached YsF b(Yh guestFn_process_unchecked_system_transaction)sys ->YZ b ->YaJ(w2n hdr)(globals b) ->YcO b hdr ->exists s,reached QG.entry_call start Yn2 s/\reached YsF b Yn2 s/\reached Yn2 s(Yh guestFn_process_unchecked_system_transaction)sys/\ YZ s/\YaJ(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\YcO s hdr.
Proof.
intros M V Sys(hp&fp&sp&Ptr&Order) (floor&Hp&Low&High)Table;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(Ycqu F b sys(proj1 Mb)Sys)as(s&Steps&End).
assert(To:reached YsF b Yn2 s).
{ destruct Steps as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct count_validation_path as(_&U&Slot&Spine&Pure).
pose proof(YnB _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Ymq[seq_second;seq_second;seq_second] (Ylo "validate_header")_ _ _ _ _ Yn2 b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yal b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Init:YcqS entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(Ycqa entry entry mid hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&Gr&Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YI _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ylo "validate_header")Ycqe Yn2)by(exact(proj2 U)).
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yx s=Yx mid)by(rewrite<-Mg;exact(YgH no_reads Yh3 _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists s;split;[exact(reached_trans _ _ _ _ _ _ V To)|split;[exact To|split;[exact End|split]]].
- exists fin,fp,sp;split;[unfold YaH;rewrite Gl;exact Pf|exact Ofn].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[exact Si|split;[intros;rewrite Mem;apply Cells;lia|]].
apply(YqT b s hdr hdr Table(N.le_refl _));[|rewrite(proj2(path_mapped _ _ _ _ Mb To));exact(eq_sym(proj2 Mb))|intros;rewrite Mem;apply Cells;lia].
rewrite Gl;exact(Yao _ _(proj1 block_pointer_after_init)(Yh guestFn_is_valid_versioned_hashes,entry)(proj1 Mb)eq_refl _ _ Run).
Qed.
Theorem YcrJ {F}(start b sys:state 64 F)hdr:mapped start ->reached QG.entry_call start YsF b ->reached YsF b(Yh guestFn_process_unchecked_system_transaction)sys ->YZ b ->YaJ(w2n hdr)(globals b) ->YcO b hdr ->exists s,reached QG.entry_call start Yn2 s/\reached Yn2 s(Yh guestFn_process_unchecked_system_transaction)sys/\ YZ s/\YaJ(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\YcO s hdr.
Proof.
intros M V Sys Arenas Floor Tab.
destruct(YcrI start b sys hdr M V Sys Arenas Floor Tab)as(s&Reach&_&Path&A&Credit&Si&Keep&Table).
exists s;exact(conj Reach(conj Path(conj A(conj Credit(conj Si(conj Keep Table)))))).
Qed.
Theorem YcrK {F}(start b sys:state 64 F)hdr:mapped start ->reached QG.entry_call start YsF b ->reached YsF b(Yh guestFn_process_unchecked_system_transaction)sys ->YZ b ->YaJ(w2n hdr)(globals b) ->YcO b hdr ->exists s,reached QG.entry_call start Yn2 s/\reached Yn2 s(Yh guestFn_process_unchecked_system_transaction)sys/\ YZ s/\YaJ(w2n hdr)(globals s) /\YcO s hdr.
Proof.
intros M V Sys A Floor Tab.
destruct(YcrJ start b sys hdr M V Sys A Floor Tab)as(t&Reach&Path&Arenas&Fw&_&_&Result);exists t;auto 8.
Qed.
End Qjh.
Module Qjt.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QcN Qac QhI Qar Qjs Qjg Qjh QhL QaB QgP.
Theorem YcrL input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists s hdr,reached QG.entry_call start Yn2 s/\reached Yn2 s(Yh guestFn_process_unchecked_system_transaction)sys/\ YZ s/\YaJ(w2n hdr)(globals s) /\YcO s hdr.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcpB input ctxt s0 k sys D Sys)as(h&hdr&ret&fin&Bind&At&End&Floor&Produce).
specialize(Produce lower Cut Prior Saved).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
change(reached(Seq panLang.Skip YqJ)out(Yh guestFn_process_unchecked_system_transaction)sys)in End.
destruct(Ycoo panLang.Skip YqJ out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s&Skip&Hit&Next).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YcrH start out sys hdr lower M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit)Next Floor Produce Prior Saved Cut)as(v&Visit&Rest&Av&Fv&Tv).
destruct(YcrK start v sys hdr M Visit Rest Av Fv Tv)as(last&Reach&Tail&A&F&T).
exists last,hdr;auto 8.
Qed.
End Qjt.
Module QNx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ Qqb.
Open Scope N_scope.
Import lemmas.
Import extra.
Import QxR.
Section Workspace.
Context {F:Type} (root:prog 64) (start:state 64 F) (ws:N).
End Workspace.
End QNx.
Module QaXu.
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
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ QaM QaX Qa4.
Import extra.
Import Qab Qqb QaXr QaXp.
Example digit_writer_keys f key:YcrA f=true ->List.In key Ycr6 ->preserves_key key 9 f=true.
Proof. unfold YcrA;intros A K;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst;destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
End QaXu.
Module QB2.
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
Import QN QT QQ QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG.
Import Qha QgV QY Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB QeZ Qag Qfn Qy7 Qdq QHZ Qbm QIi QIj QIt QfX QaM QcB.
Import Qdf Qfq Qac Qdn QaVv QeI.
Theorem YcrM {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists bs ws,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals t)Yiu=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Proof.
intros M Base Zero Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yhh _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(YclA start u YRl M Base Zero eq_refl Visit)as(ws&W&bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaG(Ymm(strlit "bs")80)YB7 u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytu u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YsJ _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YB7,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(Yao _ _ workspace_table_checked(YB7,mid)(proj1(YI _ _ _ _ Alloc Mu))eq_refl _ _ Init);cbn[snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.
End QB2.
Module QcY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qbd QbW QbG Qg8 QaA Qak QQ QaW Qdi QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdf QB2 Qmf QeI Qbd QaW QbW QaB.
Definition YcrN {F}(s:state 64 F):=exists bs ws,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)Yiu=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Theorem YcrO input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->YcrN st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yev<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkD _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcrM start _ _ _ M(Yaa _ _ _ D) (YHD _ _ D)E Run).
Qed.
Example validation_after_init_checked:forallb(cut_entry Yeg(Ylo "validate_header")YP4)(functions guestAst)=true/\ YfA Yeg(Ylo "validate_header")YP4 QG.entry_call=true/\ YfA Yeg(Ylo "validate_header")YP4 Yn2=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcrP input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yn2 s ->YcrN s.
Proof.
intros D start Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct validation_after_init_checked as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcrO input ctxt s0 k st D Reach)as(bs&ws&B&W&Room).
pose proof(YN _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B|].
split;[rewrite(proj2(Yaf _ _ workspace_table_checked Yev st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End QcY.
Module QaXv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QcN.
Lemma YcrQ {F}(s t:state 64 F)(bs hp next:word 64):YcO s hp ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YcO t next.
Proof.
intros(owner&tab&B& (D&Slot) &Low&Gap&Fit&Empty)Ptr Grow G Dom Mem;rewrite Ptr in B;injection B as<-.
exists bs,tab;split;[rewrite G;exact Ptr|split;[split;[rewrite Dom;exact D|unfold Yl;rewrite Mem;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yl;rewrite Mem;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QaXv.
Module Qjn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QQ Qac QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ QaS QaB QaM QfX QaX Qa4 QcB Qac.
Import extra.
Import Qfc Qab Qqb QaXq QaXr Qaf QaXp QaXu QaXv QcN Qan QnI Qag QaXs.
Definition YcrR {F}(s:state 64 F)(ws:word 64):=forall f(vs:list(panSem.v 64))pc ls sh,YcrA f=true ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->forall u v rv,reached YyA s pc u ->evaluate(pc,u)=(Some(panSem.Return rv),v) ->forall a,w2n ws+640<=w2n a ->memory v a=memory u a.
Theorem YcrS {F}(s t:state 64 F)(hdr:word 64)ws hp fp sp ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->w2n hdr<=w2n hp ->Yb5 s YcZ YcY YG ->YcrR s ws ->evaluate(YyA,s)=(Some(panSem.Return ret),t) ->YaJ(w2n hdr)(globals t) /\forall a,w2n ws+640<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Proof.
intros M Ptr Order Floor S Writes Run.
set(I:=fun u:state 64 F=>YaH u hp fp sp/\Yb5 u YcZ YcY YG/\ forall a,w2n ws+640<=w2n a ->w2n a+8<=w2n hdr ->memory u a=memory s a).
assert(Writers:Yyp YyA s I YcrA).
{ intros f vs pc ls sh H L u v val R E(P&Sc&Old).
assert(Keys:forall key,List.In key Ycr6 ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)by(intros key K;exact(Qa4.YbM key 9 f(digit_writer_keys f key H K)vs pc ls sh L u v _(YN _ _(proj1 M)_ _ R)E)).
unfold I,YaH,Yb5 in*;change(globals(Yj v))with(globals v).
rewrite !Keys by(simpl;auto 6);split;[exact P|split;[exact Sc|]].
intros a Low High;change(memory v a=memory s a);rewrite(Writes _ _ _ _ _ H L _ _ _ R E a ltac:(lia));exact(Old _ Low High). }
destruct installed_header_fee_prefix as(Route&Check).
destruct(Yhh _ _ _ _ Route _ _ _ _ _(reached_root YyA s)Run)as(u&last&Path&Reach&_&End).
destruct(YcrD YyA s I(proj1 M)Writers _ _ _ _ Path(reached_root _ _)Check ltac:(unfold I;auto 6))as(Pu&Su&Old).
destruct(Ycr9 u last hp fp sp _ _ _ ret(path_mapped _ _ _ _ M Reach)Pu Order Su End)as(Pl&Sc&Keep).
destruct(YsJ _ _ _ _ _ Path _ _ End)as(z&Body&Data);rewrite Run in Body;injection Body as<-.
pose proof(f_equal snd Data)as G;change(globals t=globals last)in G.
pose proof(f_equal fst Data)as Mem;change(memory t=memory last)in Mem.
split;[exists hp;rewrite G;split;[exact(proj1 Pl)|split;[exact Floor|exact(proj1(proj2 Order))]]|].
intros a A Above U;rewrite Mem,Keep by lia;exact(Old a A U).
Qed.
Theorem YcrT {F}(s t:state 64 F)hdr bs ws hp fp sp ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->w2n hdr<=w2n hp ->Yb5 s YcZ YcY YG ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n ws+640<=w2n bs ->YcO s hdr ->YcrR s ws ->evaluate(YyA,s)=(Some(panSem.Return ret),t) ->YaJ(w2n hdr)(globals t) /\YcO t hdr.
Proof.
intros M Ptr Order Floor S B Room Tab Writes Run.
destruct(YcrS s t hdr ws hp fp sp ret M Ptr Order Floor S Writes Run)as(H&Keep).
split;[exact H|apply(YcrQ s t bs hdr hdr Tab B(N.le_refl _))].
- exact(Yao _ _(proj1 block_pointer_after_init)(YyA,s)(proj1 M)eq_refl _ _ Run).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- destruct Tab as(bs' &tab&B' &Slot&Base&_);rewrite B in B';injection B' as<-.
intros a A U;apply Keep;lia.
Qed.
End Qjn.
Module QiO.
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
Import QaM Qwt Qav Qbs Qan QmQ QcB Qmo QG Qlc.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import Qu3 Qan QmQ QcB QaB QCl Quj.
Definition YcrU:=Ylo "validate_header".
Example early_validation_exclusion:forallb(YaD YcrU YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcrV {F} a b(s u:state 64 F):code s=Yi ->YcrU(Seq a b)=false ->excludes_site YcrU YL6 a=true ->reached(Seq a b)s Yn2 u ->exists t,evaluate(a,s)=(None,t) /\reached b t Yn2 u.
Proof.
intros C Off Clean Path;destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[rewrite Eq in Off;discriminate Off|].
inversion Edge;subst;[pose proof(YaR _ _ early_validation_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem YcrW {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Yn2 u ->Yb5 u YcZ YcY YG.
Proof.
intros M Base Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x Yn2 u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YcrV YgO _ entry u C eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YcrV YnI _ a u Ca eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YcrV Yn3 _ b u Cb eq_refl eq_refl T2)as(c&Sponge&T3).
exact(YbLQ entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End QiO.
Module QaXw.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ Qdi QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QcN Qbs Qac Qak QeV QhI QaB Qjt Qjn QcY QiO QeI QaA.
Theorem YcrX input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists en out hdr ws,reached QG.entry_call start YyA en/\FLOOKUP(globals en)Yiu=Some(ValWord ws) /\ reached QG.entry_call start Ypi out/\reached Ypi out(Yh guestFn_process_unchecked_system_transaction)sys/\ (YcrR en ws ->YaJ(w2n hdr)(globals out) /\YcO out hdr).
Proof.
intros D start Sys Cut Prior Saved.
destruct(YcrL input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&Visit&Next& (hp&fp&sp&P&O) & (floor&Ptr&Low&High) &T).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YcrP input ctxt s0 k s D Visit)as(bs&ws&B&W&Room).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YcrW start s M(Yaa _ _ _ D)Visit)as Sc.
change(reached(Seq YKf Ypi)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaR _ _(proj1 header_excludes_system)YKf _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YKf,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YyA,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YyA en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Normal)]]. }
eexists en,_,hdr,ws;split;[exact At|split;[exact W|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
intro Words;exact(YcrT en mid hdr bs ws hp fp sp rv Ms P O Low Sc B Room T Words Body).
Qed.
End QaXw.
Module QMf.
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
Import QT QaM QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QFw QbX.
Definition YcrY:=match Ya7X with Seq(If(Cmp _(panLang.Load _ a)_)_ _)_=>a|_=>Const(n2w 0)end.
End QMf.
Module QNs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QN QU QaN Qaj QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcrZ {F} key limit p:=forall(s t:state 64 F)base r,mapped s ->Ya s key base ->w2n base+limit<dimword 64 ->evaluate(p,s)=(r,t) ->forall a,w2n a<w2n base ->memory t a=memory s a.
Fixpoint lower_check key(leaf:prog 64->bool) (pure:mlstring->bool) (p:prog 64) :=if leaf p then true else match p with|Seq h t=>framed key h&&lower_check key leaf pure h&&lower_check key leaf pure t|If _ a b=>lower_check key leaf pure a&&lower_check key leaf pure b|Dec k _ _ t=>negb(bool_decide(key=k)) &&lower_check key leaf pure t|DecCall k _ f _ t=>negb(bool_decide(key=k)) &&pure f&&lower_check key leaf pure t|_=>false end.
Lemma Ycra {F} key limit leaf pure: (forall p,leaf p=true ->@YcrZ F key limit p) -> @read_env F pure ->forall p,lower_check key leaf pure p=true ->@YcrZ F key limit p.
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
rewrite(IHp2 Last u t base _(YI _ _ _ _ H M)ltac:(unfold Ya;rewrite(Ybg _ _ Slot _ _ _ H Logic.I);exact K)Room E a Low);exact Mem.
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
End QNs.
Module QNR.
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
Import QT QN QU QfV QFp QNs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition pt:=strlit "pt".
Definition Ycrb:prog 64:=Call(Some(None,None)) (strlit "ec_set_infinity") [Var Local pt].
Lemma Ycrc {F}:@YcrZ F pt 95 Ycrb.
Proof.
intros s t base r M K Room E a Low.
unfold Ycrb in E;rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval]in E.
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
pose proof(Yc27 _ child u base o(or_introl eq_refl)M P ltac:(lia)H a Low)as Keep.
destruct o as[res|];[destruct res|];try destruct(negb _);injection E as<- <-;exact Keep.
Qed.
Definition Ycrd(p:prog 64):=match p with|Call(Some(None,None))f[Var Local k]=>bool_decide(f=strlit "ec_set_infinity") &&bool_decide(k=pt) |_=>false end.
Lemma Ycre p:Ycrd p=true ->p=Ycrb.
Proof.
destruct p;cbn[Ycrd];try discriminate.
destruct o as[[[dest|][handler|]]|];try discriminate.
destruct l as[|x[|y ys]];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intro H;apply andb_true_iff in H as(A&B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Definition Ycrf(p:prog 64):bool:=stores_at_offsets pt 95 p|| (Ycrd p||arithmetic_body(arithmetic_function 5)p).
Lemma Ycrg {F} p:Ycrf p=true ->@YcrZ F pt 95 p.
Proof.
unfold Ycrf;intros H;apply Bool.orb_true_iff in H as[Stores|Other].
- exact(Yc25 pt 95 p Stores).
- apply Bool.orb_true_iff in Other as[I|Pure].
+apply Ycre in I;subst p;apply Ycrc.
+intros s t base r M K Room E a Low.
exact(f_equal(fun x=>fst x a) (YVf _(@Yt3 F 5)_ Pure _ _ _(proj1 M)E)).
Qed.
Theorem Ycrh {F}:@YcrZ F pt 95(Yh guestFn_ec_double).
Proof.
apply(Ycra pt 95 Ycrf(arithmetic_function 5) (@Ycrg F) (@Yt3 F 5)).
vm_compute;reflexivity.
Qed.
End QNR.
Module QEw.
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
Import QT QN QU QfV QFp QNs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QNR.
Definition Ycri {F} f:=forall(base:word 64)vs body ls sh,lookup_code Yi f(ValWord base::vs)=Some(body,(ls,sh)) ->FLOOKUP ls pt=Some(ValWord base) /\ @YcrZ F pt 95 body.
Lemma Ycrj {F} key f es: @Ycri F f -> @YcrZ F key 95(Call(Some(None,None))f(Var Local key::es)).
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
Lemma Ycrk f params(b:prog 64)rt:FLOOKUP Yi f=Some(params,(b,rt)) ->forall(vs:list(v 64))body ls sh,lookup_code Yi f vs=Some(body,(ls,sh)) ->body=b/\ ls=(FEMPTY|++list.ZIP(List.map fst params,vs)).
Proof.
intros D vs body ls sh L;unfold lookup_code in L;rewrite D in L.
match type of L with(if ?test then _ else _)=_=>destruct test end;[injection L as<- <- <-;auto|discriminate].
Qed.
Definition Ycrl f:=bool_decide(f=strlit "ec_double") ||bool_decide(f=strlit "ec_set_affine").
Lemma Ycrm {F} f:Ycrl f=true ->@Ycri F f.
Proof.
intros Ok base vs body ls sh L;apply Bool.orb_true_iff in Ok as[Double|Affine].
- apply bool_decide_spec in Double;subst f.
assert(D:FLOOKUP Yi(strlit "ec_double")=Some([(pt,One)],(Yh guestFn_ec_double,One)))by(vm_compute;reflexivity).
destruct(Ycrk _ _ _ _ D _ _ _ _ L)as(-> & ->).
split;[destruct vs;cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|apply Ycrh].
- apply bool_decide_spec in Affine;subst f.
set(wide:=Comb[One;One;One;One]).
assert(D:FLOOKUP Yi(strlit "ec_set_affine")=Some([(pt,One);(strlit "x",wide);(strlit "y",wide)],(Yh guestFn_ec_set_affine,One)))by(vm_compute;reflexivity).
destruct(Ycrk _ _ _ _ D _ _ _ _ L)as(-> & ->).
split.
+destruct vs as[|v[|w rest]];cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
+intros s t ptr r M K Room E a Low;eapply(Yc27 _ _ _ _ _(or_intror eq_refl));eassumption||lia.
Qed.
Definition Ycrn(p:prog 64):=match p with|Call(Some(None,None))f(Var Local k::es)=>bool_decide(k=pt) &&Ycrl f|_=>false end.
Lemma Ycro {F} p:Ycrn p=true ->@YcrZ F pt 95 p.
Proof.
destruct p;cbn[Ycrn];try discriminate.
destruct o as[[[dest|][handler|]]|];try discriminate.
destruct l as[|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as(K&Ok);apply bool_decide_spec in K;subst;apply Ycrj,Ycrm,Ok.
Qed.
Definition Ycrp p:=Ycrf p||Ycrn p.
Lemma Ycrq {F} p:Ycrp p=true ->@YcrZ F pt 95 p.
Proof. intro H;apply Bool.orb_true_iff in H as[A|B];[apply Ycrg,A|apply Ycro,B]. Qed.
Theorem Ycrr {F}:@YcrZ F pt 95(Yh guestFn_ec_add_affine).
Proof.
apply(Ycra pt 95 Ycrp(arithmetic_function 5) (@Ycrq F) (@Yt3 F 5)).
vm_compute;reflexivity.
Qed.
Theorem Ycrs {F}:@YcrZ F pt 95(Yh guestFn_ec_to_affine).
Proof.
apply(Ycra pt 95 Ycrp(arithmetic_function 7) (@Ycrq F) (@Yt3 F 7)).
vm_compute;reflexivity.
Qed.
End QEw.
Module QL3.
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
Import QT QaM QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QbX QGy QK6.
Definition Ycrt:=Seq YbUM Yb05.
Definition Ycru(off:N):exp 64:=Op asm.Add[Var Global(strlit "u256_ws");Const(n2w off)].
Lemma Ycrv {F} (s:state 64 F)ws off:FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->eval s(Ycru off)=Some(ValWord(ws+n2w off)%w).
Proof.
intros W;cbn[Ycru eval OPT_MMAP];rewrite W.
change(Some(ValWord(ws+(n2w off+n2w 0))%w)=Some(ValWord(ws+n2w off)%w));rewrite(proj1 lemmas.WORD_ADD_0);reflexivity.
Qed.
End QL3.
Module QMg.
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
Import QT QaM QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QLR QFw QbX QMf Qaj Qdb QaN QCq.
Import lemmas.
Definition Ycrw(base:word 64)(i:N):=(base+n2w(8*i))%w.
Lemma Ycrx {F}(s:state 64 F)base i:i<8 ->Ya s(strlit "p")base ->Ya s(strlit "n")(n2w(i+1)) ->eval s YcrY=Some(ValWord(Ycrw base i)).
Proof.
intros B P Num;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7)by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];cbn[YcrY Ya7X Yh guestFn_digits_len body eval OPT_MMAP];rewrite P,Num;reflexivity.
Qed.
Lemma Ycry {F}(s:state 64 F)base i w:i<8 ->Ya s(strlit "p")base ->Ya s(strlit "n")(n2w(i+1)) ->memaddrs s(Ycrw base i) ->memory s(Ycrw base i)=panSem.Word w ->w<>n2w 0 ->evaluate(Ya7X,s)=(Some(panSem.Return(ValWord(n2w(i+1)))),empty_locals s).
Proof.
intros B P Num Dom Cell Nz;pose proof(Ycrx s base i B P Num)as A.
assert(Read:eval s(panLang.Load One YcrY)=Some(ValWord w)).
{ cbn[eval];rewrite A;cbn[ValWord is_wf_shape];unfold mem_load;cbn[mem_load_f ValWord];destruct(classical_dec(pred_set.IN(Ycrw base i) (memaddrs s)))as[In|Out];[rewrite Cell;reflexivity|contradiction]. }
change Ya7X with(Seq(If(Cmp asm.NotEqual(panLang.Load One YcrY)(Const(n2w 0)))(panLang.Return(Var Local(strlit "n")))Skip)(YyE(strlit "n"))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
assert(Test:eval s(Cmp asm.NotEqual(panLang.Load One YcrY)(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ remember(panLang.Load One YcrY)as expr in Read|- *;cbn[eval];rewrite Read;cbn[ValWord asm.word_cmp];rewrite bool_decide_eq_false_2 by exact Nz;reflexivity. }
rewrite Test,(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];rewrite Num;reflexivity.
Qed.
Definition Ycrz:=While(positive_guard(strlit "n"))Ya7X.
Lemma Ycs0 {F}(s t:state 64 F)base i w n r:code s=Yi ->i<8 ->i<w2n n ->Ya s(strlit "p")base ->Ya s(strlit "n")n ->memaddrs s(Ycrw base i) ->memory s(Ycrw base i)=panSem.Word w ->w<>n2w 0 ->evaluate(Ycrz,s)=(r,t) -> (r=None \/exists v,r=Some(panSem.Return v)) ->exists k,r=Some(panSem.Return(ValWord k)) /\i<w2n k.
Proof.
remember(clock s)as c;revert s n Heqc;induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s n ->C B Above P Num Dom Cell Nz E OK.
assert(G:eval s(positive_guard(strlit "n"))=Some(ValWord(n2w 1))).
{ cbn[positive_guard eval];rewrite Num;cbn[ValWord asm.word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64))with 0.
destruct(N.ltb_spec 0(w2n n));[reflexivity|lia]. }
unfold Ycrz in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G,fix_clock_evaluate in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E.
destruct(clock s=?0)eqn:Cl;[injection E as<- <-;destruct OK as[Bad|[v Bad]];discriminate|apply N.eqb_neq in Cl].
destruct(evaluate(Ya7X,dec_clock s))as[[x|]u]eqn:Step.
- destruct(Yazz(dec_clock s)u n x Num Step)as[->| ->];injection E as<- <-;[exists n;auto|destruct OK as[Bad|[v Bad]];discriminate].
- assert(Next:i+1<w2n n).
{ destruct(N.eq_dec(i+1)(w2n n))as[Eq|Diff];[|lia].
assert(Slot:Ya(dec_clock s)(strlit "n")(n2w(i+1)))by(rewrite Eq,n2w_w2n;exact Num).
rewrite(Ycry(dec_clock s)base i w B P Slot Dom Cell Nz)in Step;discriminate. }
pose proof(Ya7a(dec_clock s)n Num)as Delta;rewrite Step in Delta.
pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock u<=clock s-1)in Time.
apply(IH(clock u)ltac:(lia)u(n-n2w 1)%w eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)B).
+rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n n);lia].
+unfold Ya;rewrite(Ybg(strlit "p")Ya7X eq_refl _ _ _ Step Logic.I);exact P.
+exact Delta.
+rewrite(proj1(evaluate_invariants _ _ _ _ Step));exact Dom.
+pose proof(YgH no_reads Yh3 Ya7X eq_refl(dec_clock s)u _ C Step)as Pure.
rewrite(f_equal fst Pure:memory u=memory(dec_clock s));exact Cell.
+exact Nz.
+exact E.
+exact OK.
Qed.
Theorem Ycs1 {F}(s t:state 64 F)base i w ret:code s=Yi ->i<8 ->Ya s(strlit "p")base ->Ya s(strlit "n")(n2w 8) ->memaddrs s(Ycrw base i) ->memory s(Ycrw base i)=panSem.Word w ->w<>n2w 0 ->evaluate(Yh guestFn_digits_len,s)=(Some(panSem.Return ret),t) ->exists k,ret=ValWord k/\ i<w2n k<=8.
Proof.
intros C B P Num Dom Cell Nz Run.
destruct(Yb01 s t(n2w 8)ret Num Run)as(k& -> &Hi).
exists k;split;[reflexivity|split;[|exact Hi]].
change(Yh guestFn_digits_len)with(Seq Ycrz(panLang.Return(Const(n2w 0))))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ycrz,s))as[[r|]u]eqn:L.
- injection Run as -> ->.
destruct(Ycs0 s t base i w(n2w 8)_ C B B P Num Dom Cell Nz L(or_intror(ex_intro _ _ eq_refl)))as(v& [= ->] &V);exact V.
- destruct(Ycs0 s u base i w(n2w 8)_ C B B P Num Dom Cell Nz L(or_introl eq_refl))as(v&Bad&_);discriminate.
Qed.
End QMg.
Module QNM.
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
Import QT QaM QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR Qs5 Qam QaK QfX Qbb QbX QaN.
Import lemmas.
Import QMg Qaa.
Definition Ycs2 i:exp 64:=let limb:=RField(i/2)(Var Local(strlit "a"))in if N.odd i then panLang.Shift ast.Lsr limb(Const(n2w 32))else Op asm.And[limb;Const(n2w 4294967295)].
Definition Ycs3 i(p:prog 64):=match p with Seq(Store a _)_=>match YAp(strlit "p")a with Some off=>off=?8*i|_=>false end|_=>false end.
Lemma Ycs4 i:i<8 ->exists a tail offsets,prefix_target(Ycs3 i)[strlit "p";strlit "a"](Yh guestFn_u256_to_digits)=Some(Seq(Store a(Ycs2 i))tail) /\ YAp(strlit "p")a=Some(8*i) /\fixed_stores(strlit "p")tail=Some offsets/\ forallb(fun j=> (8*i<?j) && (j<=?56))offsets=true.
Proof.
intro B;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7)by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];eexists;eexists;eexists;repeat split;reflexivity.
Qed.
Theorem Ycs5 {F}(s t:state 64 F)base i w ret:i<8 ->w2n base+64<=dimword 64 ->Ya s(strlit "p")base ->eval s(Ycs2 i)=Some(ValWord w) ->evaluate(Yh guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->memaddrs t(Ycrw base i) /\memory t(Ycrw base i)=panSem.Word w.
Proof.
intros B Room Base Value Run;destruct(Ycs4 i B)as(a&tail&offsets&Route&Addr&Stores&More).
destruct(Yhh _ _ _ _ Route _ _ _ _ _(reached_root _ s)Run)as(u&last&Path&R&Slots&End).
destruct(YsJ _ _ _ _ _ Path _ _ End)as(orig&Total&Same);rewrite Run in Total;injection Total as<-.
destruct(Yc4 _ _ _ _ _ _ End)as(z&Write&Tail).
assert(P:Ya u(strlit "p")base)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Base).
assert(A:eval u(Ycs2 i)=Some(ValWord w)).
{ unfold Ycs2 in*;destruct(N.odd i);cbn[eval OPT_MMAP]in Value|- *;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Value. }
destruct(YbT _ _ _ _ _ _(YaeY _ _ _ _ _ Addr P)A Write)as(Dom&Written&_).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run)),<-(YbH _ _ _ _ R);exact Dom|].
rewrite(f_equal fst Same:memory t=memory last).
assert(Pz:Ya z(strlit "p")base)by(unfold Ya;rewrite(Ybg(strlit "p")(Store a(Ycs2 i))eq_refl _ _ _ Write Logic.I);exact P).
rewrite(Yaeb _ _ _ Stores z last base(Ycrw base i) (Some(panSem.Return ret))Pz);[exact Written| |exact Tail].
intros j In Eq;apply forallb_forall with(x:=j)in More;[|exact In];apply andb_true_iff in More as(Lt&Le);apply N.ltb_lt in Lt;apply N.leb_le in Le.
apply(f_equal w2n)in Eq;unfold Ycrw in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End QNM.
Module QMp.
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
Import QT QaM QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QbX.
Import lemmas.
Import QMg QNM.
Definition Ycs6 j:=RField j(Var Local(strlit "a")):exp 64.
Lemma Ycs7 {F}(s:state 64 F)j x:j<4 ->eval s(Ycs6 j)=Some(ValWord x) ->eval s(Ycs2(2*j))=Some(ValWord(n2w(w2n x mod 2^32))) /\ eval s(Ycs2(2*j+1))=Some(ValWord(word_lsr x 32)).
Proof.
intros B V;assert(Shape:Ycs2(2*j)=Op asm.And[Ycs6 j;Const(n2w 4294967295)] /\Ycs2(2*j+1)=panLang.Shift ast.Lsr(Ycs6 j)(Const(n2w 32))).
{ assert(j=0 \/j=1 \/j=2 \/j=3)by lia;destruct H as[->|[->|[->| ->]]];split;reflexivity. }
destruct Shape as[-> ->];split;cbn[eval OPT_MMAP];rewrite V;[|reflexivity].
change(Some(ValWord(word_and x(n2w 4294967295)))=Some(ValWord(n2w(w2n x mod 2^32)))).
unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones;reflexivity.
Qed.
Lemma Ycs8 {F}(s:state 64 F)j x:j<4 ->eval s(Ycs6 j)=Some(ValWord x) ->x<>n2w 0 ->exists i w,i<8/\eval s(Ycs2 i)=Some(ValWord w) /\w<>n2w 0.
Proof.
intros J E Nz;destruct(Ycs7 s j x J E)as(Low&High).
destruct(decide(n2w(w2n x mod 2^32)=n2w 0:>word 64))as[Z|N].
- exists(2*j+1),(word_lsr x 32);split;[lia|split;[exact High|]];intro Hz.
apply(f_equal w2n)in Z,Hz;rewrite w2n_lsr in Hz;change(w2n(n2w 0:word 64))with 0 in Z,Hz.
rewrite w2n_n2w,N.mod_small in Z by(pose proof(N.mod_lt(w2n x)(2^32)ltac:(discriminate));change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in*;lia).
pose proof(N.div_mod(w2n x)(2^32)ltac:(discriminate))as Parts;apply Nz;rewrite<-(n2w_w2n x)at 1;f_equal;lia.
- exists(2*j),(n2w(w2n x mod 2^32));split;[lia|auto].
Qed.
Theorem Ycs9 {F}(s t:state 64 F)base j x ret:j<4 ->eval s(Ycs6 j)=Some(ValWord x) ->x<>n2w 0 ->w2n base+64<=dimword 64 ->Ya s(strlit "p")base ->evaluate(Yh guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->exists i w,i<8/\memaddrs t(Ycrw base i) /\memory t(Ycrw base i)=panSem.Word w/\w<>n2w 0.
Proof.
intros J E Nz Room P Run;destruct(Ycs8 s j x J E Nz)as(i&w&B&Value&Nonzero).
destruct(Ycs5 s t base i w ret B Room P Value Run);exists i,w;auto.
Qed.
End QMp.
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
Import QT QaM QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QbX.
Definition YSL {F}(s:state 64 F)key:=exists j x,j<4/\eval s(RField j(Var Local key))=Some(ValWord x) /\x<>n2w 0.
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
Import QT QaM QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QbX QK9 QaX.
Definition YcsA:=Yh guestFn_u256_divmod.
Definition YcsB:=match YcsA with Seq g _=>g|_=>panLang.Skip end.
Definition YcsC i:exp 64:=RField i(Var Local(strlit "b")).
Lemma YcsD {F}(s t:state 64 F):evaluate(YcsB,s)=(None,t) ->YSL s(strlit "b").
Proof.
change YcsB with(If(Cmp asm.Equal(Op asm.Or[YcsC 0;YcsC 1;YcsC 2;YcsC 3])(panLang.Const(n2w 0))) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip).
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
destruct(eval s(YcsC 0))as[a|]eqn:A;[|discriminate E].
destruct(eval s(YcsC 1))as[b|]eqn:B;[|discriminate E].
destruct(eval s(YcsC 2))as[c|]eqn:C;[|discriminate E].
destruct(eval s(YcsC 3))as[d|]eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0))as[->|X];[|exists 0,x;split;[lia|auto]].
destruct(decide(y=n2w 0))as[->|Y];[|exists 1,y;split;[lia|auto]].
destruct(decide(z=n2w 0))as[->|Z];[|exists 2,z;split;[lia|auto]].
destruct(decide(w=n2w 0))as[->|W];[|exists 3,w;split;[lia|auto]].
change(evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;lazymatch type of E with context[eval ?st ?ex]=>destruct(eval st ex)end;[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.
End QMQ.
Module QMh.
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
Import QT QaM QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QbX QK9 Qdh QaX QbN QMQ QG QN.
Definition YcsE:=match find_binding(strlit "r")YcsA with Some q=>q|_=>panLang.Skip end.
Definition YcsF(p:prog 64):=match p with DecCall k _ f[_;Const w;Var Local b]_=>bool_decide(f=strlit "digits_divmod") &&bool_decide(k=strlit "r") &&bool_decide(b=strlit "b") &&bool_decide(w=n2w 8)|_=>false end.
Definition Ysu:=[seq_second;binding_tail;seq_second;seq_second;declaration_tail;seq_second].
Example reached_pack_route:unique_route Ysu YcsF YcsA YcsE/\ slot_route(strlit "b")Ysu YcsA=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcsG {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start YcsE s ->YSL s(strlit "b").
Proof.
intros C At;destruct reached_pack_route as(U&Slot).
destruct(YeX _ _ _ _ _ _ U C At)as(v&V&Path).
pose proof(YnB _ _ _ _ _ _ _ U Slot(YN _ _ C _ _ V)Path)as Same.
destruct Path as(q&u& [= <-] &Edge&_).
assert(Selected:evaluate(YcsB,v)=(None,u))by(inversion Edge;subst;assumption).
destruct(YcsD _ _ Selected)as(j&x&J&D&X).
exists j,x;split;[exact J|split;[cbn[eval]in D|- *;rewrite Same;exact D|exact X]].
Qed.
End QMh.
Module QaXx.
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
Import QT QaM QaY QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QbX QaC QGy QbC QdH QfV Qaj QaN QhC QaK QaZ QFW QCq QaQ.
Local Lemma YcsH {F} key sh f es tail(s t:state 64 F)vs pc ls rt val mid:evaluate(DecCall key sh f es tail,s)=(None,t) ->OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->shape_of val=sh.
Proof.
intros R Args L D;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite Args,L in R;destruct(clock s=?0);[discriminate R|].
rewrite fix_clock_evaluate,D in R;destruct(_&&_)%bool eqn:Sh;[apply Bool.andb_true_iff in Sh as(X&_);apply bool_decide_spec in X;exact X|discriminate R].
Qed.
Definition YcsI(q j:word 64):=Yg1 q j 8.
Theorem YcsJ {F}(s t:state 64 F)q j:code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "j")j ->0<w2n j ->evaluate(Seq(YyE(strlit "j"))Ya7i,s)=(None,t) ->Ya t(strlit "j")(j-n2w 1)%w/\Ya t(strlit "q")q/\ (exists k,Ya t(strlit "k")k) /\ forall addr,addr<>YcsI q(j-n2w 1)%w ->memory t addr=memory s addr.
Proof.
intros C Q J Pos Run;destruct(Ya5 _ _ _ _ Run)as(u&Sub&Rest).
pose proof(Ya7e(strlit "j")Ya7i s t j None eq_refl J Run(or_introl eq_refl))as Jt.
destruct(Yc5 _ _ _ _ Sub)as(value&Read& ->).
pose proof(Ya7d(strlit "j")s j J)as Ju;rewrite Sub in Ju.
set(u:=set_var(strlit "j")value s)in*.
assert(Qu:Ya u(strlit "q")q)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q).
destruct(Yhn _ _ _ _ _ _ _ Rest)as(vs&pc&ls&rt&val&z&end_&Args&L&D&Tail& ->).
assert(Shape:shape_of val=Comb[One;One])by(eapply YcsH;[exact Rest|exact Args|exact L|exact D]).
destruct(YIa val Shape)as[a[b ->]].
assert(Pure:Yx z=Yx u).
{ exact(Yt3 5(strlit "div64by32")ltac:(vm_compute;reflexivity)vs pc ls rt ltac:(rewrite<-C;exact L) (set_locals ls(dec_clock u))z _ C D). }
lazymatch type of Tail with evaluate(_,?en)=_=>set(en_:=en)in*end.
destruct(Ya5 _ _ _ _ Tail)as(v&Store&Assign).
assert(Qe:Ya en_(strlit "q")q/\Ya en_(strlit "j")(j-n2w 1)%w)by(unfold en_,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Pair:FLOOKUP(locals en_)(strlit "qr")=Some(panSem.RStruct[ValWord a;ValWord b]))by(unfold en_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:eval en_(RField 0(local_arg "qr"))=Some(ValWord a))by(cbn[local_arg eval];rewrite Pair;reflexivity).
destruct(YbT _ _ _ _ _ _(Yvy en_(strlit "q")(strlit "j")q(j-n2w 1)%w 8(proj1 Qe)(proj2 Qe))A Store)as(_&_&Frame).
destruct(Yc5 _ _ _ _ Assign)as(k&K& ->).
assert(Pv:FLOOKUP(locals v)(strlit "qr")=FLOOKUP(locals en_)(strlit "qr"))by(lazymatch type of Store with evaluate(?cmd,_)=_=>exact(Ybg(strlit "qr")cmd eq_refl _ _ _ Store Logic.I)end).
cbn[local_arg eval]in K;rewrite Pv,Pair in K;injection K as<-.
split;[exact Jt|split].
- unfold Ya;rewrite(Ybg(strlit "q") (Seq(YyE(strlit "j"))Ya7i)eq_refl _ _ _ Run Logic.I);exact Q.
- split;[exists b;unfold Ya,YcX;cbn[set_var set_locals locals];rewrite FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;reflexivity|].
intros addr Sep;change(memory v addr=memory s addr);rewrite Frame by exact Sep;change(memory z addr=memory s addr);rewrite(f_equal fst Pure:memory z=memory u);reflexivity.
Qed.
End QaXx.
Module QaXy.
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
Import QT QaM QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QFw QbX QFW QCq QaQ Q9G QaXx Qd0 Qf0.
Import lemmas.
Lemma YcsK q j addr:w2n q+8*w2n j+8<=w2n addr ->YcsI q j<>addr.
Proof.
intros Hi Eq;pose proof(w2n_lt addr)as Fit;pose proof(YbwZ q(w2n j)ltac:(lia))as Pos.
rewrite n2w_w2n in Pos;unfold YcsI in Eq;rewrite Eq in Pos;lia.
Qed.
Theorem YcsL {F}(s t:state 64 F)q j k addr:code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "j")j ->Ya s(strlit "k")k ->w2n q+8*w2n j<=w2n addr ->evaluate(Ya7h,s)=(None,t) -> (exists kw,Ya t(strlit "k")kw) /\memory t addr=memory s addr.
Proof.
remember(clock s)as fuel;revert s j k Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s j k ->C Q J K Room Run.
change Ya7h with(While(positive_guard(strlit "j"))(Seq(YyE(strlit "j"))Ya7i))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s _)as[[[v]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Active;[|injection Run as<-;split;[eauto|reflexivity]].
apply Bool.negb_true_iff in Active;destruct(Ya7Z _ _ _ G ltac:(intro Eq;subst v;discriminate Active))as(w&Slot&Pos).
unfold Ya in Slot;rewrite J in Slot;injection Slot as<-.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
destruct(evaluate(Seq _ _,dec_clock s))as[[r|]u]eqn:Body.
- pose proof(YfU(Seq(YyE(strlit "j"))Ya7i)eq_refl(dec_clock s)u _ Body)as Flow;destruct r;try contradiction;discriminate Run.
- destruct(YcsJ(dec_clock s)u q j C Q J Pos Body)as(Ju&Qu& (kw&Ku) &W).
assert(Decr:w2n(j-n2w 1)%w=w2n j-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n j);lia]).
pose proof(evaluate_clock _ _ _ _ Body)as Time;change(clock u<=clock s-1)in Time.
destruct(IH(clock u)ltac:(lia)u(j-n2w 1)%w kw eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)Qu Ju Ku ltac:(lia)Run)as(Out&Mem).
split;[exact Out|rewrite Mem;apply W;intro Eq;apply(YcsK q(j-n2w 1)%w addr ltac:(lia));symmetry;exact Eq].
Qed.
End QaXy.
Module QaXz.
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
Import QT QaM QaB QaY QaA QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR Qam QbX QGy QbC QdH QaN QaK QFW QaQ Qac QaXy Qd0 Qa1 QHh.
Lemma YcsM {F}(s t:state 64 F)q r m addr ret:code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "m")m ->w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(Yb0J,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Above Sep E;destruct(returned_decl _ _ _ _ _ _ _ E)as(d&z&_&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(k&last& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st)in*end.
destruct(YaG Yb0I _ h last ret eq_refl Body)as(b&Init&Tail).
destruct(Yc5 _ _ _ _ Init)as(val&V& ->).
assert(val=ValWord m)by(unfold Yb0I in*;cbn[eval local_arg]in V;unfold h in V;cbn[locals set_var set_locals]in V;rewrite !FLOOKUP_UPDATE,M in V;injection V as<-;reflexivity).
subst val;set(b:=set_var(strlit "j")(ValWord m)h)in*.
destruct(YdO Ya7h short_finish b last ret(fun a z v E=>YfU Ya7h eq_refl a z _ E)Tail)as(u&Loop&End).
assert(Slots:Ya b(strlit "q")q/\Ya b(strlit "r")r/\Ya b(strlit "j")m/\Ya b(strlit "k")(n2w 0))by(unfold b,h,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Qb&Rb&Jb&Kb).
destruct(YcsL b u q m(n2w 0)addr C Qb Jb Kb Above Loop)as((kw&Ku) &Mem).
assert(Ru:Ya u(strlit "r")r)by(unfold Ya;rewrite(Ybg(strlit "r")Ya7h eq_refl _ _ _ Loop Logic.I);exact Rb).
destruct(Yc4 _ _ _ _ _ _ End)as(v&Write&Exit).
destruct(YbT u v(local_arg "r")(local_arg "k")r kw Ru Ku Write)as(_&_&Frame).
apply YbW5 in Exit;subst last;change(memory v addr=memory s addr);rewrite Frame by congruence;exact Mem.
Qed.
Theorem YcsN {F}(s t:state 64 F)q r m addr ret:code s=Yi ->Ya s(strlit "n")(n2w 1) ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "m")m ->w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(Yh guestFn_divmnu,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros C Nn Q R M Above Sep E;rewrite div_dispatch_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i&z& [= <-] &D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(j&last& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st)in*end.
assert(Slots:Ya h(strlit "n")(n2w 1) /\Ya h(strlit "q")q/\Ya h(strlit "r")r/\Ya h(strlit "m")m)by(unfold h,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Nh&Qh&Rh&Mh).
assert(G:eval h Yb0H=Some(ValWord(n2w 1)))by(cbn[Yb0H eval local_arg];rewrite Nh;reflexivity).
rewrite(evaluate_eqn Yb0L)in Body;cbn[Yb0L evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body.
destruct(evaluate(Yb0J,h))as[[exit|]u]eqn:Branch.
- injection Body as -> ->;exact(YcsM h last q r m addr ret C Qh Rh Mh Above Sep Branch).
- exfalso;exact(Yb0M Yb0J eq_refl h u Branch).
Qed.
End QaXz.
Module QaY0.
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
Import QT QaM QaY QaA QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QbX QGy QEw QaX QG QN QaXz.
Theorem YcsO {F}(s t:state 64 F)q r m n addr:code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "mm")m ->Ya s(strlit "n")n ->0<w2n n<=w2n m ->w2n m<=8 ->w2n q+8*w2n m<=w2n addr ->r<>addr -> (forall en out ret,reached Y1q s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->evaluate(Y1q,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&mid&Args&L&Body&_& ->).
assert(Clock:clock s<>0)by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn Y1q)in Bad;cbn[Y1q evaluate_body]in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn[division_args List.map local_arg OPT_MMAP eval]in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u"))as[inp|]eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v"))as[den|]eqn:V;[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "divmnu")=Some(Yb0B,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
assert(E:QJ.entry_call s(strlit "divmnu")division_args pc ls rt)by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn[division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(Ycrk _ _ _ _ D _ _ _ _ L)as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:Ya en(strlit "q")q/\Ya en(strlit "r")r/\Ya en(strlit "m")m/\Ya en(strlit "n")n)by(unfold en,Ya;cbn[Yb0B set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe&Re&Me&Ne).
destruct(N.eq_dec(w2n n)1)as[One|Many].
- assert(Eq:n=n2w 1)by(rewrite<-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(YcsN en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.
End QaY0.
Module QaY1.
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
Import QQ QT QaM QaB QaA QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QbX QY QGy QaX QN QaXy QfV QK6 QaN QaY0 QxR Qs5 Qd0.
Lemma YcsP {F} key n tail(s t:state 64 F)base addr ret:key<>strlit "i" ->n<dimword 64 ->Ya s key base ->w2n base+8*n<=w2n addr ->evaluate(Seq(Yaec key n)tail,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(Yaec key n,s)=(None,u) /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\memory u addr=memory s addr.
Proof.
intros Diff Small P Above Run.
destruct(YdO _ _ _ _ _(fun a z v E=>YfU(Yaec key n)eq_refl a z _ E)Run)as(u&Clear&Tail).
exists u;split;[exact Clear|split;[exact Tail|]];eapply(Yaed key n s u addr None Diff Small);[|exact Clear].
intros q i Q I;unfold Ya in Q;rewrite P in Q;injection Q as<-;intro Eq;apply(YcsK base i addr ltac:(lia));symmetry;exact Eq.
Qed.
Definition YYM {F}(s:state 64 F)q r m n:=Ya s(strlit "q")q/\Ya s(strlit "r")r/\Ya s(strlit "mm")m/\Ya s(strlit "n")n.
Lemma YcsQ {F} p(s t:state 64 F)q r m n: (forall key,List.In key[strlit "q";strlit "r";strlit "mm";strlit "n"] ->framed key p=true) ->evaluate(p,s)=(None,t) ->YYM s q r m n ->YYM t q r m n.
Proof. intros Safe E(Q&R&M&Nn);unfold YYM,Ya;repeat split;lazymatch goal with|- FLOOKUP _ ?k=_=>rewrite(Ybg k p(Safe k ltac:(simpl;auto))s t None E Logic.I);assumption end. Qed.
Theorem YcsR {F}(s t:state 64 F)q r m n addr ret:mapped s ->YYM s q r m n ->0<w2n n<=w2n m ->w2n m<=8 ->w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr -> (forall en out rv,reached division_tail s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(YaG YbUC _ s t ret eq_refl Run)as(a&Reset&Rest).
assert(L1:YYM a q r m n)by(eapply(YcsQ YbUC s a q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(YVf _(Yt3 4)YbUC eq_refl s a _(proj1 M)Reset)as Ga.
assert(Ma:mapped a)by exact(YI _ _ _ _ Reset M).
destruct(YcsP(strlit "r")8 _ a t r addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1(proj2 L1))Rroom Rest)as(b&Clear&Body&W).
assert(L2:YYM b q r m n)by(eapply(YcsQ YbUD a b q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2)as(Qb&Rb&Mb&Nb);pose proof(YI _ _ _ _ Clear Ma)as MapB.
destruct(YaG Y1q Yb0A b t ret eq_refl Body)as(v&Divide&Finish).
assert(Reach:reached division_tail s Y1q b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(YcsO b v q r m n addr(proj1 MapB)Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia) (fun en out rv R=>Multi en out rv(reached_trans _ _ _ _ _ _ Reach R))Divide)as D.
pose proof(YVf _(Yt3 4)Yb0A ltac:(vm_compute;reflexivity)v t _(eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB))Finish)as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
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
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QQ QT QaM QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QbX QY QGy QaX QN QfV QK6 QxR QaY1 Qa1.
Theorem YcsS {F}(s t:state 64 F)q r m n addr ret:mapped s ->YYM s q r m n ->0<w2n n ->w2n m<=8 ->w2n q+128<=w2n addr ->w2n r+64<=w2n addr -> (forall en out rv,reached scan_suffix s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n<=w2n m ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite YaNu in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i&last& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st)in*end.
assert(Lh:YYM h q r m n)by(unfold h,YYM,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(YcsP(strlit "q")16 _ h last q addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1 Lh)Qroom Body)as(g&Clear&GE&ClearMem).
assert(Lg:YYM g q r m n)by(eapply(YcsQ YbUB h g q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(YI _ h g _ Clear M)as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last))in GE.
rewrite(evaluate_eqn(Seq _ _))in GE;cbn[evaluate_body]in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g))as[[exit|]u]eqn:Guard.
- injection GE as -> ->;pose proof(YVf _(Yt3 4)shorter ltac:(vm_compute;reflexivity)g last _(proj1 Mg)Guard)as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(YbUG g u m n(conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg)))))Guard)as(-> &Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite YaNu;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(YcsR g last q r m n addr ret Mg Lg(conj Pos Le)Cap ltac:(lia)Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv(reached_trans _ _ _ _ _ _ Reach R)Q Rem Mm Nn);lia||assumption.
Qed.
End QaY2.
Module QN7.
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
Import QT QaM QaY QaA QU Qax QaQ Qbe.
Local Opaque evaluate Yi.
Import QLR QbX QGy QEw QaX QG QN Qaa QK6 QxR Qs5 Qaj Qdb Qax QK9 QMp QMg.
Lemma YcsT {F}(s t:state 64 F)ptr addr:code s=Yi ->Ya s(strlit "v")ptr ->YSL s(strlit "d") ->w2n ptr+64<=w2n addr ->evaluate(YbUM,s)=(None,t) ->memory t addr=memory s addr/\exists i w,i<8/\memaddrs t(Ycrw ptr i) /\memory t(Ycrw ptr i)=panSem.Word w/\w<>n2w 0.
Proof.
intros C V(j&limb&J&Read&Nz)Room Pack.
destruct(YbP _ _ _ _ _ Pack Logic.I)as(vs&pc&ls&sh&ret&z&Args&L&Run&_& ->).
cbn[OPT_MMAP eval local_arg]in Args;rewrite V in Args;destruct(FLOOKUP(locals s)(strlit "d"))as[den|]eqn:Ord;[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(Ycrk _ _ _ _ D _ _ _ _ L)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(P:Ya child(strlit "p")ptr)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- apply(Yaeb(strlit "p")_ _ digit_offsets child z ptr addr(Some(panSem.Return ret))P);[|exact Run].
intros off In Eq;assert(off<=56)by(cbn in In;intuition lia);pose proof(w2n_lt addr);apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
- apply(Ycs9 child z ptr j limb ret J);[|exact Nz|pose proof(w2n_lt addr);lia|exact P|exact Run].
cbn[eval]in Read;rewrite Ord in Read;unfold child,Ycs6;cbn[eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read.
Qed.
Lemma YcsU {F}(s t:state 64 F)key ptr len tail p n ret:code s=Yi ->Ya s(strlit ptr)p ->eval s len=Some(ValWord n) ->evaluate(Yb04 key ptr len tail,s)=(Some(panSem.Return ret),t) ->exists w mid last,w2n w<=w2n n/\Yx mid=Yx s/\ (forall i digit,n=n2w 8 ->i<8 ->memaddrs s(Ycrw p i) ->memory s(Ycrw p i)=panSem.Word digit ->digit<>n2w 0 ->i<w2n w) /\ reached(Yb04 key ptr len tail)s tail(set_var(strlit key)(ValWord w)(set_locals(locals s)mid)) /\ evaluate(tail,set_var(strlit key)(ValWord w)(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C P Nn Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&mid&last&Args&L&Scan&Next& ->).
assert(Entry:QJ.entry_call s(strlit "digits_len")[local_arg ptr;len]body ls rt).
{ exists vs;split;[exact Args|split;[exact L|]];intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn(Yb04 key ptr len tail))in Bad;cbn[Yb04 evaluate_body]in Bad;rewrite Args,L,Zero in Bad;discriminate Bad. }
cbn[OPT_MMAP]in Args;change(eval s(local_arg ptr)=Some(ValWord p))in P;rewrite P,Nn in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_digits_len,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(Ycrk _ _ _ _ D _ _ _ _ L)as(-> & ->).
lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Slots:Ya en(strlit "p")p/\Ya en(strlit "n")n)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Slots as(Pe&Ne);destruct(Yb01 en mid n val Ne Scan)as(w& -> &Bound).
exists w,mid,last;split;[exact Bound|split;[exact(YgH no_reads Yh3(Yh guestFn_digits_len)eq_refl en mid _ C Scan)|split]].
- intros i digit Eq I Dom Cell Nz;rewrite Eq in Ne;destruct(Ycs1 en mid p i digit _ C I Pe Ne Dom Cell Nz Scan)as(x& [= <-] &X);lia.
- split;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Scan|reflexivity|change(One=rt);unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;congruence]]|auto].
Qed.
End QN7.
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
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QQ QT QaM QaB QaY QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QbX QY QGy QL3 QaX QN QK6 QxR QaY1 QaY2 QK9 QN7 Qac.
Definition YcsV {F} root(s:state 64 F)q r addr:=forall en out ret m n,reached root s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n<=w2n m ->w2n m<=8 ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr.
Theorem YcsW {F}(s t:state 64 F)q r v u m addr ret:mapped s ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "v")v ->Ya s(strlit "u")u ->Ya s(strlit "m")m ->YSL s(strlit "d") ->w2n m<=8 ->w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->w2n v+64<=w2n addr ->YcsV Ycrt s q r addr ->evaluate(Ycrt,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Q Rem V U Mm Nz Cap Qroom Rroom Vroom Multi Run.
destruct(YaG YbUM Yb05 s t ret eq_refl Run)as(a&Pack&Pair).
destruct(YcsT s a v addr(proj1 M)V Nz Vroom Pack)as(Mem&i&digit&I&Dom&Cell&Nonzero).
pose proof(Yil _ _ _ _ Pack)as La;pose proof(YI _ _ _ _ Pack M)as Ma.
assert(Va:Ya a(strlit "v")v)by(unfold Ya;rewrite La;exact V).
destruct(YcsU a t "n" "v" (panLang.Const(n2w 8))_ v(n2w 8)ret(proj1 Ma)Va eq_refl Pair)as(n&mid&z&Nbound&Mg&Positive&Nsite&Tail&End).
specialize(Positive i digit eq_refl I Dom Cell Nonzero).
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ Ma Nsite)).
assert(Bm:Ya b(strlit "m")m/\Ya b(strlit "u")u)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
destruct Bm as(Bm&Bu).
destruct(YcsU b z "mm" "u" (local_arg "m")scan_suffix u m ret(proj1 Mb)Bu Bm Tail)as(mm&mid2&last&Mbound&Mg2&_&Msite&End2&Ez).
lazymatch type of End2 with evaluate(_,?en)=_=>set(c:=en)in*end.
assert(MapC:mapped c)by(exact(path_mapped _ _ _ _ Mb Msite)).
assert(Lc:YYM c q r mm n)by(unfold YYM,c,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
assert(Reach:reached Ycrt s scan_suffix c)by(eapply reached_trans;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]|exact Nsite]|exact Msite]).
rewrite End,Ez,(YcsS c last q r mm n addr ret MapC Lc ltac:(lia)ltac:(lia)Qroom Rroom).
- change(memory mid2 addr=memory s addr);rewrite(f_equal fst Mg2:memory mid2=memory b);change(memory mid addr=memory s addr);rewrite(f_equal fst Mg:memory mid=memory a);exact Mem.
- intros en out rv R Qe Re Me Ne B;exact(Multi en out rv mm n(reached_trans _ _ _ _ _ _ Reach R)Qe Re Me Ne B ltac:(lia)).
- exact End2.
Qed.
End QaY3.
Module QaY4.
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
Import Qa1M Qa1O.
Local Opaque evaluate.
Definition YcsX {F}(key:mlstring)(m n:word 64)(lo hi:N)(s:state 64 F):=code s=Yi/\Ya s(strlit "m")m/\Ya s(strlit "n")n/\ forall w,Ya s key w ->lo<=w2n w<=hi.
Definition YcsY key(g:exp 64):(N*N):=match g with|Cmp asm.Lower(panLang.Const z)(Var Local k)=>if decide(z=n2w 0/\k=key)then(1,16)else(0,16) |Cmp asm.Lower(Var Local k)(Var Local bound)=>if decide(k=key/\(bound=strlit "m" \/bound=strlit "n"))then(0,8)else(0,16) |_=>(0,16)end.
Lemma YcsZ {F}(s:state 64 F)key m n lo hi g w:w2n m<=8 ->w2n n<=8 ->hi<=16 ->YcsX key m n lo hi s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->let '(l,h):=YcsY key g in YcsX key m n(N.max lo l)(N.min hi h)(dec_clock s).
Proof.
intros M N H(C&Mm&Nn&R)G Nz.
assert(Default:YcsX key m n(N.max lo 0)(N.min hi 16)(dec_clock s)).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros v V;destruct(R _ V);lia. }
unfold YcsY;destruct g;try exact Default.
destruct c;try exact Default;destruct g1;try exact Default.
- destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & ->)|];[|exact Default].
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(Ya s key a)in A;destruct(R _ A)as(L&U).
cbn[eval]in G;rewrite A in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 0:word 64))with 0 in G.
destruct(N.ltb_spec 0(w2n a));[lia|injection G as<-;contradiction].
- destruct v;try exact Default;destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & [->| ->])|];try exact Default.
all:split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(Ya s key a)in A;destruct(R _ A)as(L&U);cbn[eval]in G;rewrite A in G;rewrite Mm in G||rewrite Nn in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;lazymatch type of G with context[(w2n a<? ?v)%N]=>destruct(N.ltb_spec(w2n a)v)end;[lia|injection G as<-;contradiction].
Qed.
End QaY4.
Module QaY5.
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
Import Qa1M QaN Qa1O.
Local Opaque evaluate.
Import QaY4 QaVm QaVn Qav.
Section Flow.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(YcsX(F:=F)key m n).
Definition Ycsa p l h:=if framed key p then St l h else St 0 16.
Definition Ycsb p l h:=YckV p(St l h) (Ycsa p l h) (St 0 16).
Lemma Ycsc l h s:h<=16 ->St l h s ->St 0 16 s.
Proof. intros Cap(C&M&Nn&V);split;[exact C|split;[exact M|split;[exact Nn|]]];intros w H;destruct(V _ H);lia. Qed.
Lemma Ycsd p l h s:h<=16 ->Ycsa p l h s ->St 0 16 s.
Proof. unfold Ycsa;destruct(framed key p);intros H S;[apply(Ycsc l h s H S)|exact S]. Qed.
Lemma Ycse p l h:YckV p(St l h)(St 0 16)(St 0 16) ->Ycsb p l h.
Proof.
intros(Post&Obs);split;[|exact Obs];intros s t H E;pose proof(Post _ _ H E)as W.
unfold Ycsa;destruct(framed key p)eqn:Frame;[|exact W].
destruct W as(C&M&Nn&_);destruct H as(_&_&_&R);split;[exact C|split;[exact M|split;[exact Nn|]]].
intros a A;apply R;unfold Ya in*;rewrite<-(Ybg _ _ Frame _ _ _ E Logic.I);exact A.
Qed.
Lemma Ycsf p l h:framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->forall s t,St l h s ->evaluate(p,s)=(None,t) ->St l h t.
Proof.
intros K M Nn s t(C&Mm&N&R)E;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
split;[unfold Ya;rewrite(Ybg _ _ M _ _ _ E Logic.I);exact Mm|].
split;[unfold Ya;rewrite(Ybg _ _ Nn _ _ _ E Logic.I);exact N|].
intros a A;apply R;unfold Ya in*;rewrite<-(Ybg _ _ K _ _ _ E Logic.I);exact A.
Qed.
Lemma Ycsg p l h:excludes_site Yckb Yckc p=true ->framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->Ycsb p l h.
Proof.
intros Ex K M Nn;unfold Ycsb,Ycsa;rewrite K;apply Yckd;[exact Ex|intros s H;exact(proj1 H)|exact(Ycsf p l h K M Nn)].
Qed.
Lemma counter_store a e l h:h<=16 ->Ycsb(panLang.Store a e)l h.
Proof. intro Cap;apply Ycke;[intros s;apply(Ycsc l h s Cap)|apply Ycsf;reflexivity]. Qed.
Lemma Ycsh a b l h:h<=16 ->Ycsb a l h ->Ycsb b(if framed key a then l else 0)(if framed key a then h else 16) ->Ycsb(Seq a b)l h.
Proof.
intros Cap A B;apply Ycse;eapply YckX;[exact A|].
destruct(framed key a)eqn:K;unfold Ycsa at 1;rewrite K.
- refine(YckW b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(Ycsd b l h s Cap Q)].
- refine(YckW b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(Ycsd b 0 16 s(N.le_refl _)Q)].
Qed.
End Flow.
End QaY5.
Module QaY6.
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
Import Qa1M Qa1O.
Local Opaque evaluate.
Import QaY4 QaAB QaZ.
Definition Ycsi {F} (key:mlstring)(m n:word 64)l h(e:exp 64):=forall(s:state 64 F)w,YcsX key m n l h s ->eval s e=Some(ValWord w) ->w2n w<=16.
Lemma Ycsj {F} key m n l h:@Ycsi F key m n l h(panLang.Const(n2w 0)).
Proof. intros s w _[= <-];change(0<=16);lia. Qed.
Lemma Ycsk {F} key m n l h k: (k=strlit "m" \/k=strlit "n") ->w2n m<=8 ->w2n n<=8 ->@Ycsi F key m n l h(Var Local k).
Proof. intros[-> | ->]M N s w(_&Mm&Nn&_)E;cbn[eval]in E;rewrite Mm in E||rewrite Nn in E;injection E as<-;lia. Qed.
Lemma Ycsl {F} key m n l h k: ((k=key/\0<l/\h<=16) \/(k=strlit "m" /\1<=w2n m<=8) \/(k=strlit "n" /\1<=w2n n<=8)) -> @Ycsi F key m n l h(Op asm.Sub[Var Local k;panLang.Const(n2w 1)]).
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
Lemma Ycsm {F} key m n l h:h<16 ->@Ycsi F key m n l h(increment key(n2w 1)).
Proof.
intros H s w(_&_&_&Range)E;cbn[increment eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals s)key)as[[[a]| |]|]eqn:A;try discriminate E;injection E as<-;destruct(Range a A)as(_&Cap).
rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.le_trans with(w2n a+1);[apply N.Div0.mod_le|lia].
Qed.
Lemma Ycsn {F} key m n l h:w2n n<=w2n m<=8 ->@Ycsi F key m n l h QaAB.count_expr.
Proof.
intros MN s w(_&M&Nn&_)E;change(eval s(Op asm.Add[Op asm.Sub[Var Local(strlit "m");Var Local(strlit "n")];panLang.Const(n2w 1)])=Some(ValWord w))in E;cbn[eval extra.OPT_MMAP]in E;rewrite M,Nn in E.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some(ValWord w))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
rewrite count_value;[lia|lia|change(w2n m+1<18446744073709551616);lia].
Qed.
End QaY6.
Module QaY7.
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
Import Qa1M QbC Qa1O.
Local Opaque evaluate.
Import QaY4 QaY6 QaY5 QaVn QaC.
Section Scopes.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(YcsX(F:=F)key m n).
Local Abbreviation Aud:=(Ycsb(F:=F)key m n).
Lemma Ycso(s t:state 64 F)name v l h:name<>strlit "m" ->name<>strlit "n" ->name<>key ->code t=code s ->St l h s ->St l h(set_var name v(set_locals(locals s)t)).
Proof.
intros Nm Nn Nk C(Cs&M&Nw&R).
split;[exact(eq_trans C Cs)|];unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);congruence||auto.
Qed.
Lemma Ycsp(s t:state 64 F)name l h:name<>strlit "m" ->name<>strlit "n" ->h<=16 ->St l h s ->St 0 16 t ->St 0 16(YcX s t name).
Proof.
intros Nm Nn Cap(Cs&M&Nw&R)(Ct&Mt&Nt&Rt);split;[exact Ct|].
split;[exact(YcJ s t name _ _ Nm Mt)|split;[exact(YcJ s t name _ _ Nn Nt)|]].
intros w W;unfold Ya,YcX in W;cbn[set_locals locals]in W;unfold res_var in W.
destruct(FLOOKUP(locals s)name)eqn:Old;rewrite FLOOKUP_UPDATE in W||rewrite DOMSUB_FLOOKUP_THM in W;destruct(decide _)as[Eq|Ne];try solve[apply Rt;exact W|discriminate W].
subst name;injection W as W;rewrite W in Old;destruct(R _ Old);lia.
Qed.
Lemma Ycsq name sh e b l h:name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->Aud b l h ->Aud(Dec name sh e b)l h.
Proof.
intros Nm Nn Nk Cap Body;apply Ycse.
eapply Yckf;[intros;eapply(Ycso _ _ name);eauto|exact Body|].
intros s t H T;apply(Ycsp s t name l h Nm Nn Cap H);exact(Ycsd key m n b l h t Cap T).
Qed.
Lemma Ycsr name sh f args b l h:name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->Yckc f=true ->Aud b l h ->Aud(DecCall name sh f args b)l h.
Proof.
intros Nm Nn Nk Cap Read Body;apply Ycse.
eapply Yckg;[exact Read|intros s H;exact(proj1 H)| |exact Body|].
- intros s vs pc ls rt v z H _ E;apply(Ycso s z name v l h Nm Nn Nk);[exact(evaluate_code_invariant _ _ _ _ E)|exact H].
- intros s t H T;apply(Ycsp s t name l h Nm Nn Cap H);exact(Ycsd key m n b l h t Cap T).
Qed.
Lemma Ycss s keyval l h:key<>strlit "m" ->key<>strlit "n" ->St l h s -> (forall w,keyval=ValWord w ->w2n w<=16) ->St 0 16(set_var key keyval s).
Proof.
intros Nm Nn(C&M&Nw&_)Range;split;[exact C|];unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);try congruence;split;[exact M|split;[exact Nw|]];intros w Eq;injection Eq as Ev;split;[lia|apply Range;exact Ev].
Qed.
Lemma Ycst e l h:key<>strlit "m" ->key<>strlit "n" ->Ycsi(F:=F)key m n l h e ->Aud(Assign Local key e)l h.
Proof.
intros Nm Nn R;apply Ycse;apply Yckd;[reflexivity|intros s H;exact(proj1 H)|].
intros s t H E;destruct(Yc5 _ _ _ _ E)as(v&A& ->).
apply(Ycss s v l h Nm Nn H);intros w ->;exact(R s w H A).
Qed.
Lemma Ycsu sh e b l h:key<>strlit "m" ->key<>strlit "n" ->h<=16 ->Ycsi(F:=F)key m n l h e ->Aud b 0 16 ->Aud(Dec key sh e b)l h.
Proof.
intros Nm Nn Cap R Body;apply Ycse;eapply Yckf;[|exact Body|].
- intros s v H A;apply(Ycss s v l h Nm Nn H);intros w ->;exact(R s w H A).
- intros s t H T;apply(Ycsp s t key l h Nm Nn Cap H);exact(Ycsd key m n b 0 16 t(N.le_refl _)T).
Qed.
End Scopes.
End QaY7.
Module QaY8.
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
Import Qa1M Qa1O.
Local Opaque evaluate.
Import QaY4 QaY5 QaVm Qd0.
Section Control.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(YcsX(F:=F)key m n).
Local Abbreviation Aud:=(Ycsb(F:=F)key m n).
Lemma Ycsv g a b l h:h<=16 ->Aud a l h ->Aud b l h ->Aud(If g a b)l h.
Proof.
intros Cap A B;apply Ycse;apply YckZ.
- refine(YckW a _ _ _ _ _ _ _ A);[intros s H;exact(proj1 H)|intros s P;exact(Ycsd key m n a l h s Cap P)].
- refine(YckW b _ _ _ _ _ _ _ B);[intros s H;exact(proj1 H)|intros s P;exact(Ycsd key m n b l h s Cap P)].
Qed.
Lemma Ycsw g b l h:w2n m<=8 ->w2n n<=8 ->h<=16 ->ordinary_with_bytes b=true ->Aud b(fst(YcsY key g))(snd(YcsY key g)) ->Aud(While g b)l h.
Proof.
intros M N Cap O B;apply Ycse;refine(YckW(While g b) (St 0 16)(St 0 16)(St 0 16)(St l h)(St 0 16)_ _ _);[intros s P;exact(Ycsc key m n l h s Cap P)|intros;assumption|].
eapply Ycka with(T:=St(fst(YcsY key g))(snd(YcsY key g)));[|exact O|].
- intros s w H G Nz;pose proof(YcsZ s key m n 0 16 g w M N(N.le_refl _)H G Nz)as On.
destruct(YcsY key g)as[lo hi];cbn[fst snd]in*;destruct On as(C&Mm&Nn&Bounds).
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;destruct(Bounds a A);lia.
- refine(YckW b _ _ _ _ _ _ _ B);[intros;assumption|].
intros s Q;apply(Ycsd key m n b(fst(YcsY key g))(snd(YcsY key g))s);[|exact Q].
unfold YcsY;destruct g;try reflexivity;destruct c;try reflexivity;destruct g1;try reflexivity;destruct g2;try reflexivity;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;cbn;lia.
Qed.
End Control.
End QaY8.
Module QaY9.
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
Import Qa1M Qa1O.
Local Opaque evaluate.
Import QaY6 QaY5 QaY7 QaY8.
Ltac closed_nat_range:=first[lia|solve[vm_compute;discriminate||reflexivity]].
Ltac divider_assignment:=first[apply Ycsj|apply Ycsk;[left;reflexivity|lia|lia] |apply Ycsk;[right;reflexivity|lia|lia] |apply Ycsl;first[solve[left;split;[reflexivity|split;closed_nat_range]]|solve[right;left;split;[reflexivity|lia]]|solve[right;right;split;[reflexivity|lia]]] |apply Ycsm;closed_nat_range|apply Ycsn;lia].
Ltac divider_audit_step:=first[solve[apply Ycsg;vm_compute;reflexivity] |apply counter_store;closed_nat_range|apply Ycst;[discriminate|discriminate|divider_assignment] |apply Ycsh;[closed_nat_range| |] |apply Ycsv;[closed_nat_range| |] |apply Ycsw;[lia|lia|closed_nat_range|vm_compute;reflexivity|] |apply Ycsu;[discriminate|discriminate|closed_nat_range|divider_assignment|] |apply Ycsq;[discriminate|discriminate|discriminate|closed_nat_range|] |apply Ycsr;[discriminate|discriminate|discriminate|closed_nat_range|reflexivity|]].
Theorem Ycsx {F} m n:2<=w2n n<=w2n m ->w2n m<=8 ->Ycsb(F:=F)(strlit "i")m n(Yh guestFn_divmnu)0 16/\ Ycsb(F:=F)(strlit "j")m n(Yh guestFn_divmnu)0 16.
Proof.
intros Low Cap;split;cbn[Yh guestFn_divmnu body];repeat divider_audit_step.
Qed.
End QaY9.
