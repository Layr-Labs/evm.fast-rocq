From Candidate Require Import ProofBatch0006 ProofBatch0051 ProofBatch0005 ProofBatch0004 ProofBatch0044 ProofBatch0012 ProofBatch0001 ProofBatch0000 ProofBatch0063 ProofBatch0049 ProofBatch0034 ProofBatch0035 ProofBatch0059 ProofBatch0045 ProofBatch0030 ProofBatch0009 ProofBatch0013 ProofBatch0028 ProofBatch0022 ProofBatch0007 ProofBatch0025 ProofBatch0037 ProofBatch0043 ProofBatch0014 ProofBatch0026 ProofBatch0029 ProofBatch0041 ProofBatch0008 ProofBatch0024 ProofBatch0038 ProofBatch0033 ProofBatch0031 ProofBatch0018 ProofBatch0003 ProofBatch0015 ProofBatch0050 ProofBatch0019 ProofBatch0016 ProofBatch0036 ProofBatch0039 ProofBatch0042 ProofBatch0023 ProofBatch0058 ProofBatch0011 ProofBatch0047 ProofBatch0040 ProofBatch0032 ProofBatch0010 ProofBatch0046 ProofBatch0052 ProofBatch0017 ProofBatch0056 ProofBatch0060 ProofBatch0048 ProofBatch0054 ProofBatch0027 ProofBatch0053 ProofBatch0055 ProofBatch0061.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Stdlib Require ZArith.

Module QbUV.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaCw QZj QhA Qb8u Qa91 Qa2W Qawe QaWl QZv Q2T QeR Qax Qae QarZ Qs4 Qln QaB Qba QaZ QU QQ.
Import finite_map.
Import panSem.
Import Qbx5 QbKo QeR Qax Qae Q2T QarZ Qa91 Qawe Qa2W QaWl Qs4 Qln Qbro QaB QU QaM QQ Qat QaT.
Import QbKn Qbx6 Qa0q QaWs QciU Qb1n QacM QZv QGH QaCw Qb8u QZ QpJ QkM QaDJ.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition resume_dispatch:prog 64:=
match resume_nonempty with Dec _ _ _ (Seq _ p)=>p|_=>Skip end.

Local Lemma resume_dispatch_shape:
resume_dispatch=If (Cmp asm.Equal (panLang.Load One(increment top_key(n2w 8))) (Const(n2w 1)))
resume_extension resume_branch.
Proof. reflexivity. Qed.

Theorem hash_entry_extras {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
evaluate(snd witness_loop,s)=(None,t) ->
exists entry last,
evaluate(selected_resume frame,entry)=(None,last) /\t=leave_local s last(strlit "hash") /\
mapped entry /\arena_pointers entry hp fp sp /\
witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest) /\
witness_forest entry hp lo hi kinds live /\
active_witness_records entry hp lo hi kinds live top(frame::rest) /\
separated_record_arrays (memory entry) top(frame::rest) kinds live /\
protected_witness_database entry db arr n lo hi end_db /\
(forall key w,key<>strlit "hash" ->has_word s key w ->has_word entry key w) /\
(forall a,memory entry a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w) /\
unchanged_above s entry(w2n sp).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Records Separated Db Disjoint Run.
rewrite(enter_resume s top Mode Top (proj1 Chain))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(hash & last & _ & Body & ->).
set(start:=set_var (strlit "hash")hash s)in Body.
destruct(seq_done _ _ _ _ Body)as(entry & Store & Dispatch).
assert(S:forall key w,key<>strlit "hash" ->has_word s key w ->has_word start key w).
{ intros key w Ne W;unfold start;apply bind_other;[congruence|exact W]. }
destruct(witness_resume_hash_keeps_forest start entry hp child lo hi kinds live Forest Live
(S (strlit "result")child ltac:(discriminate)Child) Store)as(New & G & L & Writes).
assert(HeadBound:w2n child+32<=w2n sp).
{ destruct Order as(Base & Heap & Fp & Sp & _).
change(2701131776<=w2n hp)in Base.
pose proof(live_child_header_bound kinds live hp child ltac:(lia)(proj1 Forest)Live);lia. }
destruct(hash_store_effect start entry child sp
(S (strlit "result")child ltac:(discriminate)Child) HeadBound Store)
as(_ & _ & Above).
assert(Locs:forall key w,key<>strlit "hash" ->has_word s key w ->has_word entry key w).
{ intros key w Ne W;unfold has_word;rewrite L;exact(S key w Ne W). }
assert(T:has_word entry top_key top)by exact(Locs top_key top ltac:(discriminate)Top).
assert(Limit:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Ch:witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest)).
{ apply(witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a (Low & _);apply Above,Low. }
assert(NewWrites:forall a,memory entry a<>memory s a ->witness_node_destination kinds live a).
{ intros a Changed;destruct(Writes a Changed)as(node & In & At).
exists node,24;split;[exact In|split;[|exact At]].
destruct(kinds node);cbn[trie_block_bytes];lia. }
destruct(active_records_avoid_witness_writes s entry hp lo hi kinds live top(frame::rest)
Records Separated (proj1 Forest)(fun a _=>NewWrites a))as(NewRecords & NewSeparated).
{ intros a A;apply Above.
pose proof(active_record_observations_in_scratch top(frame::rest)(memory s)(w2n sp)scratchEnd
a Chain Limit A);lia. }
assert(FinalDb:protected_witness_database entry db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
exact(witness_database_survives_node_writes s entry db arr n lo hi end_db
(w2n hp)kinds live Db (proj1 Forest)ltac:(pose proof(w2n_lt hp);lia) Disjoint Dom Endian NewWrites). }
assert(Arm:evaluate(selected_resume frame,entry)=(None,last)).
{ change(evaluate(resume_dispatch,entry)=(None,last))in Dispatch.
rewrite resume_dispatch_shape in Dispatch.
destruct Ch as(_ & _ & _ & Fields & _).
destruct frame;[eapply extension_kind_dispatch|eapply branch_kind_dispatch];
[exact T|exact Fields|exact Dispatch|exact T|exact(proj1(proj2 Fields))|exact Dispatch]. }
exists entry,last;split;[exact Arm|split;[reflexivity|]].
split;[exact(mapped_preserved _ _ _ _ Store M)|split;[unfold arena_pointers;rewrite G;exact Arena|]].
exact(conj Ch(conj New(conj NewRecords(conj NewSeparated(conj FinalDb(conj Locs(conj Writes Above))))))).
Qed.
Lemma extras_hash_writes {F}(s e:state 64 F)(hp:word 64) live kinds:trie_blocks(w2n hp)live kinds ->decoded_extras s live kinds ->
(forall a,memory e a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w) ->decoded_extras e live kinds.
Proof.
intros Blocks(Cache & Edges) W;pose proof(w2n_lt hp)as HpL.
assert(Keep:forall n o,live n ->o+8<=trie_block_bytes(kinds n) ->o<>24 ->memory e(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit O;destruct(decide(memory e(n+n2w o)%w=memory s(n+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
destruct(W _ Ch)as(m & Im & Eq);destruct(decide(n=m))as[->|Ne].
- pose proof(proj1 Blocks m Im);pose proof(trie_minimum_block(kinds m));apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- exact(block_words_differ hp n m live kinds o 24 Blocks In Im Ne Fit ltac:(pose proof(trie_minimum_block(kinds m));lia) Eq). }
split.
- intros n In;destruct(Cache n In)as(Al & Dom & Len);split;[exact Al|split;[exact Dom|]].
rewrite Keep by(first[exact In|pose proof(trie_minimum_block(kinds n));lia|lia]);exact Len.
- intros n In;pose proof(Edges n In)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite Keep by(first[exact In|rewrite K;cbn[trie_block_bytes];lia|lia]);exact E.
+ intros j J;unfold slot_at,slot_address;rewrite Keep by(first[exact In|rewrite K;cbn[trie_block_bytes];lia|lia]);exact(E j J).
Qed.
Lemma asm_transfer {F}(s t:state 64 F) top frames mode live kinds hi:asm_extras s top frames mode live kinds hi ->
memory t=memory s ->(mode=0 ->forall r,has_word t(strlit "result")r ->has_word s(strlit "result")r) ->
asm_extras t top frames mode live kinds hi.
Proof.
intros(X & R & D & Res) Mem H;unfold asm_extras,decoded_extras,witness_edges,slot_at in *;rewrite Mem.
split;[exact X|split;[exact R|split;[exact D|]]].
intros Z r Rt;exact(Res Z r(H Z r Rt)).
Qed.
End QbUV.

Module Qbmh.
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
Import QZv QZ QHf QOK QQr Qs4.
Open Scope N_scope.
 
Lemma nibble_cells_floor(key len:word 64) lo a:lo mod 8=0 ->lo<=w2n key ->w2n key+w2n len<dimword 64 ->
nibble_cells key(w2n len)a ->lo<=w2n a.
Proof.
intros Al Lo Fit(i & I & ->).
unfold byte_align;rewrite w2n_align;change(lo<=w2n(key+n2w i)%w/8*8).
rewrite frame_slot_offset by lia.
pose proof(N.div_mod lo 8 ltac:(discriminate)).
assert(lo/8<=(w2n key+i)/8)by(apply N.Div0.div_le_mono;lia).
nia.
Qed.
Lemma old_cells_survive {F}(s t:state 64 F)(hp:word 64) lo(live:word 64->Prop)(kinds ks:word 64->trie_block_kind):
path_cells_above s lo live kinds ->trie_blocks(w2n hp)live kinds ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,live n ->ks n=kinds n) ->
forall n,live n ->path_block(ks n) ->forall key len,memory t(n+n2w 32)%w=Word key ->memory t(n+n2w 40)%w=Word len ->
forall a,nibble_cells key(w2n len)a ->lo<=w2n a.
Proof.
intros Above Blocks Old Same n In Pb key len K L.
rewrite Same in Pb by exact In.
pose proof(proj1 Blocks n In)as Fit;pose proof(w2n_lt hp)as HpL.
assert(Big:56<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
assert(O32:w2n(n+n2w 32)%w=w2n n+32)by(apply frame_slot_offset;lia).
assert(O40:w2n(n+n2w 40)%w=w2n n+40)by(apply frame_slot_offset;lia).
rewrite Old in K by lia;rewrite Old in L by lia.
exact(Above n In Pb key len K L).
Qed.
Fixpoint record_above {F}(s:state 64 F)(top:word 64)(frames:list witness_frame)(lo:N):Prop:=
match frames with []=>True |f::rest=>
(f=ExtensionFrame ->forall key len,memory s(top+n2w 64)%w=panSem.Word key ->memory s(top+n2w 72)%w=panSem.Word len ->
forall a,nibble_cells key(w2n len)a ->lo<=w2n a) /\
record_above s(theWord(memory s top))rest lo end.
Lemma record_above_keep {F}(s t:state 64 F) lo top frames bound:
witness_chain(memory s)lo scratchEnd top frames ->record_above s top frames bound ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->
record_above t top frames bound.
Proof.
revert top lo;induction frames as[|f rest IH];intros top lo Ch RA Keep;[exact Logic.I|].
destruct Ch as(_ & Lo & Hi & _ & prev & Link & Tail);destruct RA as(Head & RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)
by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_above];split.
- intros E key len K L;rewrite KO in K,L by lia;exact(Head E key len K L).
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.


Lemma cells_above_lower {F}(s:state 64 F) b1 b2(live:word 64->Prop) kinds:b1<=b2 ->path_cells_above s b2 live kinds ->path_cells_above s b1 live kinds.
Proof. intros Le Ab n In Pb key len K L a A;pose proof(Ab n In Pb key len K L a A);lia. Qed.
End Qbmh.

Module Qa97.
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
Import QZj QZv QeR Qax Qae QarZ QbUH Qa5k QUk Qat QZ QO4 QT QU QQ Qs4 Qln Q2V QaFs QaG QpJ QaZ QaB Qba QY Qad QaNI QN Qci.
Import Parameters.
Import QZj QaNF Qa91 Qawe Qa2W QaWl Qa34 QZ QQ QpJ QU Qat QaT.
Import Qch5 Qbx5 QciT Qa0q QaWs QacM.
Import Qa96 QIk Qud QQr Qbho Quu QaQu QGH Qb1n Qu6 Qh9 QvE QQ4.
Import Qb0S Qbob QhA QciU QbUV Qcvq.
Import Qbmh QHf QOK.
Open Scope N_scope.
Local Opaque evaluate.
 
Fixpoint record_paths {F}(s:state 64 F)(top:word 64)(frames:list witness_frame)(floor:N)(live:word 64->Prop) kinds:Prop:=
match frames with []=>True |f::rest=>
(f=ExtensionFrame ->exists key len,memory s(top+n2w 64)%w=panSem.Word key /\memory s(top+n2w 72)%w=panSem.Word len /\
(len=n2w 0 \/nibble_slice s key len floor) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds)) /\
record_paths s(theWord(memory s top))rest floor live kinds end.
Lemma slice_survives {F}(s t:state 64 F)(hp next key len:word 64) live kinds more ks:
aligned 3 hp ->w2n hp<=w2n next ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
(len=n2w 0 \/nibble_slice s key len(w2n hp)) ->disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds) ->
(len=n2w 0 \/nibble_slice t key len(w2n next)) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell more ks).
Proof.
intros Al Grow D Be Old Fresh Same Sl Dj;pose proof(w2n_lt hp)as HL;split.
- destruct Sl as[Z|(Kf & Pre)];[now left|right].
split;[lia|].
apply(nibble_prefix_frame s t key(w2n len)hp D Be Old Kf Al);[pose proof(w2n_lt len);lia|lia|exact Pre].
- intros x Cx(m & Im & Lo & Hi).
destruct(Fresh m Im)as[Om|Nm].
+ apply(Dj x Cx);exists m;split;[exact Om|rewrite <-(Same m Om);lia].
+ destruct Cx as(i & I & ->).
destruct Sl as[Z|(Kf & _)];[subst len;change(w2n(n2w 0:word 64))with 0 in I;lia|].
rewrite byte_align_w2n in Lo.
assert(Pk:w2n(key+n2w i)%w=w2n key+i)by(apply frame_slot_offset;pose proof(w2n_lt len);lia).
rewrite Pk in Lo;pose proof(N.mul_div_le(w2n key+i)8 ltac:(discriminate));lia.
Qed.
Lemma record_paths_survive {F}(s t:state 64 F)(hp next:word 64) lo top frames live kinds more ks:
witness_chain(memory s)lo scratchEnd top frames ->
record_paths s top frames(w2n hp)live kinds ->aligned 3 hp ->w2n hp<=w2n next ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->
record_paths t top frames(w2n next)more ks.
Proof.
intros Ch RP Al Grow D Be Old Fresh Same Keep.
revert top lo Ch RP Keep;induction frames as[|f rest IH];intros top lo Ch RP Keep;[exact Logic.I|].
destruct Ch as(_ & Lo & Hi & _ & prev & Link & Tail);destruct RP as(Head & RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)
by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_paths];split.
- intros E;destruct(Head E)as(key & len & P & L & Sl & Dj).
destruct(slice_survives s t hp next key len live kinds more ks Al Grow D Be Old Fresh Same Sl Dj)as(Sl' & Dj').
exists key,len;split;[rewrite KO;[exact P|lia..]|split;[rewrite KO;[exact L|lia..]|split;[exact Sl'|exact Dj']]].
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.
 
Theorem ext_resume_keys {F}(s t:state 64 F) hp fp sp top child lo hi kinds live key len:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->live_child live child ->
witness_forest s hp lo hi kinds live ->
memory s(top+n2w 64)%w=panSem.Word key ->memory s(top+n2w 72)%w=panSem.Word len ->
evaluate(resume_extension,s)=(None,t) ->
memory t(hp+n2w 32)%w=panSem.Word key /\memory t(hp+n2w 40)%w=panSem.Word len.
Proof.
intros M Arena Order Top Child Live Forest K64 K72 Run.
destruct(seq_done _ _ _ _ Run)as(u & Guard & Rest).
pose proof(mpt_fail_guard _ _ s u (proj1 M)Guard)as ->.
destruct(normal_decl _ _ _ _ _ _ Rest)as(ck & z & _ & Tail & ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(seq_done _ _ _ _ Tail)as(v & Check & Build).
pose proof(mpt_fail_guard _ _ start v (proj1 M)Check)as ->.
destruct(normal_bind _ _ _ _ _ _ _ Build)as(args & pc & ls & rt & value & alloc & y & A & L & Call & Finish & ->).
assert(R:has_word start(strlit "result")child).
{ unfold start;exact(bind_other s (strlit "ck") ck (strlit "result") child ltac:(discriminate) Child). }
assert(TS:has_word start top_key top).
{ unfold start;exact(bind_other s (strlit "ck") ck top_key top ltac:(discriminate) Top). }
change(extra.OPT_MMAP(eval start)
[panLang.Load One(increment top_key(n2w 64));panLang.Load One(increment top_key(n2w 72));
Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment top_key(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment top_key(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(load_scalar_word start(increment top_key(n2w 64))(top+n2w 64)%w _(increment_eval start top_key top(n2w 64)TS)P)as(nib & -> & Pn).
destruct(load_scalar_word start(increment top_key(n2w 72))(top+n2w 72)%w _(increment_eval start top_key top(n2w 72)TS)Q)as(nl & -> & Qn).
change(memory s(top+n2w 64)%w=panSem.Word nib)in Pn;change(memory s(top+n2w 72)%w=panSem.Word nl)in Qn.
rewrite K64 in Pn;injection Pn as <-;rewrite K72 in Qn;injection Qn as <-.
cbn [eval option.OPTION_BIND]in A;rewrite R in A;injection A as <-.
change(lookup_code (code s) (strlit "node_new_ext")[ValWord key;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite (proj1 M),ext_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock start))in Call.
assert(Nib:has_word callee(strlit "nib")key).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nib")=Some(ValWord key)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:has_word callee(strlit "nlen")len).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nlen")=Some(ValWord len)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Ch:has_word callee(strlit "child")child).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "child")=Some(ValWord child)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(fresh_extension_witness_forest callee alloc hp fp sp key len child value lo hi kinds live
M Arena Order Nib Len Ch Live Forest Call)as((-> & Room & Lim & _ & Keep) & Allocated).
destruct(new_extension_fields callee alloc key len child(ValWord hp)(proj1 M)Nib Len Ch Call)
as(q & Eq & _ & F32 & F40 & _).
injection Eq as <-.
set(entry:=set_var (strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:has_word entry(strlit "ex")hp)by apply bind_same.
assert(T:has_word entry top_key top).
{ unfold entry,start,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(finish_witness_fields_keep_forest entry y (strlit "ex") (heap_next hp(n2w 56)) hp
top lo hi(extended_kind kinds hp extension_block)(fun n=>live n \/n=hp) Ex T (or_intror eq_refl) Allocated Finish)as(_ & _ & Bound).
pose proof(w2n_lt(heap_next hp(n2w 56))).
change(memory y(hp+n2w 32)%w=panSem.Word key /\memory y(hp+n2w 40)%w=panSem.Word len).
split;rewrite Bound;
first[exact F32|exact F40|intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia].
Qed.
 
Theorem ext_state_paths {F}(s t:state 64 F)(hp fp sp top child:word 64) lo hi rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->
witness_forest s hp lo hi kinds live ->
separated_graph_paths s(w2n hp)live kinds ->record_paths s top(ExtensionFrame::rest)(w2n hp)live kinds ->
evaluate(resume_extension,s)=(None,t) ->
let next:=heap_next hp(n2w 56) in
let ks:=extended_kind kinds hp extension_block in
let more:=fun node=>live node \/node=hp in
separated_graph_paths t(w2n next)more ks /\record_paths t(theWord(memory s top))rest(w2n next)more ks /\
(forall L,path_cells_above s L live kinds ->record_above s top(ExtensionFrame::rest)L ->
path_cells_above t L more ks /\record_above t(theWord(memory s top))rest L).
Proof.
intros M Arena Order Top Child Live Chain Forest Paths Recs Run next ks more.
pose proof Order as(HBase & _ & _ & _ & _ & HAl & _).
destruct(ext_resume_cells s t hp fp sp top child lo hi kinds live
M Arena Order Top Child Live Forest Run)as(New & Kept & _ & _).
pose proof Chain as(_ & Low & High & _ & saved & Link & Tail).
destruct(extension_resume_footprint s t hp fp sp top saved M Arena Order Top Link Low Run)as(_ & Above).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
destruct Recs as(Head & RecRest);destruct(Head eq_refl)as(key & len & K64 & K72 & Sl & Dj).
destruct(ext_resume_keys s t hp fp sp top child lo hi kinds live key len
M Arena Order Top Child Live Forest K64 K72 Run)as(N32 & N40).
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,extended_kind;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[trie_block_bytes]in Fit;lia. }
assert(Rise:w2n hp<=w2n next)by(pose proof(proj1(proj1 New)hp(or_intror eq_refl));unfold next;lia).
assert(Fresh:forall n,more n ->live n \/w2n hp<=w2n n)by(intros n[In| ->];[now left|right;lia]).
split;[|split].
- intros n[In| ->]Pb.
+ exact(old_paths_survive s t hp next live kinds more ks Paths(proj1 Forest)HAl Rise Dom Endian Kept Fresh OldKinds n In Pb).
+ destruct(slice_survives s t hp next key len live kinds more ks HAl Rise Dom Endian Kept Fresh OldKinds Sl Dj)as(Sl' & Dj').
exists key,len;split;[exact N32|split;[exact N40|split;[exact Sl'|exact Dj']]].
- rewrite Link;cbn[theWord];rewrite Link in RecRest;cbn[theWord]in RecRest.
apply(record_paths_survive s t hp next(w2n top+88)saved rest live kinds more ks Tail RecRest HAl Rise Dom Endian Kept Fresh OldKinds).
intros a A _ _ _;apply Above;lia.
- intros L Ab RA;destruct RA as(RH & RR);split.
+ intros n[In| ->]Pb kx lx Kx Lx ax Ax.
* exact(old_cells_survive s t hp L live kinds ks Ab(proj1 Forest)Kept OldKinds n In Pb kx lx Kx Lx ax Ax).
* rewrite N32 in Kx;injection Kx as <-;rewrite N40 in Lx;injection Lx as <-;exact(RH eq_refl key len K64 K72 ax Ax).
+ rewrite Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
exact(record_above_keep s t(w2n top+88)saved rest L Tail RR(fun a A _ _ _=>ltac:(apply Above;lia))).
Qed.
 
Lemma slice_writes {F}(s t:state 64 F)(key len:word 64) floor live kinds:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
(len=n2w 0 \/nibble_slice s key len floor) ->disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds) ->
len=n2w 0 \/nibble_slice t key len floor.
Proof.
intros Cap D Be W[Z|(Fit & Bytes)]Dj;[now left|right].
set(writes:=fun a=>memory t a<>memory s a).
assert(Within:writes_within writes(memory s)(memory t)).
{ intros a Na;destruct(decide(memory t a=memory s a))as[E|E];[exact E|exfalso;exact(Na E)]. }
assert(Sep:disjoint_cells(nibble_cells key(w2n len))writes).
{ intros a C Wa;destruct(W a Wa)as[L|Hi];[exact(Dj a C L)|pose proof(nibble_cells_below key len floor a Fit Cap C);lia]. }
pose proof(heap_frame(nibble_assertion(memaddrs s)(be s)key(w2n len))writes(memory s)(memory t)Within Sep Bytes)as Framed.
split;[exact Fit|].
intros i In;destruct(Framed i In)as(w & Word & Small);exists w;split;[unfold loaded_byte;rewrite D,Be;exact Word|exact Small].
Qed.
Lemma paths_writes {F}(s t:state 64 F) floor live kinds:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
(forall n,live n ->path_block(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w /\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w) ->
separated_graph_paths s floor live kinds ->separated_graph_paths t floor live kinds.
Proof.
intros Cap D Be W H Sep n In Pb;destruct(Sep n In Pb)as(key & len & P & L & Sl & Dj);destruct(H n In Pb)as(H32 & H40).
exists key,len;rewrite H32,H40;split;[exact P|split;[exact L|split;[exact(slice_writes s t key len floor live kinds Cap D Be W Sl Dj)|exact Dj]]].
Qed.
Lemma record_paths_writes {F}(s t:state 64 F) lo top frames floor live kinds:
witness_chain(memory s)lo scratchEnd top frames ->floor<dimword 64 ->
record_paths s top frames floor live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->
record_paths t top frames floor live kinds.
Proof.
intros Ch Cap RP D Be W Keep.
revert top lo Ch RP Keep;induction frames as[|f rest IH];intros top lo Ch RP Keep;[exact Logic.I|].
destruct Ch as(_ & Lo & Hi & _ & prev & Link & Tail);destruct RP as(Head & RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)
by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_paths];split.
- intros E;destruct(Head E)as(key & len & P & L & Sl & Dj).
exists key,len;split;[rewrite KO;[exact P|lia..]|split;[rewrite KO;[exact L|lia..]|split;[exact(slice_writes s t key len floor live kinds Cap D Be W Sl Dj)|exact Dj]]].
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.
 
Lemma hash_writes_cells {F}(s e:state 64 F)(hp:word 64) live kinds:trie_blocks(w2n hp)live kinds ->
(forall a,memory e a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w) ->
(forall a,memory e a<>memory s a ->live_node_cell live kinds a \/w2n hp<=w2n a) /\
(forall n,live n ->path_block(kinds n) ->memory e(n+n2w 32)%w=memory s(n+n2w 32)%w /\memory e(n+n2w 40)%w=memory s(n+n2w 40)%w).
Proof.
intros Blocks W;pose proof(w2n_lt hp)as HpL;split.
- intros a Ch;destruct(W a Ch)as(m & Im & ->);left;exists m;split;[exact Im|].
pose proof(proj1 Blocks m Im);pose proof(trie_minimum_block(kinds m));rewrite frame_slot_offset by lia;lia.
- assert(Keep:forall n o,live n ->o+8<=trie_block_bytes(kinds n) ->o<>24 ->memory e(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit O;destruct(decide(memory e(n+n2w o)%w=memory s(n+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
destruct(W _ Ch)as(m & Im & Eq);destruct(decide(n=m))as[->|Ne].
+ pose proof(proj1 Blocks m Im);pose proof(trie_minimum_block(kinds m));apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ exact(block_words_differ hp n m live kinds o 24 Blocks In Im Ne Fit ltac:(pose proof(trie_minimum_block(kinds m));lia) Eq). }
intros n In Pb;assert(R:48<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Keep;first[exact In|lia].
Qed.
Local Lemma chain_unique_local m lo lo' hi top fs fs':witness_chain m lo hi top fs ->witness_chain m lo' hi top fs' ->fs=fs'.
Proof.
revert top lo lo' fs';induction fs as[|f rest IH];intros top lo lo' fs' A B;destruct fs' as[|g more].
- reflexivity.
- destruct B as(NZ & _);cbn in A;contradiction.
- destruct A as(NZ & _);cbn in B;contradiction.
- destruct A as(_ & _ & _ & Ff & prev & L & Ta);destruct B as(_ & _ & _ & Fg & prev' & L' & Tb).
rewrite L in L';injection L' as <-.
assert(f=g)as ->.
{ destruct f as[|i],g as[|j];cbn in Ff,Fg.
- reflexivity.
- destruct Fg as(_ & T2 & _);rewrite Ff in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(_ & T2 & _);rewrite Fg in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(Ii & _ & Ci);destruct Fg as(Ij & _ & Cj);rewrite Ci in Cj;injection Cj as Cj.
change(dimword 64)with 18446744073709551616 in Cj.
rewrite !N.mod_small in Cj by lia;subst;reflexivity. }
f_equal;exact(IH prev _ _ more Ta Tb).
Qed.
 
Theorem branch_state_paths {F}(s t:state 64 F)(hp fp sp top child:word 64) lo hi slot rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->
separated_record_arrays (memory s) top(BranchFrame slot::rest) kinds live ->
hi<=w2n hp ->
separated_graph_paths s(w2n hp)live kinds ->record_paths s top(BranchFrame slot::rest)(w2n hp)live kinds ->
evaluate(resume_branch,s)=(None,t) ->
separated_graph_paths t(w2n hp)live kinds /\
(forall L,path_cells_above s L live kinds ->path_cells_above t L live kinds) /\
(forall parent frames,has_word t top_key parent ->witness_chain(memory t)(w2n sp)scratchEnd parent frames ->
record_paths t parent frames(w2n hp)live kinds /\
forall L,record_above s top(BranchFrame slot::rest)L ->record_above t parent frames L).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Hi Paths RecP Run.
pose proof Record as (ds & saved & Extent & Desc & (branch & Branch & Kind & Br) & Link & Older).
pose proof Desc as (Ds & _).
pose proof Sep as (ds' & saved' & D & L & Ranges & OlderRanges).
rewrite Ds in D;injection D as Eq;subst ds'.
rewrite Link in L;injection L as Eq;subst saved'.
pose proof Chain as(_ & Low & High & Fields & _).
pose proof Fields as(Index & _).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(HP:w2n hp<=w2n sp)by(destruct Order as(_ & Heap & Fp & Sp & _);lia).
pose proof(w2n_lt hp)as HpL.
destruct(branch_resume_len s t hp fp sp branch top child ds slot lo hi kinds live
M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(lia)
Branch Kind Live Low ltac:(lia) Forest Run)as(_ & Parent & Keep & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
pose proof(proj1(proj1 Forest)branch Branch)as BFit;rewrite Kind in BFit;cbn[trie_block_bytes]in BFit.
assert(Bo:forall o,o<176 ->w2n(branch+n2w o)%w=w2n branch+o)by(intros o O;apply frame_slot_offset;lia).
assert(To:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)
by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia).
assert(Sl:w2n(slot_address branch slot)=w2n branch+32+slot*8)by(unfold slot_address;rewrite Bo by lia;lia).
assert(Ex:forall a,memory t a<>memory s a ->live_node_cell live kinds a \/w2n hp<=w2n a).
{ intros a Ch;destruct(N.lt_ge_cases(w2n a)(w2n hp))as[Lt|Ge];[|now right].
destruct(decide(a=slot_address branch slot))as[->|Ns].
- left;exists branch;split;[exact Branch|rewrite Kind,Sl;cbn[trie_block_bytes];lia].
- destruct(classical_dec(exists off,witness_branch_value_offset off /\a=(branch+n2w off)%w))as[(off & Off & ->)|Out].
+ left;exists branch;split;[exact Branch|].
rewrite Kind;cbn[trie_block_bytes];rewrite Bo by(destruct Off as[->|[->|[->| ->]]];lia).
destruct Off as[->|[->|[->| ->]]];lia.
+ exfalso;apply Ch,Keep;[left;exact Lt|intros off Off E;apply Out;exists off;auto|exact Ns| |];
intros ->;rewrite To in Lt by lia;lia. }
assert(Other:forall n o,live n ->n<>branch ->o+8<=trie_block_bytes(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Ne Fit;pose proof(proj1(proj1 Forest)n In)as NF.
assert(A:w2n(n+n2w o)%w=w2n n+o)by(apply frame_slot_offset;lia).
apply Keep;[left;lia| |exact(block_words_differ hp n branch live kinds o(32+slot*8)(proj1 Forest)In Branch Ne Fit ltac:(rewrite Kind;cbn[trie_block_bytes];lia))| |].
- intros off Off;apply(block_words_differ hp n branch live kinds o off(proj1 Forest)In Branch Ne Fit).
rewrite Kind;cbn[trie_block_bytes];destruct Off as[->|[->|[->| ->]]];lia.
- intro E;apply(f_equal w2n)in E;rewrite A,To in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite A,To in E by lia;lia. }
assert(Hd:forall n,live n ->path_block(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w /\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w).
{ intros n In Pb;assert(Ne:n<>branch)by(intros ->;rewrite Kind in Pb;destruct Pb as[E|E];discriminate E).
assert(R:48<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Other;first[exact In|exact Ne|lia]. }
split;[exact(paths_writes s t(w2n hp)live kinds HpL Dom Endian Ex Hd Paths)|].
split;[intros L Ab n In Pb kx lx Kx Lx ax Ax;rewrite(proj1(Hd n In Pb))in Kx;rewrite(proj2(Hd n In Pb))in Lx;exact(Ab n In Pb kx lx Kx Lx ax Ax)|].
assert(KeepR:forall a,w2n sp<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a).
{ intros a A N32 N40 _;apply Keep;[right;exact A| |intros ->;rewrite Sl in A;lia|exact N32|exact N40].
intros off Off ->;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
assert(RT:record_paths t top(BranchFrame slot::rest)(w2n hp)live kinds).
{ apply(record_paths_writes s t(w2n sp)top(BranchFrame slot::rest)(w2n hp)live kinds Chain HpL RecP Dom Endian Ex).
intros a A N32 N40 _;apply Keep;[right;exact A| |intros ->;rewrite Sl in A;lia|exact N32|exact N40].
intros off Off ->;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
destruct RT as(_ & RT).
assert(LinkT:memory t top=panSem.Word saved).
{ rewrite Keep;[exact Link|right;exact Low| |intros E;apply(f_equal w2n)in E;rewrite Sl in E;lia| |];
[intros off Off E;apply(f_equal w2n)in E;rewrite Bo in E by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia|
intro E;apply(f_equal w2n)in E;rewrite To in E by lia;lia..]. }
rewrite LinkT in RT;cbn[theWord]in RT.
assert(RAT:forall L,record_above s top(BranchFrame slot::rest)L ->record_above t saved rest L).
{ intros L RA;destruct(record_above_keep s t(w2n sp)top _ L Chain RA KeepR)as(_ & R2);rewrite LinkT in R2;exact R2. }
destruct(resume_branch_decreases s t hp fp sp scratchEnd branch top child slot rest 0
M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)
as(parent0 & frames0 & mode & P & _ & _ & Current & _ & Cases).
pose proof(Parent saved Link)as Saved.
intros parent frames Pt Ct.
assert(PE:parent=parent0)by(unfold has_word in Pt,P;rewrite P in Pt;injection Pt as E;exact(eq_sym E)).
subst parent;rewrite(chain_unique_local _ _ _ _ _ _ _ Ct Current).
assert(PS:parent0=(if slot <? 15 then top else saved)).
{ unfold has_word in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
destruct Cases as[(Small & _ & -> & ->)|(Last & _ & -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in PS;subst parent0.
split;[cbn[record_paths];split;[intro E;discriminate E|rewrite LinkT;exact RT]|].
intros L RA;cbn[record_above];split;[intro E;discriminate E|rewrite LinkT;exact(RAT L RA)].
- assert(LtFalse:(slot <? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in PS;subst parent0;exact(conj RT RAT).
Qed.
End Qa97.

Module Qa6M.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.

Import QaT QaA.
Import Qanf Qats Qarb Qu6 QaWs QacM Qatc Qs4 QxY Qvp QhJ Qae QpJ QkM Qbje Qad Qes.
 
Lemma node_field_keep(hp n:word 64) live kinds (os:list N)(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->(forall o,List.In o os ->o+8<=trie_block_bytes(kinds n)) ->
(forall a,m' a<>m a ->exists o,List.In o os /\a=(n+n2w o)%w) ->
forall k o,live k ->o+8<=trie_block_bytes(kinds k) ->(k<>n \/~List.In o os) ->m'(k+n2w o)%w=m(k+n2w o)%w.
Proof.
intros Blocks In Os W k o Ik Fit Out.
destruct(decide(m'(k+n2w o)%w=m(k+n2w o)%w))as[E|Ch];[exact E|exfalso].
destruct(W _ Ch)as(o' & I' & Eq).
pose proof(Os o' I')as F';pose proof(w2n_lt hp);pose proof(proj1 Blocks n In);pose proof(proj1 Blocks k Ik).
destruct(decide(k=n))as[->|Ne].
- apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia.
destruct Out as[Ne|No];[exact(Ne eq_refl)|apply No;replace o with o' by lia;exact I'].
- exact(block_words_differ hp k n live kinds o o' Blocks Ik In Ne Fit F' Eq).
Qed.
 
Lemma structural_offset kinds live a:structural_cell kinds live a ->
exists k o,live k /\a=(k+n2w o)%w /\o+8<=trie_block_bytes(kinds k) /\(o=0 \/(kinds k=extension_block /\o=48) \/(kinds k=branch_block /\32<=o)).
Proof.
intros(k & Ik & Edge);exists k.
destruct Edge as[->|Edge].
- exists 0;rewrite(proj1 WORD_ADD_0 k);split;[exact Ik|split;[reflexivity|split;[pose proof(trie_minimum_block(kinds k));lia|now left]]].
- destruct(kinds k)eqn:K;try contradiction.
+ exists 48;subst a;split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[trie_block_bytes];lia|right;left;auto]]].
+ destruct Edge as(i & Ii & ->);exists(32+i*8);split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[trie_block_bytes];lia|right;right;split;[reflexivity|lia]]]].
Qed.
 
Theorem witness_memory_invalidate h hp kinds live n(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->holds(witness_memory h hp kinds live)m ->
(forall a,m' a=if decide(List.In a[(n+n2w 8)%w;(n+n2w 16)%w;(n+n2w 24)%w]) then panSem.Word(n2w 0) else m a) ->
holds(witness_memory h hp kinds live)m'.
Proof.
intros Blocks In((G & V & C & E & B) & A) Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[8;16;24] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide _)as[I|_];[|contradiction].
destruct I as[<-|[<-|[<-|[]]]];[exists 8|exists 16|exists 24];(split;[cbn;tauto|reflexivity]). }
assert(Os:forall o,List.In o[8;16;24] ->o+8<=trie_block_bytes(kinds n))
by(intros o Io;pose proof(trie_minimum_block(kinds n));destruct Io as[<-|[<-|[<-|[]]]];lia).
pose proof(node_field_keep hp n live kinds[8;16;24]m m' Blocks In Os W)as Field.
assert(Kf:forall k o,live k ->o+8<=trie_block_bytes(kinds k) ->(o=0 \/32<=o) ->m'(k+n2w o)%w=m(k+n2w o)%w).
{ intros k o Ik Fit O;apply Field;[exact Ik|exact Fit|right;intros[<-|[<-|[<-|[]]]];lia]. }
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(structural_offset kinds live a Cell)as(k & o & Ik & -> & Fit & O).
apply Kf;[exact Ik|exact Fit|destruct O as[->|[(_ & ->)|(_ & O)]];lia].
- apply(holds_local _ m m');[|exact V].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(k & off & Ik & -> & Fit & O).
apply Kf;[exact Ik|exact Fit|destruct O as[(_ & O)|(_ & O)];lia].
- intros k Ik;destruct(C k Ik)as(Al & D & Len);split;[exact Al|split;[exact D|]].
destruct(decide(k=n))as[->|Ne].
+ rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];change(w2n(n2w 0:word 64))with 0;lia|].
exfalso;apply No;right;left;reflexivity.
+ rewrite Field;[exact Len|exact Ik|pose proof(trie_minimum_block(kinds k));lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+ rewrite Kf;[exact Ek|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|lia].
+ intros i I;unfold slot_at,slot_address;rewrite Kf;[exact(Ek i I)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|lia].
- intros k off Ik Key;pose proof(value_field_room _ _ Key)as R.
assert(O:48<=off)by(destruct(kinds k);cbn in Key;try discriminate;injection Key as <-;lia).
rewrite !Kf by(first[exact Ik|lia]);exact(A k off Ik Key).
Qed.
 
Theorem witness_memory_leaf_payload h hp kinds live n ptr len(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->kinds n=leaf_block ->holds(witness_memory h hp kinds live)m ->
setter_value hp h kinds live ptr len ->
(forall a,m' a=if decide(a=(n+n2w 56)%w) then panSem.Word len else if decide(a=(n+n2w 48)%w) then panSem.Word ptr else m a) ->
holds(witness_memory h hp kinds live)m'.
Proof.
intros Blocks In Kn((G & V & C & E & B) & A)(Rg & Apart) Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[48;56] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide(a=(n+n2w 56)%w))as[->|_];[exists 56;split;[cbn;tauto|reflexivity]|].
destruct(decide(a=(n+n2w 48)%w))as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[48;56] ->o+8<=trie_block_bytes(kinds n))
by(intros o Io;rewrite Kn;cbn[trie_block_bytes];destruct Io as[<-|[<-|[]]];lia).
pose proof(node_field_keep hp n live kinds[48;56]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn in NF;pose proof(w2n_lt hp)as HpL.
assert(N48:m'(n+n2w 48)%w=panSem.Word ptr).
{ rewrite Mem;destruct(decide _)as[E56|_];[apply(f_equal w2n)in E56;rewrite !frame_slot_offset in E56 by lia;lia|].
destruct(decide _)as[_|No];[reflexivity|contradiction]. }
assert(N56:m'(n+n2w(48+8))%w=panSem.Word len)by(rewrite Mem;destruct(decide _)as[_|No];[reflexivity|exfalso;apply No;reflexivity]).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(structural_offset kinds live a Cell)as(k & o & Ik & -> & Fit & O).
apply Field;[exact Ik|exact Fit|].
destruct(decide(k=n))as[->|Ne];[right|now left].
destruct O as[->|[(K & _)|(K & _)]];[cbn;lia|rewrite Kn in K;discriminate K|rewrite Kn in K;discriminate K].
- intros k off Ik Key;destruct(V k off Ik Key)as(D1 & D2 & Old);split;[exact D1|split;[exact D2|]].
destruct(decide(k=n))as[->|Ne].
+ rewrite Kn in Key;cbn in Key;injection Key as <-;rewrite N48,N56;exact Rg.
+ pose proof(value_field_room _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact Old.
- intros k Ik;destruct(C k Ik)as(Al & D & Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(trie_minimum_block(kinds k));lia|].
destruct(decide(k=n))as[->|Ne];[right;cbn;lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
intros i I;unfold slot_at,slot_address;rewrite Field;[exact(Ek i I)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
- intros k off Ik Key;destruct(decide(k=n))as[->|Ne].
+ rewrite Kn in Key;cbn in Key;injection Key as <-;rewrite N48,N56;cbn[theWord];exact Apart.
+ pose proof(value_field_room _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact(A k off Ik Key).
Qed.
 
Definition witness_setter_at {F}(s:state 64 F) h ptr len hp out sec live kinds:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\(forall n,live n ->key_workspace_end out<=w2n n) /\
(forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
trie_blocks(w2n hp)live kinds /\(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\
holds(witness_memory h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=panSem.Word sec /\setter_value hp h kinds live ptr len.


Lemma witness_setter_at_transfer {F}(s t:state 64 F) h ptr len hp out sec live kinds:
witness_setter_at s h ptr len hp out sec live kinds ->globals t=globals s ->
holds(witness_memory h hp kinds live)(memory t) ->memory t(h+n2w 8)%w=memory s(h+n2w 8)%w ->
witness_setter_at t h ptr len hp out sec live kinds.
Proof.
intros(P & O & R & K & Kn & Ap & B & Fl & _ & Sec & V) G Mem H8.
unfold witness_setter_at,heap_ptr_at in *;rewrite G,H8.
exact(conj P(conj O(conj R(conj K(conj Kn(conj Ap(conj B(conj Fl(conj Mem(conj Sec V)))))))))).
Qed.
 
Lemma handle_word_apart(h hp n:word 64) kinds live o:
trie_blocks(w2n hp)live kinds ->live n ->(w2n n+trie_block_bytes(kinds n)<=w2n h \/w2n h+16<=w2n n) ->
w2n h+16<=w2n hp ->o+8<=trie_block_bytes(kinds n) ->(h+n2w 8)%w<>(n+n2w o)%w.
Proof.
intros Blocks In Ap Room Fit E;pose proof(proj1 Blocks n In);pose proof(w2n_lt hp).
apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
Qed.
 
Theorem witness_setter_invalidate {F}(s t:state 64 F) h ptr len hp out sec live kinds n:
code s=guest_table ->witness_setter_at s h ptr len hp out sec live kinds ->live n ->has_word s(strlit "node")n ->
evaluate(invalidate_site,s)=(None,t) ->witness_setter_at t h ptr len hp out sec live kinds.
Proof.
intros C St In N Run;pose proof St as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
destruct(invalidate_call_words s t n C N Run)as(G & W).
apply(witness_setter_at_transfer s t h ptr len hp out sec live kinds St G).
- exact(witness_memory_invalidate h hp kinds live n(memory s)(memory t)Blocks In Mem W).
- rewrite W;destruct(decide _)as[I|_];[exfalso|reflexivity].
pose proof(trie_minimum_block(kinds n)).
destruct I as[E|[E|[E|[]]]];
[refine(handle_word_apart h hp n kinds live 8 Blocks In(Ap n In)Room _(eq_sym E))|
refine(handle_word_apart h hp n kinds live 16 Blocks In(Ap n In)Room _(eq_sym E))|
refine(handle_word_apart h hp n kinds live 24 Blocks In(Ap n In)Room _(eq_sym E))];lia.
Qed.
 
Theorem witness_setter_matched_leaf {F}(s t:state 64 F) h ptr len hp out sec live kinds n ret:
witness_setter_at s h ptr len hp out sec live kinds ->live n ->kinds n=leaf_block ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(replace_leaf_payload,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\witness_setter_at t h ptr len hp out sec live kinds /\witness_returned_root t h n.
Proof.
intros St In K N P L E;pose proof St as(Ptr & Hash & Room & Low & Above & Ap & Blocks & Fl & Mem & Sec & V).
unfold replace_leaf_payload in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q s t ret eq_refl E) as(u & W1 & Rest) end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q u t ret eq_refl Rest) as(v & W2 & End) end.
destruct(header_store s u (strlit "node") n 48 (Var Local(strlit "vptr")) ptr N P W1) as(Loc1 & G1 & S1).
assert(Nu:has_word u(strlit "node")n) by(unfold has_word;rewrite Loc1;exact N).
assert(Lu:has_word u(strlit "vlen")len) by(unfold has_word;rewrite Loc1;exact L).
destruct(header_store u v (strlit "node") n 56 (Var Local(strlit "vlen")) len Nu Lu W2) as(Loc2 & G2 & S2).
assert(Nv:has_word v(strlit "node")n) by(unfold has_word;rewrite Loc2;exact Nu).
destruct(encoding_return v _ (Var Local(strlit "node"))n ret Nv End) as(-> & ->).
assert(Mv:holds(witness_memory h hp kinds live)(memory v)).
{ apply(witness_memory_leaf_payload h hp kinds live n ptr len(memory s)(memory v)Blocks In K Mem V).
intros a;rewrite S2,S1;reflexivity. }
assert(H8:memory v(h+n2w 8)%w=memory s(h+n2w 8)%w).
{ pose proof(proj1 Blocks n In)as NF;rewrite K in NF;cbn[trie_block_bytes]in NF.
rewrite S2,S1;destruct(decide _)as[E56|_];[exfalso;exact(handle_word_apart h hp n kinds live 56 Blocks In(Ap n In)Room ltac:(rewrite K;cbn[trie_block_bytes];lia)E56)|].
destruct(decide _)as[E48|_];[exfalso;exact(handle_word_apart h hp n kinds live 48 Blocks In(Ap n In)Room ltac:(rewrite K;cbn[trie_block_bytes];lia)E48)|reflexivity]. }
assert(Sv:witness_setter_at v h ptr len hp out sec live kinds)
by exact(witness_setter_at_transfer s v h ptr len hp out sec live kinds St(eq_trans G2 G1)Mv H8).
split;[reflexivity|split;[exact Sv|]].
pose proof Sv as(Ptr' & Hash' & _ & _ & _ & _ & _ & _ & Mem' & Sec' & _).
exists hp,out,sec,live,kinds;exact(conj Ptr'(conj Hash'(conj Room(conj Low(conj Above(conj Ap(conj Blocks(conj Fl(conj Mem'(conj Sec'(or_intror In))))))))))).
Qed.
End Qa6M.

Module Qa4d.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.

Import QaT QaA.
Import Qanf Qats Qarb Qu6 QaWs QacM Qatc Qs4 QxY Qvp QhJ Qae QpJ QkM Qbje Qad Qes.
Import Qa6M QeB.
 
Lemma setter_value_grow(hp hp' h:word 64) kinds ks live more p l:
setter_value hp h kinds live p l ->w2n hp<=w2n hp' ->(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
setter_value hp' h ks more p l.
Proof.
intros((Ln & Rg) & Ap) G Fresh Same;split;[split;[exact Ln|]|exact Ap].
intros Pos;destruct(Rg Pos)as(D & Sp & En & Dj);split;[exact D|split;[exact Sp|split;[lia|]]].
intros n Mn;destruct(Fresh n Mn)as[In|Up];[rewrite(Same n In);exact(Dj n In)|left;lia].
Qed.
Lemma pool_value_setter h hp kinds live m n off:
holds(witness_memory h hp kinds live)m ->live n ->trie_value_offset(kinds n)=Some off ->
setter_value hp h kinds live(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w)).
Proof.
intros((_ & V & _) & A) In Key;destruct(V n off In Key)as(_ & _ & Rg);split;[exact Rg|exact(A n off In Key)].
Qed.
Lemma structural_offset_exact kinds live a:structural_cell kinds live a ->
exists k o,live k /\a=(k+n2w o)%w /\o+8<=trie_block_bytes(kinds k) /\
(o=0 \/(kinds k=extension_block /\o=48) \/(kinds k=branch_block /\exists i,i<16 /\o=32+i*8)).
Proof.
intros(k & Ik & Edge);exists k.
destruct Edge as[->|Edge].
- exists 0;rewrite(proj1 WORD_ADD_0 k);split;[exact Ik|split;[reflexivity|split;[pose proof(trie_minimum_block(kinds k));lia|now left]]].
- destruct(kinds k)eqn:K;try contradiction.
+ exists 48;subst a;split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[trie_block_bytes];lia|right;left;auto]]].
+ destruct Edge as(i & Ii & ->);exists(32+i*8);split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[trie_block_bytes];lia|right;right;split;[reflexivity|exists i;auto]]]].
Qed.
 
Theorem witness_memory_branch_payload h hp kinds live n ptr len(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->kinds n=branch_block ->holds(witness_memory h hp kinds live)m ->
setter_value hp h kinds live ptr len ->
(forall a,m' a=if decide(a=(n+n2w 168)%w) then panSem.Word len else if decide(a=(n+n2w 160)%w) then panSem.Word ptr else m a) ->
holds(witness_memory h hp kinds live)m'.
Proof.
intros Blocks In Kn((G & V & C & E & B) & A)(Rg & Apart) Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[160;168] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide(a=(n+n2w 168)%w))as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|].
destruct(decide(a=(n+n2w 160)%w))as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[160;168] ->o+8<=trie_block_bytes(kinds n))
by(intros o Io;rewrite Kn;cbn[trie_block_bytes];destruct Io as[<-|[<-|[]]];lia).
pose proof(node_field_keep hp n live kinds[160;168]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
assert(N160:m'(n+n2w 160)%w=panSem.Word ptr).
{ rewrite Mem;destruct(decide _)as[E1|_];[apply(f_equal w2n)in E1;rewrite !frame_slot_offset in E1 by lia;lia|].
destruct(decide _)as[_|No];[reflexivity|contradiction]. }
assert(N168:m'(n+n2w(160+8))%w=panSem.Word len)by(rewrite Mem;destruct(decide _)as[_|No];[reflexivity|exfalso;apply No;reflexivity]).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(structural_offset_exact kinds live a Cell)as(k & o & Ik & -> & Fit & O).
apply Field;[exact Ik|exact Fit|].
destruct(decide(k=n))as[->|Ne];[right|now left].
destruct O as[->|[(K & _)|(K & i & Ii & ->)]];[cbn;lia|rewrite Kn in K;discriminate K|intros[E1|[E1|[]]];lia].
- intros k off Ik Key;destruct(V k off Ik Key)as(D1 & D2 & Old);split;[exact D1|split;[exact D2|]].
destruct(decide(k=n))as[->|Ne].
+ rewrite Kn in Key;cbn in Key;injection Key as <-;rewrite N160,N168;exact Rg.
+ pose proof(value_field_room _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact Old.
- intros k Ik;destruct(C k Ik)as(Al & D & Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(trie_minimum_block(kinds k));lia|].
destruct(decide(k=n))as[->|Ne];[right;intros[E1|[E1|[]]];lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ intros i I;unfold slot_at,slot_address;rewrite Field;[exact(Ek i I)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|].
destruct(decide(k=n))as[->|Ne];[right;intros[E1|[E1|[]]];lia|now left].
- intros k off Ik Key;destruct(decide(k=n))as[->|Ne].
+ rewrite Kn in Key;cbn in Key;injection Key as <-;rewrite N160,N168;cbn[theWord];exact Apart.
+ pose proof(value_field_room _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact(A k off Ik Key).
Qed.
 
Theorem witness_memory_branch_slot h hp kinds live n i c(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->kinds n=branch_block ->i<16 ->live_child live c ->c<>n ->
holds(witness_memory h hp kinds live)m ->
(forall a,m' a=if decide(a=slot_address n i) then panSem.Word c else m a) ->
holds(witness_memory h hp kinds live)m'.
Proof.
intros Blocks In Kn I Child Ne((G & V & C & E & B) & A) Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[32+i*8] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[32+i*8] ->o+8<=trie_block_bytes(kinds n))
by(intros o Io;rewrite Kn;cbn[trie_block_bytes];destruct Io as[<-|[]];lia).
pose proof(node_field_keep hp n live kinds[32+i*8]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
assert(Out:forall o,o<>32+i*8 ->~List.In o[32+i*8])by(intros o O[E'|[]];lia).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- intros k Ik;destruct(G k Ik)as(Tag & Ed).
assert(T0:m' k=m k).
{ pose proof(Field k 0 Ik ltac:(pose proof(trie_minimum_block(kinds k));lia))as X.
rewrite(proj1 WORD_ADD_0 k)in X;apply X;destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left]. }
rewrite T0;split;[exact Tag|].
destruct(kinds k)eqn:K;cbn[stored_edges]in Ed|-*;try exact Ed.
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ed|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ intros j J;destruct(decide(k=n))as[->|Nk].
* destruct(decide(j=i))as[->|Nj].
-- unfold slot_at;rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];exact Child|exfalso;apply No;reflexivity].
-- unfold slot_at,slot_address;rewrite Field;[exact(Ed j J)|exact In|rewrite Kn;cbn[trie_block_bytes];lia|right;apply Out;lia].
* unfold slot_at,slot_address;rewrite Field;[exact(Ed j J)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
- apply(holds_local _ m m');[|exact V].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(k & off & Ik & -> & Fit & O).
apply Field;[exact Ik|exact Fit|destruct(decide(k=n))as[->|Nk];[right;apply Out;destruct O as[(K & _)|(_ & O)];[rewrite Kn in K;discriminate K|lia]|now left]].
- intros k Ik;destruct(C k Ik)as(Al & D & Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(trie_minimum_block(kinds k));lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ intros j J;destruct(decide(k=n))as[->|Nk].
* destruct(decide(j=i))as[->|Nj].
-- unfold slot_at;rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];exact Ne|exfalso;apply No;reflexivity].
-- unfold slot_at,slot_address;rewrite Field;[exact(Ek j J)|exact In|rewrite Kn;cbn[trie_block_bytes];lia|right;apply Out;lia].
* unfold slot_at,slot_address;rewrite Field;[exact(Ek j J)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
- intros k off Ik Key;pose proof(value_field_room _ _ Key)as R.
assert(Ok:forall o,o=off \/o=off+8 ->m'(k+n2w o)%w=m(k+n2w o)%w).
{ intros o Oo;apply Field;[exact Ik|destruct Oo as[->| ->];lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;rewrite Kn in Key;cbn in Key;injection Key as <-;lia|now left]. }
rewrite(Ok off(or_introl eq_refl)),(Ok(off+8)(or_intror eq_refl));exact(A k off Ik Key).
Qed.
End Qa4d.

Module QaY6.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK QpJ QZ QaN QvX QcJ.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.

Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V.
Import QaW QmP.

Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QaWe.

Import Q7t Q1Q QaT QaA QaL QJZ QaAf Qau Qao.
Import Qa73.
Import QMX Qa6E QXl Qanf Qs4.
Import alist.
Import finite_map.
Import option.
Import alignment.
Import Parameters SourceSemantics.
Import panSem.
Import asm.

Import Base.
Import Qa6E QJZ Qu6 QaDJ QkM QpJ QacM QeB Qatc Qanf QtF QeE Qad QaG.
Import Qats Qbrf QcB QcX Qa0q QuZ Qat QbFK Qbs.
Import alignment.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import alignment.
Import Qarb Qats Qa6M Qa4d Qat Qa0q QeB Qs4 QbFK Qbrf Qdj Qbe6 QJ3 QacM Qu6 QkM QpJ Qad QaWs Qatc Qbje.
 
Definition witness_pool_at {F}(s:state 64 F) h hp out sec live kinds:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\(forall n,live n ->key_workspace_end out<=w2n n) /\
(forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
trie_blocks(w2n hp)live kinds /\(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\
holds(witness_memory h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=panSem.Word sec.
Lemma witness_setter_at_pool {F}(s:state 64 F) h ptr len hp out sec live kinds:
witness_setter_at s h ptr len hp out sec live kinds <->witness_pool_at s h hp out sec live kinds /\setter_value hp h kinds live ptr len.
Proof.
split.
- intros(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11);exact(conj(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9 A10))))))))) A11).
- intros((A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10) & A11);exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9(conj A10 A11)))))))))).
Qed.
 
Theorem witness_pool_fresh {F}(s t:state 64 F) h hp out sec live kinds size value k:
witness_pool_at s h hp out sec live kinds ->fresh_node s t hp size value ->
trie_block_bytes k<=size ->sourceBase<=w2n hp ->aligned 3 hp ->
memory t hp=panSem.Word(trie_block_tag k) ->stored_edges(fun x=>live x \/x=hp)k(memory t)hp ->
w2n(theWord(memory t(hp+n2w 16)%w))<=heapEnd ->
match k with extension_block=>theWord(memory t(hp+n2w 48)%w)<>hp|branch_block=>forall i,i<16 ->slot_at(memory t)hp i<>hp|_=>True end ->
(forall off,trie_value_offset k=Some off ->setter_value hp h kinds live(theWord(memory t(hp+n2w off)%w))(theWord(memory t(hp+n2w(off+8))%w))) ->
witness_pool_at t h(heap_next hp(n2w size))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp k).
Proof.
intros(Ptr & Hash & Room & Low & Above & Ap & Blocks & Fl & Mem & Sec)(-> & Size & Limit & G & Outside) Kb HBase HAl Tag Ed Cache Edge Val.
set(next:=heap_next hp(n2w size))in *;set(more:=fun x=>live x \/x=hp);set(ks:=extended_kind kinds hp k).
pose proof Mem as((Graph & Values & Caches & Edges & Bnd) & HApart).
pose proof(w2n_lt hp)as HpL;pose proof(w2n_lt next)as NL.
change(w2n heap_limit)with 2952790016 in Limit.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Outside;left;lia).
assert(Field:forall n o,live n ->o+8<=trie_block_bytes(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit;pose proof(Bnd n In);apply Old;rewrite frame_slot_offset by lia;lia. }
assert(Fresh:~live hp)by(intro I;pose proof(Bnd hp I);pose proof(trie_minimum_block(kinds hp));lia).
assert(KOld:forall n,live n ->ks n=kinds n)
by(intros n In;unfold ks,extended_kind;destruct(decide(n=hp))as[->|_];[contradiction|reflexivity]).
assert(KNew:ks hp=k)by(unfold ks,extended_kind;destruct(decide _);congruence).
assert(Grow:forall n,more n ->live n \/w2n hp<=w2n n)by(intros n[In| ->];[now left|right;lia]).
assert(OldValue:forall n off,live n ->trie_value_offset(kinds n)=Some off ->
setter_value next h ks more(theWord(memory t(n+n2w off)%w))(theWord(memory t(n+n2w(off+8))%w))).
{ intros n off In Key;pose proof(value_field_room _ _ Key)as R.
rewrite !Field by(first[exact In|lia]).
exact(setter_value_grow hp next h kinds ks live more _ _(pool_value_setter h hp kinds live(memory s)n off Mem In Key)ltac:(lia)Grow KOld). }
assert(NewValue:forall off,trie_value_offset k=Some off ->
setter_value next h ks more(theWord(memory t(hp+n2w off)%w))(theWord(memory t(hp+n2w(off+8))%w))).
{ intros off Key;exact(setter_value_grow hp next h kinds ks live more _ _(Val off Key)ltac:(lia)Grow KOld). }
unfold witness_pool_at,heap_ptr_at;rewrite G,!FLOOKUP_UPDATE.
split;[reflexivity|split;[exact Hash|split;[lia|split;[exact Low|]]]].
split;[intros n[In| ->];[exact(Above n In)|lia]|].
split;[intros n[In| ->];[rewrite KOld by exact In;exact(Ap n In)|right;lia]|].
split;[exact(allocate_trie_block live kinds hp(w2n next)k Blocks ltac:(lia))|].
split;[intros n[In| ->];[exact(Fl n In)|unfold key_workspace_end in Low;pose proof(N.le_max_l(w2n sponge_frontier)(w2n out+40));lia]|].
split;[|rewrite Outside;[exact Sec|left;rewrite frame_slot_offset by lia;lia]].
split;[split;[|split;[|split;[|split]]]|].
- intros n[In| ->].
+ rewrite KOld by exact In;destruct(Graph n In)as(Tg & Eo).
assert(T0:memory t n=memory s n)by(pose proof(Field n 0 In ltac:(pose proof(trie_minimum_block(kinds n));lia))as X;rewrite(proj1 WORD_ADD_0 n)in X;exact X).
rewrite T0;split;[exact Tg|].
destruct(kinds n)eqn:K;cbn[stored_edges]in Eo|-*;try exact Logic.I.
* rewrite Field;[|exact In|rewrite K;cbn[trie_block_bytes];lia].
destruct Eo as[Z|I];[now left|right;left;exact I].
* intros i I;unfold slot_at,slot_address;rewrite Field;[|exact In|rewrite K;cbn[trie_block_bytes];lia].
destruct(Eo i I)as[Z|J];[now left|right;left;exact J].
+ rewrite KNew,Tag;cbn[theWord];split;[reflexivity|exact Ed].
- intros n off[In| ->]Key.
+ rewrite KOld in Key by exact In;destruct(Values n off In Key)as(D1 & D2 & _).
pose proof(value_field_room _ _ Key)as R.
split;[exact D1|split;[exact D2|exact(proj1(OldValue n off In Key))]].
+ rewrite KNew in Key;pose proof(value_field_room _ _ Key)as R.
assert(O8:off mod 8=0)by(destruct k;cbn in Key;try discriminate;injection Key as <-;reflexivity).
split;[apply fresh_word_domain;[exact HBase|exact O8|change scratchStart with 2952790016;lia|exact HAl]|].
split;[apply fresh_word_domain;[exact HBase|rewrite N.add_mod by discriminate;rewrite O8;reflexivity|change scratchStart with 2952790016;lia|exact HAl]|].
exact(proj1(NewValue off Key)).
- intros n[In| ->].
+ destruct(Caches n In)as(Al & Dm & Ln);split;[exact Al|split;[exact Dm|rewrite Field by(first[exact In|pose proof(trie_minimum_block(kinds n));lia]);exact Ln]].
+ split;[exact HAl|split;[apply fresh_cache_domain;[exact HBase|change scratchStart with 2952790016;pose proof(trie_minimum_block k);lia|exact HAl]|exact Cache]].
- intros n[In| ->].
+ pose proof(Edges n In)as En;rewrite KOld by exact In;destruct(kinds n)eqn:K;try exact En.
* rewrite Field by(first[exact In|rewrite K;cbn[trie_block_bytes];lia]);exact En.
* intros i I;unfold slot_at,slot_address;rewrite Field by(first[exact In|rewrite K;cbn[trie_block_bytes];lia]);exact(En i I).
+ rewrite KNew;exact Edge.
- intros n[In| ->];[rewrite KOld by exact In;pose proof(Bnd n In);lia|rewrite KNew;lia].
- intros n off[In| ->]Key.
+ rewrite KOld in Key by exact In;exact(proj2(OldValue n off In Key)).
+ rewrite KNew in Key;exact(proj2(NewValue off Key)).
Qed.
 
Theorem witness_pool_new_leaf {F}(start s t:state 64 F) h hp out sec live kinds nib nlen vp vl ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_node_new_leaf)s ->
witness_pool_at s h hp out sec live kinds ->setter_value hp h kinds live vp vl ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 64))) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\
witness_pool_at t h(heap_next hp(n2w 64))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block).
Proof.
intros M B At Pool V Ni Nl Vp Vn E;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s) by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(leaf_fresh s t hp ret C Ptr HLim Sc E) as Fresh.
destruct(allocated_trie_leaf_values s t hp nib nlen vp vl ret C Ptr Ni Nl Vp Vn E)as(Tag & P48 & L56).
assert(Ms:mapped s)by(split;[exact C|rewrite(reached_domain _ _ _ _ At);exact(proj2 M)]).
destruct(allocated_leaf_cache s t hp nib nlen vp vl ret Ms Ptr HLim Ni Nl Vp Vn E)as(C16 & _).
pose proof Fresh as(Ret & _ & _ & G & Outside).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|]]].
apply(witness_pool_fresh s t h hp out sec live kinds 64 ret leaf_block Pool Fresh);
[cbn;lia|exact HBase|exact HAl|exact Tag|exact Logic.I|rewrite C16;cbn;lia|exact Logic.I|].
intros off Key;cbn in Key;injection Key as <-;change(48+8)with 56;rewrite P48,L56;cbn[theWord];exact V.
Qed.
 
Theorem witness_pool_new_branch {F}(start s t:state 64 F) h hp out sec live kinds ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_node_new_branch)s ->
witness_pool_at s h hp out sec live kinds ->
evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 176))) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\(forall i,i<16 ->slot_at(memory t)hp i=n2w 0) /\
witness_pool_at t h(heap_next hp(n2w 176))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp branch_block).
Proof.
intros M B At Pool E;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_branch) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(branch_fresh s t hp ret C Ptr HLim HAl E) as Fresh.
destruct(new_branch_fields s t hp ret C Ptr HLim HAl E)as(Tag & Zero).
pose proof Fresh as(Ret & _ & _ & G & Outside).
assert(Slots:forall i,i<16 ->slot_at(memory t)hp i=n2w 0).
{ intros i I;unfold slot_at,slot_address;replace(32+i*8)with(8*(4+i))by lia;rewrite Zero by lia;reflexivity. }
assert(Nz:hp<>n2w 0)by(intro Z;rewrite Z in HBase;change(w2n(n2w 0:word 64))with 0 in HBase;change sourceBase with 2701131776 in HBase;lia).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|split;[exact Slots|]]]].
apply(witness_pool_fresh s t h hp out sec live kinds 176 ret branch_block Pool Fresh);
[cbn;lia|exact HBase|exact HAl|exact Tag| |replace 16 with(8*2)by lia;rewrite Zero by lia;cbn;lia| |].
- intros i I;rewrite Slots by exact I;now left.
- intros i I;rewrite Slots by exact I;intro E1;exact(Nz(eq_sym E1)).
- intros off Key;cbn in Key;injection Key as <-.
replace 160 with(8*20)by lia;replace(8*20+8)with(8*21)by lia;rewrite !Zero by lia;cbn[theWord].
split;[split;[cbn;lia|intro P;discriminate P]|intro P;discriminate P].
Qed.
End QaY6.

Module Qbfj.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import alignment.
Import Qarb Qats Qa6M Qa4d QaY6 Qu6 QeB QkM QpJ Qad QacM QaWs QaZ.
Lemma witness_pool_transfer {F}(s t:state 64 F) h hp out sec live kinds:
witness_pool_at s h hp out sec live kinds ->globals t=globals s ->
holds(witness_memory h hp kinds live)(memory t) ->memory t(h+n2w 8)%w=memory s(h+n2w 8)%w ->
witness_pool_at t h hp out sec live kinds.
Proof.
intros(P & O & R & K & Kn & Ap & B & Fl & _ & Sec) G Mem H8.
unfold witness_pool_at,heap_ptr_at in *;rewrite G,H8.
exact(conj P(conj O(conj R(conj K(conj Kn(conj Ap(conj B(conj Fl(conj Mem Sec))))))))).
Qed.
Definition witness_split_input {F}(s:state 64 F)(h kb hp:word 64) live kinds k l v vl:=exists key len vp vn,
has_word s k key /\has_word s l len /\has_word s v vp /\has_word s vl vn /\setter_value hp h kinds live vp vn /\
(len<>n2w 0 ->exists i,i<16 /\w2n(byte_align key)<w2n kb /\eval s(LoadByte(panLang.Const key))=Some(ValWord(n2w i))).
Lemma witness_split_input_transport {F}(s t:state 64 F)(h kb hp hp':word 64) live kinds more ks k l v vl:
witness_split_input s h kb hp live kinds k l v vl ->
(forall name w,List.In name[k;l;v;vl] ->has_word s name w ->has_word t name w) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a<w2n kb ->memory t a=memory s a) ->
w2n hp<=w2n hp' ->(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
witness_split_input t h kb hp' more ks k l v vl.
Proof.
intros(key & len & vp & vn & K & L & Vp & Vn & V & Key) Loc D Be Mem G Grow Same.
exists key,len,vp,vn;split;[apply Loc;[cbn;tauto|exact K]|split;[apply Loc;[cbn;tauto|exact L]|split;[apply Loc;[cbn;tauto|exact Vp]|split;[apply Loc;[cbn;tauto|exact Vn]|]]]].
split;[exact(setter_value_grow hp hp' h kinds ks live more vp vn V G Grow Same)|].
intros Z;destruct(Key Z)as(i & I & Lo & Byte);exists i;split;[exact I|split;[exact Lo|]].
rewrite(keep_split_byte s t key D Be);[exact Byte|apply Mem;exact Lo].
Qed.
 
Theorem witness_terminal_store {F}(s t:state 64 F) h hp out sec live kinds node v vl vp vn:
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=branch_block ->setter_value hp h kinds live vp vn ->
has_word s(strlit "br")node ->has_word s v vp ->has_word s vl vn ->
evaluate(terminal_stores(strlit "br")v vl,s)=(None,t) ->
witness_pool_at t h hp out sec live kinds /\locals t=locals s /\memaddrs t=memaddrs s /\be t=be s /\
(forall a,w2n a<w2n node ->memory t a=memory s a).
Proof.
intros Pool In Kn V N Vp Vn Run;pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
unfold terminal_stores in Run;destruct(seq_done _ _ _ _ Run)as(u & W1 & W2).
destruct(header_store s u (strlit "br") node 160 (Var Local v) vp N Vp W1) as(Lu & Gu & S1).
assert(Nu:has_word u(strlit "br")node) by(unfold has_word;rewrite Lu;exact N).
assert(Vu:has_word u vl vn) by(unfold has_word;rewrite Lu;exact Vn).
destruct(header_store u t (strlit "br") node 168 (Var Local vl) vn Nu Vu W2) as(Lt & Gt & S2).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp).
assert(MemT:forall a,memory t a=if decide(a=(node+n2w 168)%w) then panSem.Word vn else if decide(a=(node+n2w 160)%w) then panSem.Word vp else memory s a)
by(intros a;rewrite S2,S1;reflexivity).
split;[|split;[rewrite Lt,Lu;reflexivity|split;[exact D|split;[exact Be|]]]].
- apply(witness_pool_transfer s t h hp out sec live kinds Pool(eq_trans Gt Gu)).
+ exact(witness_memory_branch_payload h hp kinds live node vp vn(memory s)(memory t)Blocks In Kn Mem V MemT).
+ rewrite MemT;destruct(decide _)as[E|_];[exfalso;exact(handle_word_apart h hp node kinds live 168 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[trie_block_bytes];lia)E)|].
destruct(decide _)as[E|_];[exfalso;exact(handle_word_apart h hp node kinds live 160 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[trie_block_bytes];lia)E)|reflexivity].
- intros a A;rewrite MemT;destruct(decide _)as[->|_];[rewrite frame_slot_offset in A by lia;lia|].
destruct(decide _)as[->|_];[rewrite frame_slot_offset in A by lia;lia|reflexivity].
Qed.
 
Theorem witness_split_attach {F}(start s t:state 64 F) h hp out sec live kinds node lf k l v vl key len vp vn i:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(split_attach lf k l v vl)s ->
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=branch_block ->setter_value hp h kinds live vp vn ->
has_word s(strlit "br")node ->has_word s k key ->has_word s l len ->has_word s v vp ->has_word s vl vn ->
lf<>strlit "br" ->lf<>k ->w2n(byte_align key)<w2n hp ->i<16 ->
eval s(LoadByte(panLang.Const key))=Some(ValWord(n2w i)) ->
evaluate(split_attach lf k l v vl,s)=(None,t) ->
witness_pool_at t h(heap_next hp(n2w 64))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block) /\
locals t=locals s /\memaddrs t=memaddrs s /\be t=be s /\(forall a,w2n a<w2n node ->memory t a=memory s a).
Proof.
intros M B At Pool In Kn V Br K L Vp Vn FB FK KeyLow I Byte Run.
pose proof(normal_bind_clock _ _ _ _ _ _ _ Run)as Ck.
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & BeR & _).
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & b & ls & sh & ret & z & u & Args & Look & Alloc & Write & ->).
assert(Enter:QJ.entry_call s(strlit "node_new_leaf")(split_leaf_args k l v vl)b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtLeaf.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn [split_leaf_args extra.OPT_MMAP eval] in Args;rewrite K,L,Vp,Vn in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in * end.
pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
assert(Pc:witness_pool_at callee h hp out sec live kinds)by exact Pool.
assert(Hc:has_word callee(strlit "nib")(key+n2w 1)%w /\has_word callee(strlit "nlen")(len-n2w 1)%w /\
has_word callee(strlit "vptr")vp /\has_word callee(strlit "vlen")vn).
{ unfold callee,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3 & H4).
destruct(witness_pool_new_leaf start callee z h hp out sec live kinds _ _ vp vn ret M B AtLeaf Pc V H1 H2 H3 H4 Alloc)as(-> & G & Below & Pool').
set(entry:=set_var lf(ValWord hp)(set_locals(locals s)z))in Write.
assert(Nb:has_word entry(strlit "br")node)by(unfold entry;apply bind_other;[congruence|exact Br]).
assert(Kk:has_word entry k key)by(unfold entry;apply bind_other;[congruence|exact K]).
assert(Leaf:has_word entry lf hp)by apply bind_same.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz & _ & Bz & _).
assert(KeyByte:eval entry(LoadByte(panLang.Const key))=Some(ValWord(n2w i))).
{ rewrite(keep_split_byte s entry key Dz Bz);[exact Byte|change(memory z(byte_align key)=memory s(byte_align key));apply Below;exact KeyLow]. }
pose proof(split_slot_address entry _ _ node key i Nb Kk KeyByte) as Addr.
destruct(stored_word _ _ _ (Var Local lf) _ _ Addr Leaf Write) as (_ & Cell & Away).
destruct(store_keeps_bindings _ _ _ _ Write) as (Loc & Gl).
set(next:=heap_next hp(n2w 64))in *;set(more:=fun x=>live x \/x=hp);set(ks:=extended_kind kinds hp leaf_block).
assert(KsN:ks node=branch_block).
{ unfold ks,extended_kind;destruct(decide(node=hp))as[->|_];[lia|exact Kn]. }
assert(Sl:w2n(slot_address node i)=w2n node+32+i*8)by(unfold slot_address;rewrite frame_slot_offset by lia;lia).
pose proof Pool' as(_ & _ & Room' & _ & _ & Ap' & Blocks' & _ & Mem' & _).
assert(MemU:holds(witness_memory h next ks more)(memory u)).
{ apply(witness_memory_branch_slot h next ks more node i hp(memory entry)(memory u)Blocks'(or_introl In)KsN I(or_intror(or_intror eq_refl)));
[intro E;subst node;lia|exact Mem'|].
intros a;destruct(decide _)as[->|Ne];[exact Cell|exact(Away a Ne)]. }
assert(PoolU:witness_pool_at u h next out sec more ks).
{ apply(witness_pool_transfer entry u h next out sec more ks Pool' Gl MemU).
apply Away;unfold slot_address;intro E;apply(handle_word_apart h next node ks more(32+i*8)Blocks'(or_introl In)(Ap' node(or_introl In))Room');
[rewrite KsN;cbn[trie_block_bytes];lia|exact E]. }
split;[exact PoolU|split;[|split;[exact DomR|split;[exact BeR|]]]].
- unfold leave_local;cbn [locals set_locals];rewrite Loc;unfold entry;cbn [set_var set_locals locals];apply restore_single.
- intros a A;change(memory u a=memory s a);rewrite Away;[apply Below;lia|intro E;rewrite E,Sl in A;lia].
Qed.
 


 
End Qbfj.

Module Qbfk.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q5K.
Import QaEf Qag.
Import alignment.
Import QaQu Qarb Qats Qa6M Qa4d QaY6 Qbfj Qu6 QeB QkM QpJ Qad QacM QaWs QaZ Qat QJ3 QaMh Q82 Qa6 QbT7 QaT QaI Qes Q4a Q53 QcL Qab.
 
Theorem extension_header_fields {F} (s t:state 64 F) nib len child out:
code s=guest_table ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return out),t) ->
exists q,out=ValWord q /\memory t(q+n2w 0)%w=panSem.Word(n2w 2) /\memory t(q+n2w 16)%w=panSem.Word(n2w 0) /\
memory t(q+n2w 32)%w=panSem.Word nib /\memory t(q+n2w 40)%w=panSem.Word len /\memory t(q+n2w 48)%w=panSem.Word child.
Proof.
intros Code Nib Len Child Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & ptr & u & v & [= <-] & L & Init & Fields & ->).
unfold lookup_code in L;rewrite Code,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Init with evaluate(_,?st)=_=>set(callee:=st) in Init end.
destruct(heap_alloc_return callee u (n2w 56) ptr Code ltac:(unfold has_word;change(FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w 56:word 64)))(strlit "n")=Some(ValWord(n2w 56)));rewrite FLOOKUP_UPDATE;reflexivity) Init) as (q & _ & _ & _ & -> & _).
set(entry:=set_var(strlit "nd")(ValWord q)(set_locals(locals s)u)) in Fields.
assert(T:store_trace entry q (ValWord q) (extension_node_writes nib len child) (node_tail guestFn_node_new_ext)).
{ apply extension_node_trace;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct(store_trace_sound _ _ _ _ _ _ _ _ eq_refl T Fields) as (Val & _ & Mem).
exists q;split;[exact Val|];cbn [leave_local set_locals memory].
assert(Fit:List.Forall (fun x:N*word 64=>fst x<dimword 64) (extension_node_writes nib len child)) by repeat constructor.
repeat split.
all: rewrite (Mem _),read_written_offset;[reflexivity|reflexivity|exact Fit].
Qed.
 
Theorem witness_pool_new_ext {F}(start s t:state 64 F) h hp out sec live kinds nib len child ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_node_new_ext)s ->
witness_pool_at s h hp out sec live kinds ->live_child live child ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 56))) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\
witness_pool_at t h(heap_next hp(n2w 56))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp extension_block).
Proof.
intros M B At Pool Ch Ni Nl Nc E;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_ext) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s) by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(extension_fresh s t hp ret C Ptr HLim Sc E) as Fresh.
destruct(extension_header_fields s t nib len child ret C Ni Nl Nc E)as(q & Rq & Tag & C16 & _ & _ & L48).
pose proof Fresh as(Ret & _ & _ & G & Outside).
rewrite Ret in Rq;injection Rq as <-.
rewrite(proj1 WORD_ADD_0 hp)in Tag.
assert(Nz:hp<>n2w 0)by(intro Z;rewrite Z in HBase;change(w2n(n2w 0:word 64))with 0 in HBase;change sourceBase with 2701131776 in HBase;lia).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|]]].
apply(witness_pool_fresh s t h hp out sec live kinds 56 ret extension_block Pool Fresh);
[cbn;lia|exact HBase|exact HAl|exact Tag| |rewrite C16;cbn;lia| |intros off Key;discriminate Key].
- cbn[stored_edges];rewrite L48;cbn[theWord];destruct Ch as[Z|I];[now left|right;left;exact I].
- rewrite L48;cbn[theWord];intro Eq;subst child;destruct Ch as[Z|I];[exact(Nz Z)|pose proof(proj1 Blocks hp I);pose proof(trie_minimum_block(kinds hp));lia].
Qed.
 








 


Lemma load_field_word {F}(s:state 64 F) key n off:
has_word s key n ->memaddrs s(n+n2w off)%w ->
eval s(panLang.Load One(Op asm.Add[Var Local key;panLang.Const(n2w off)]))=Some(ValWord(theWord(memory s(n+n2w off)%w))).
Proof.
intros K D;pose proof(increment_eval _ _ _ (n2w off)K)as E;unfold increment in E.
set(a:=Op asm.Add[Var Local key;panLang.Const(n2w off)])in *.
cbn [eval];rewrite E;cbn [ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _) as[Ok|Bad];[destruct(memory s(n+n2w off)%w);reflexivity|contradiction].
Qed.
 
End Qbfk.

Module QakJ.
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
Import QZj QZv QeR Qax Qae QarZ QbUH Qa5k QUk Qat QZ QO4 QT QU QQ Qs4 Qln Q2V QaFs QaG QpJ QaZ QaB Qba QY Qad QaNI QN Qci.
Import Parameters.
Import QZj QaNF Qa91 Qawe Qa2W QaWl Qa34 QZ QQ QU QaT.
Import Qch5 Qbx5 QciT Qa0q.
Import Qa96 QIk Qud QQr Qbho Quu QaQu QGH Qb1n Qh9 QvE QQ4.
Import Qb0S Qbob QhA QciU QbUV Qcvq QOK.
Import Qa97 QHf Qu6 Qats QaY6 Qbfk Qa6M Qa4d Q6K QJ3 Qat QxY Qvp Qad QkM QpJ QaWs QJ QG QaB QmP Qaa QacM Qarb Qaf.
Open Scope N_scope.
Local Opaque evaluate.
 
Inductive path_region :=
| AboveAddress (low:N)
| OutsideInterval (low left right:N)
| InheritedOrFresh (floor:N) (inherited:N->Prop).
Coercion AboveAddress : N >-> path_region.
Definition path_allowed region address:Prop:=match region with
| AboveAddress low=>low<=address
| OutsideInterval low left_edge right_edge=>low<=address /\(address<left_edge \/right_edge<=address)
| InheritedOrFresh floor inherited=>inherited address \/ floor<=address
end.
Definition path_fresh_floor region:=match region with
| AboveAddress low=>low
| OutsideInterval low _ right_edge=>N.max low right_edge
| InheritedOrFresh floor _=>floor
end.
Lemma path_allowed_fresh region x:path_fresh_floor region<=x ->path_allowed region x.
Proof. destruct region;cbn;intros;try lia;right;assumption. Qed.

Definition witness_key_slice {F}(s:state 64 F) floor lo(live:word 64->Prop) kinds(key len:word 64):=
(len=n2w 0 \/nibble_slice s key len floor) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds) /\
(forall a,nibble_cells key(w2n len)a ->path_allowed lo(w2n a)).
Definition witness_paths {F}(s:state 64 F) floor lo live kinds:=separated_graph_paths s floor live kinds /\
(forall n,live n ->path_block(kinds n) ->forall key len,
memory s(n+n2w 32)%w=panSem.Word key ->memory s(n+n2w 40)%w=panSem.Word len ->
forall a,nibble_cells key(w2n len)a ->path_allowed lo(w2n a)).
Lemma witness_paths_slice {F}(s:state 64 F) floor lo live kinds n:
witness_paths s floor lo live kinds ->live n ->path_block(kinds n) ->
exists key len,memory s(n+n2w 32)%w=panSem.Word key /\memory s(n+n2w 40)%w=panSem.Word len /\witness_key_slice s floor lo live kinds key len.
Proof.
intros(Sep & Up) In Pb;destruct(Sep n In Pb)as(key & len & P & L & Sl & Dj).
exists key,len;split;[exact P|split;[exact L|split;[exact Sl|split;[exact Dj|exact(Up n In Pb key len P L)]]]].
Qed.
 
Lemma witness_key_slice_writes {F}(s t:state 64 F) floor lo live kinds key len:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
witness_key_slice s floor lo live kinds key len ->witness_key_slice t floor lo live kinds key len.
Proof.
intros Cap D Be W(Sl & Dj & Up);split;[exact(slice_writes s t key len floor live kinds Cap D Be W Sl Dj)|exact(conj Dj Up)].
Qed.
Lemma witness_paths_writes {F}(s t:state 64 F) floor lo live kinds:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
(forall n,live n ->path_block(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w /\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w) ->
witness_paths s floor lo live kinds ->witness_paths t floor lo live kinds.
Proof.
intros Cap D Be W H(Sep & Up);split;[exact(paths_writes s t floor live kinds Cap D Be W H Sep)|].
intros n In Pb key len P L;destruct(H n In Pb)as(H32 & H40);rewrite H32 in P;rewrite H40 in L;exact(Up n In Pb key len P L).
Qed.
 
Lemma witness_key_slice_grow {F}(s t:state 64 F)(hp next:word 64) lo live kinds more ks key len:
aligned 3 hp ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
witness_key_slice s(w2n hp)lo live kinds key len ->witness_key_slice t(w2n next)lo more ks key len.
Proof.
intros Al G D Be Old Fresh Same(Sl & Dj & Up).
destruct(slice_survives s t hp next key len live kinds more ks Al G D Be Old Fresh Same Sl Dj)as(Sl' & Dj').
exact(conj Sl'(conj Dj' Up)).
Qed.
Lemma witness_paths_grow {F}(s t:state 64 F)(hp next:word 64) lo live kinds more ks:
aligned 3 hp ->w2n hp<=w2n next ->trie_blocks(w2n hp)live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
(forall n,more n ->~live n ->path_block(ks n) ->exists key len,memory t(n+n2w 32)%w=panSem.Word key /\memory t(n+n2w 40)%w=panSem.Word len /\
witness_key_slice t(w2n next)lo more ks key len) ->
witness_paths s(w2n hp)lo live kinds ->witness_paths t(w2n next)lo more ks.
Proof.
intros Al G Blocks D Be Old Fresh Same New Paths.
pose proof(w2n_lt hp)as HpL.
assert(Hd:forall n o,live n ->path_block(kinds n) ->o<=40 ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Pb O;pose proof(proj1 Blocks n In)as Fit.
assert(48<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
apply Old;rewrite frame_slot_offset by lia;lia. }
split.
- intros n Mn Pb;destruct(classical_dec(live n))as[In|Out].
+ rewrite Same in Pb by exact In.
destruct(witness_paths_slice s(w2n hp)lo live kinds n Paths In Pb)as(key & len & P & L & Ks).
destruct(witness_key_slice_grow s t hp next lo live kinds more ks key len Al G D Be Old Fresh Same Ks)as(Sl & Dj & _).
exists key,len;rewrite(Hd n 32 In Pb ltac:(lia)),(Hd n 40 In Pb ltac:(lia));exact(conj P(conj L(conj Sl Dj))).
+ destruct(New n Mn Out Pb)as(key & len & P & L & Sl & Dj & _);exists key,len;exact(conj P(conj L(conj Sl Dj))).
- intros n Mn Pb key len P L;destruct(classical_dec(live n))as[In|Out].
+ rewrite Same in Pb by exact In.
rewrite(Hd n 32 In Pb ltac:(lia))in P;rewrite(Hd n 40 In Pb ltac:(lia))in L.
exact(proj2 Paths n In Pb key len P L).
+ destruct(New n Mn Out Pb)as(key' & len' & P' & L' & _ & _ & Up).
rewrite P in P';injection P' as <-;rewrite L in L';injection L' as <-;exact Up.
Qed.
 
Lemma witness_key_slice_suffix {F}(s:state 64 F) floor lo live kinds key len off:
floor<dimword 64 ->witness_key_slice s floor lo live kinds key len ->off<=w2n len ->
witness_key_slice s floor lo live kinds(key+n2w off)%w(n2w(w2n len-off)).
Proof.
intros Cap(Sl & Dj & Up) Off.
assert(Sub:forall a,nibble_cells(key+n2w off)%w(w2n(n2w(w2n len-off):word 64))a ->nibble_cells key(w2n len)a).
{ intros a(i & I & ->);rewrite w2n_n2w,N.mod_small in I by(pose proof(w2n_lt len);lia).
exists(off+i);split;[lia|f_equal;rewrite <-word_add_n2w;word_ring]. }
split;[|split;[intros a C L;exact(Dj a(Sub a C)L)|intros a C;exact(Up a(Sub a C))]].
destruct Sl as[Z|S];[left;subst len;change(w2n(n2w 0:word 64))with 0 in Off|right;exact(nibble_slice_suffix s key len floor off Cap S Off)].
assert(off=0)by lia;subst off;reflexivity.
Qed.
Lemma witness_key_slice_prefix {F}(s:state 64 F) floor lo live kinds key len pl:
witness_key_slice s floor lo live kinds key len ->w2n pl<=w2n len ->witness_key_slice s floor lo live kinds key pl.
Proof.
intros(Sl & Dj & Up) Le.
assert(Sub:forall a,nibble_cells key(w2n pl)a ->nibble_cells key(w2n len)a)by(intros a(i & I & ->);exists i;split;[lia|reflexivity]).
split;[|split;[intros a C L;exact(Dj a(Sub a C)L)|intros a C;exact(Up a(Sub a C))]].
destruct Sl as[Z|(Fit & Pre)].
- left;subst len;change(w2n(n2w 0:word 64))with 0 in Le;rewrite <-(n2w_w2n pl);f_equal;lia.
- right;split;[lia|intros j J;apply Pre;lia].
Qed.
 
Lemma witness_paths_fresh {F}(s t:state 64 F)(hp next:word 64) lo live kinds k:
aligned 3 hp ->w2n hp+trie_block_bytes k<=w2n next ->trie_blocks(w2n hp)live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a<w2n hp ->memory t a=memory s a) ->
(path_block k ->exists key len,memory t(hp+n2w 32)%w=panSem.Word key /\memory t(hp+n2w 40)%w=panSem.Word len /\
witness_key_slice s(w2n hp)lo live kinds key len) ->
witness_paths s(w2n hp)lo live kinds ->witness_paths t(w2n next)lo(fun x=>live x \/x=hp)(extended_kind kinds hp k).
Proof.
intros Al Room Blocks D Be Below New Paths.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Below;lia).
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
assert(Same:forall n,live n ->extended_kind kinds hp k n=kinds n).
{ intros n I;unfold extended_kind;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]. }
apply(witness_paths_grow s t hp next lo live kinds _ _ Al ltac:(pose proof(trie_minimum_block k);lia) Blocks D Be Old Fresh Same);[|exact Paths].
intros n[I| ->]Out Pb;[contradiction|].
unfold extended_kind in Pb;destruct(decide(hp=hp))as[_|No];[|contradiction].
destruct(New Pb)as(key & len & P & L & Ks);exists key,len;split;[exact P|split;[exact L|]].
exact(witness_key_slice_grow s t hp next lo live kinds _ _ key len Al ltac:(pose proof(trie_minimum_block k);lia) D Be Old Fresh Same Ks).
Qed.
Theorem witness_new_leaf_paths {F}(start s t:state 64 F) h hp out sec live kinds nib nlen vp vl ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_node_new_leaf)s ->
witness_pool_at s h hp out sec live kinds ->setter_value hp h kinds live vp vl ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds nib nlen ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
witness_paths t(w2n(heap_next hp(n2w 64)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block).
Proof.
intros M B At Pool V Ni Nl Vp Vn Paths Ks E.
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(witness_pool_new_leaf start s t h hp out sec live kinds nib nlen vp vl ret M B At Pool V Ni Nl Vp Vn E)as(_ & _ & Below & Pool').
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(published_leaf_key_fields s t hp nib nlen vp vl ret C Ptr HLim Ni Nl Vp Vn E)as(K32 & K40).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Be & _).
pose proof Pool' as(_ & _ & _ & _ & _ & _ & Blocks' & _).
apply(witness_paths_fresh s t hp _ lo live kinds leaf_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold extended_kind in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros _;exists nib,nlen;exact(conj K32(conj K40 Ks)).
Qed.
Theorem witness_new_branch_paths {F}(start s t:state 64 F) h hp out sec live kinds ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_node_new_branch)s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->
evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
witness_paths t(w2n(heap_next hp(n2w 176)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp branch_block).
Proof.
intros M B At Pool Paths E.
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_branch) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(witness_pool_new_branch start s t h hp out sec live kinds ret M B At Pool E)as(_ & _ & Below & _ & Pool').
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Be & _).
pose proof Pool' as(_ & _ & _ & _ & _ & _ & Blocks' & _).
apply(witness_paths_fresh s t hp _ lo live kinds branch_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold extended_kind in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros[Pb|Pb];discriminate Pb.
Qed.
Theorem witness_new_ext_paths {F}(start s t:state 64 F) h hp out sec live kinds nib len child ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_node_new_ext)s ->
witness_pool_at s h hp out sec live kinds ->live_child live child ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds nib len ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
witness_paths t(w2n(heap_next hp(n2w 56)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp extension_block).
Proof.
intros M B At Pool Ch Ni Nl Nc Paths Ks E.
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_ext) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(witness_pool_new_ext start s t h hp out sec live kinds nib len child ret M B At Pool Ch Ni Nl Nc E)as(Ret & _ & Below & Pool').
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(extension_header_fields s t nib len child ret C Ni Nl Nc E)as(q & Rq & _ & _ & K32 & K40 & _).
rewrite Ret in Rq;injection Rq as <-.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Be & _).
pose proof Pool' as(_ & _ & _ & _ & _ & _ & Blocks' & _).
apply(witness_paths_fresh s t hp _ lo live kinds extension_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold extended_kind in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros _;exists nib,len;exact(conj K32(conj K40 Ks)).
Qed.
 
Lemma witness_paths_node_writes {F}(s t:state 64 F)(hp n:word 64) lo live kinds (os:list N):
trie_blocks(w2n hp)live kinds ->live n ->(forall o,List.In o os ->o+8<=trie_block_bytes(kinds n) /\(path_block(kinds n) ->o<>32 /\o<>40)) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a<>memory s a ->exists o,List.In o os /\a=(n+n2w o)%w) ->
witness_paths s(w2n hp)lo live kinds ->witness_paths t(w2n hp)lo live kinds.
Proof.
intros Blocks In Os D Be W Paths;pose proof(w2n_lt hp)as HpL.
assert(Os1:forall o,List.In o os ->o+8<=trie_block_bytes(kinds n))by(intros o I;exact(proj1(Os o I))).
pose proof(node_field_keep hp n live kinds os(memory s)(memory t)Blocks In Os1 W)as Field.
apply(witness_paths_writes s t(w2n hp)lo live kinds HpL D Be);[|intros k Ik Pb|exact Paths].
- intros a Ch;left;destruct(W a Ch)as(o & I & ->);exists n;split;[exact In|].
pose proof(proj1 Blocks n In);pose proof(Os1 o I);rewrite frame_slot_offset by lia;lia.
- assert(R:48<=trie_block_bytes(kinds k))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Field;try exact Ik;try lia;(destruct(decide(k=n))as[->|Ne];[right;intro I;destruct(Os _ I)as(_ & AB);destruct(AB Pb);lia|now left]).
Qed.
End QakJ.

Module Qbmi.
Import Base.
Import words.
Import panSem.
Import Qaii QaIy Qats QaG QOK QIk QakJ QZ Qs4.
Open Scope N_scope.
Theorem frame_path_region {F}(s t:state 64 F)h hp next out root sec live kinds region writes:
trie_blocks(w2n hp)live kinds ->witness_paths s(w2n hp)region live kinds ->
writes_within writes(memory s)(memory t) ->disjoint_cells(cells(witness_memory h hp kinds live))writes ->
witness_path_graph_at t h next out root sec live kinds ->witness_paths t(w2n next)region live kinds.
Proof.
intros Blocks(_ & Region) Change Nodes End;split.
- destruct End as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sep & _);exact Sep.
- intros n In K key len P L;assert(Header:forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off O;apply Change;intro Hit;refine(Nodes _ _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Bound;destruct K as[E|E];rewrite E in Bound|-*;cbn[trie_block_bytes]in Bound|-*;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Header 32(or_introl eq_refl))in P;rewrite(Header 40(or_intror eq_refl))in L;exact(Region n In K key len P L).
Qed.
End Qbmi.

Module Qdcr.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qaii QaIy QaOP Qb84 QaG QtF Qats QaDJ Qma QZ Qs4 Qad Qaf QN QT QU QHf.
Open Scope N_scope.

Import QakJ Qbmi.
Theorem replay_account_encoder_region {F}(s t:state 64 F)h hp out root sec live kinds dst ret region:
code s=guest_table ->has_word s(strlit "out")dst ->w2n dst+134<=dimword 64 ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds (fun a=>w2n dst<w2n a+8 /\w2n a<w2n dst+110) ->
evaluate(function_body guestFn_encode_account,s)=(Some(panSem.Return ret),t) ->
witness_path_graph_at t h hp out root sec live kinds /\witness_paths t(w2n hp)region live kinds /\exists n,1<=n<=110 /\ret=ValWord(n2w n).
Proof.
intros C Dest Room Graph Zone (Nodes & Handle & Slices) Run.
pose proof Graph as(Hp & Hash & Size & Low & Above & _ & Blocks & _ & _ & _ & _ & _ & Keys).
assert(Cap:w2n out+32<=dimword 64)by(unfold key_workspace_end in Low;pose proof(w2n_lt h);lia).
destruct(returning_account_encoder_result s t dst ret C Dest Room
ltac:(intros scratch Binding;change(FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch))in Binding;
rewrite Hash in Binding;injection Binding as <-;exact Cap)Run)as(scratch & Binding & (Globals & Words) & Width).
change(FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch))in Binding;rewrite Hash in Binding;injection Binding as <-.

set(writes:=fun a:word 64=>(w2n dst<w2n a+8 /\w2n a<w2n dst+110) \/w2n a<key_workspace_end out).
assert(Changed:writes_within writes(memory s)(memory t)).
{ intros a Safe;apply Words;unfold writes,key_workspace_end in Safe;lia. }
assert(Nc:disjoint_cells(cells(witness_memory h hp kinds live))writes).
{ intros a A [Buf|Small];[exact(Nodes a A Buf)|].
destruct A as(n & In & L & R);specialize(Above n In);lia. }
assert(End:witness_path_graph_at t h hp out root sec live kinds).
{ refine(witness_paths_frame_writes s t h hp hp out root sec live kinds _ _ writes Graph _ (N.le_refl _) _ Run Changed Nc _ _).
- unfold heap_ptr_at in *;now rewrite Globals.
- now rewrite Globals.
- intros a A [Buf|Small];[exact(Handle a A Buf)|].
destruct A as[->| ->];[lia|rewrite frame_slot_offset in Small by(pose proof(w2n_lt hp);lia);lia].
- intros a A [Buf|Small];[exact(Slices a A Buf)|].
destruct A as(n & key & len & In & Pb & P & L & Cell);pose proof(Keys n In Pb key len P L a Cell);lia.
}
split;[exact End|split;[|exact Width]].
exact(frame_path_region s t h hp hp out root sec live kinds region writes Blocks Zone Changed Nc End).
Qed.
End Qdcr.

Module QbbO.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaii Qats QaG Qma QQr QOK QHf QIk QaDJ Qat Qs4 QZ Qad Qu6 QtF.
Open Scope N_scope.

Import Ast.
Import QN QT QU Qaf.
Import alignment.
Import panLang.
Import panProps.
Import Qb83 QjT QJ QaOP Qae.
Local Opaque evaluate guest_table.
Local Example account_decl:FLOOKUP guest_table(strlit "encode_account")=Some(
[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);
(strlit "code_hash",One);(strlit "out",One)],(function_body guestFn_encode_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example alloc_decl:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.

Import Qcvp Qarb.
Import Qdcr Qbmi QakJ QtF.
Theorem allocated_account_region {F}(s t last:state 64 F)
h hp out root sec live kinds key a als art val args body ls rt ret region:
code s=guest_table ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var key val(set_locals(locals s)t) in
List.nth_error args 4=Some(Var Local key) ->
QJ.entry_call bound(strlit "encode_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->
val=ValWord hp /\witness_path_graph_at last h (heap_next hp(n2w 128)) out root sec live kinds /\
witness_paths last(w2n(heap_next hp(n2w 128)))region live kinds /\exists bytes,1<=bytes<=110 /\ret=ValWord(n2w bytes) /\
setter_value(heap_next hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al Graph Zone Alloc Run bound Arg Enter Enc.
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ C Alloc alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as <-.
set(en:=set_locals als(dec_clock s))in *.
destruct(returning_replay_buffer en t h hp out root sec live kinds _ val C Lim Narg Graph Run)
as(Return & Fit & New & _).
pose proof(allocated_window_away en t h hp out root sec live kinds _ val C Lim Al Narg Graph Run)as(Nodes & Hdr & Paths).
assert(Cb:code bound=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(checked_scalar_call_argument bound _ args body ls rt _ _ _ 4%nat _ _ Cb Enter account_decl eq_refl Arg)
as(dst & -> & E & Dst).
change(FLOOKUP(locals s |+ (key,val))key=Some(ValWord dst))in E;rewrite FLOOKUP_UPDATE in E;destruct(decide(key=key))in E;[rewrite Return in E;injection E as <-|contradiction].
set(z:=set_locals ls(dec_clock bound))in *.
assert(Away:replay_buffer_away z h (heap_next hp(n2w 128))root sec live kinds
(fun addr=>w2n hp<w2n addr+8 /\w2n addr<w2n hp+110)).
{ split;[intros addr In (W & _);exact(Nodes addr In W)|split].
- intros addr In (W & _);exact(Hdr addr In W).
- intros addr In (W & _);exact(Paths addr In W). }
assert(Room:w2n hp+134<=dimword 64)by(assert(w2n heap_limit+134<dimword 64)by(vm_compute;reflexivity);lia).
destruct(heap_alloc_return en t _ val C Narg Run)as(base & _ & _ & _ & _ & Mem & _).
assert(After:witness_paths z(w2n(heap_next hp(n2w 128)))region live kinds).
{ destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
refine(frame_path_region en z h hp _ out root sec live kinds region (fun _=>False) Blocks Zone _ _ New).
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad. }
destruct(replay_account_encoder_region z last h _ out root sec live kinds hp ret region Cb Dst Room New After Away Enc)
as(End & ZoneEnd & used & Width & Ret).
split;[exact Return|split;[exact End|split;[exact ZoneEnd|]]].
exists used;split;[exact Width|split;[exact Ret|]].
apply(allocated_setter_value en t h hp out root sec live kinds _ val _ C Lim Al Narg Graph Run).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 128:word 64))with 128;lia.
Qed.
End QbbO.

Module Qa1D.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdb Qa9 QbbO QJ Qan QN QT Qae Qaii Qad Qaf.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition enc_args(p:prog 64):option(list(exp 64)):=
match p with DecCall _ _ f args _ | Call _ f args=>if bool_decide(f=strlit "encode_account")then Some args else None|_=>None end.
Definition clear_enc p:=match enc_args p with None=>true|_=>false end.
Definition alloc128 sh f (args:list(exp 64)):=
match sh,args with One,[Const n]=>bool_decide(f=strlit "alloc") && (w2n n=?128)%N|_,_=>false end.
Definition dst_key key(xs:list(exp 64)):=match List.nth_error xs 4 with
|Some(Var Local x)=>bool_decide(x=key)|_=>false end.

Lemma alloc128_spec sh f args:alloc128 sh f args=true ->
sh=One /\f=strlit "alloc" /\args=[Const(n2w 128)].
Proof.
destruct sh;try discriminate;destruct args as[|a rest];[discriminate|].
destruct a;try discriminate;destruct rest;[|discriminate].
cbn[alloc128];intros H;apply andb_true_iff in H as(F & N).
apply bool_decide_spec in F;apply N.eqb_eq in N.
split;[reflexivity|split;[exact F|]];rewrite <-N,n2w_w2n;reflexivity.
Qed.
Lemma dst_key_spec key xs:dst_key key xs=true ->List.nth_error xs 4=Some(Var Local key).
Proof.
unfold dst_key;destruct(List.nth_error xs 4)as[e|];[|discriminate].
destruct e;try discriminate;destruct v;try discriminate;intro E;apply bool_decide_spec in E;now subst.
Qed.
Definition enc_parent(p:prog 64):bool:=
match p with
| Seq l r|If _ l r=>clear_enc l &&clear_enc r
| While _ b|Dec _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>clear_enc b
| DecCall key sh f args b=>match enc_args b with None=>true|Some xs=>
alloc128 sh f args &&dst_key key xs end
|_=>true end.
Example replay_enc_parents:forallb enc_parent(subs replay)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem replay_encoder_origin {F}(en caller:state 64 F)site xs:
lreach replay en site caller ->calls_here site(strlit "encode_account")xs ->
exists s key a ls rt val t,
lreach replay en(DecCall key One(strlit "alloc")[Const(n2w 128)]site)s /\
QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a ls rt /\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
caller=set_var key val(set_locals(locals s)t) /\List.nth_error xs 4=Some(Var Local key).
Proof.
intros Path Here.
assert(E:enc_args site=Some xs)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(Root:enc_args replay=None)by reflexivity.
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
pose proof(proj1(forallb_forall _ _) replay_enc_parents p (lreach_sub _ _ _ _ Prior))as Check.
destruct Edge;cbn[enc_parent]in Check;unfold clear_enc in Check.
- rewrite E in Check;discriminate.
- rewrite E in Check;discriminate.
- apply andb_true_iff in Check as[_ R];rewrite E in R;discriminate.
- destruct(negb _)in E;apply andb_true_iff in Check as[L R];[rewrite E in L|rewrite E in R];discriminate.
- rewrite E in Check;discriminate.
- discriminate E.
- rewrite E in Check;discriminate.
- rewrite E in Check;apply andb_true_iff in Check as[Binding Arg].
apply alloc128_spec in Binding as(-> & -> & ->).
exists s,key,body,ls,rt,val,u;repeat split;try assumption;now apply dst_key_spec.
Qed.

Import Parameters.
Import QG Qaa Qq4 QhL QgZ Qiu Qay QQ Qab QgG Qax.

Definition account_alloc(p:prog 64):=match p with
|DecCall _ sh f xs _=>alloc128 sh f xs|_=>false end.
Example account_alloc_checked:
forallb(excluded_entry account_alloc writer_family)(functions guestAst)=true /\
forallb(excluded_entry account_alloc init_only)(functions guestAst)=true /\
excludes_site account_alloc init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qa1D.

Module Q15.
Import Base Classical.
Import panLang.
Import panSem.
Import Qa9.

Fixpoint inside_mark (mark target:prog 64->bool)(p:prog 64):bool:=
if mark p then true else negb(target p) &&
match p with
|Seq a b|If _ a b=>inside_mark mark target a &&inside_mark mark target b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>inside_mark mark target b
|_=>true end.

Theorem lexical_enclosing_site {F} mark target root(en s:state 64 F)p:
inside_mark mark target root=true ->lreach root en p s ->target p=true ->
exists q t,mark q=true /\lreach root en q t /\lreach q t p s.
Proof.
intros Check At Is.
assert(Track:inside_mark mark target p=true \/exists q t,mark q=true /\lreach root en q t /\lreach q t p s).
{ clear Is;induction At as[|a x b y Prior IH Edge];[now left|].
destruct IH as[Pass|(q & t & Name & Visit & Tail)].
2:{ right;exists q,t;exact(conj Name(conj Visit(lrs _ _ _ _ _ _ Tail Edge))). }
destruct(mark a)eqn:Hit.
{ right;exists a,x;split;[exact Hit|split;[exact Prior|exact(lrs _ _ _ _ _ _ (lr0 _ _) Edge)]]. }
left;pose proof Pass as Full;destruct Edge;cbn[inside_mark]in Pass;rewrite Hit in Pass;apply andb_true_iff in Pass as(_ & Body).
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
End Q15.

Module Qa6N.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa1D QbbO Qarb Qaii Qae QU Qad QJ Qa9 Qdb QdR Qf3 Q15 QG Qaa Qan Qq4 QhL Qiu QgZ QQ QN QT Qaf.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition account_insert_site addr buf len:prog 64:=Call(Some(None,None))(strlit "mpt_set")
[loc "state_mpt";addr;Const(n2w 20);Var Local buf;Var Local len].
Local Definition account_target(p:prog 64):=match p with
|Call _ f [Var Local k;_;_;Var Local b;Var Local n]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "state_mpt")
|_=>false end.
Local Definition encoder_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_account")|_=>false end.
Local Example marked_encoders:inside_mark encoder_mark account_target replay=true.
Proof. vm_compute;reflexivity. Qed.

Import QakJ QtF.
Theorem replay_account_insert_region {F}(start en caller:state 64 F)addr buf len:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en(account_insert_site addr buf len)caller ->
exists s site hp,lreach replay en(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)s /\heap_ptr_at s hp /\
forall h out root sec live kinds region,has_word s(strlit "state_mpt")h ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
exists bytes,1<=bytes<=110 /\has_word caller buf hp /\has_word caller len(n2w bytes) /\
has_word caller(strlit "state_mpt")h /\ witness_path_graph_at caller h(heap_next hp(n2w 128))out root sec live kinds /\
witness_paths caller(w2n(heap_next hp(n2w 128)))region live kinds /\
setter_value(heap_next hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros M Base Visit Hit.
destruct(lexical_enclosing_site encoder_mark account_target replay en caller _ marked_encoders Hit eq_refl)
as(q & u & Mark & At & Route).
assert(Seen:List.In q(List.filter encoder_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
let two:=eval vm_compute in (List.filter encoder_mark(subs replay)) in change(List.In q two)in Seen.
destruct Seen as[<-|[<-|[]]].
all:
destruct(lreach_first _ _ _ _ Route)as[(Bad & _)|(next & st & Edge & Tail)];try discriminate Bad;
inversion Edge;subst;
destruct(lreach_plain2 _ _ _ _ _ _ Tail)as(E & ->);
injection E as Ea Eb El;subst addr buf len;
match type of At with lreach _ _ ?site _ =>
destruct(replay_encoder_origin en u site _ At (conj eq_refl eq_refl))
as(s & key & a & als & art & ptr & t & Parent & Alloc & Returns & -> & Operand)
end;
cbn in Operand;injection Operand as <-;
pose proof(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ Parent))as Reach;
destruct account_alloc_checked as(W & I & Init);
match type of Parent with lreach _ _ ?parent _ =>
destruct(source_selected_heap account_alloc W I Init eq_refl eq_refl start s parent M Base eq_refl Reach)
as(hp & Heap & _ & Lim & Al)
end;
do 3 eexists;split;[exact Parent|split;[exact Heap|]];intros h out root sec live kinds region Handle Graph Zone;
match goal with
| Enter:QJ.entry_call _ _ ?xs ?body ?ls ?rt, Run:evaluate(?body,_)=(Some(panSem.Return ?rv),?last) |- _ =>
destruct(allocated_account_region s t last h hp out root sec live kinds _ a als art ptr xs body ls rt rv region
(path_code _ _ (proj1 M) _ _ Reach) Lim Al Graph Zone Alloc Returns eq_refl Enter Run)
as(Ptr & GraphEnd & ZoneEnd & bytes & Width & Ret & Value)
end;
exists bytes;split;[exact Width|];split;[|split;[|split;[|exact(conj GraphEnd(conj ZoneEnd Value))]]];
unfold has_word in *;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;first[exact Handle|now rewrite Ptr|now rewrite Ret].
Qed.
Theorem replay_account_insert_value {F}(start en caller:state 64 F)addr buf len:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en(account_insert_site addr buf len)caller ->
exists s site hp,lreach replay en(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)s /\heap_ptr_at s hp /\
forall h out root sec live kinds,has_word s(strlit "state_mpt")h ->
witness_path_graph_at s h hp out root sec live kinds ->
exists bytes,1<=bytes<=110 /\has_word caller buf hp /\has_word caller len(n2w bytes) /\
has_word caller(strlit "state_mpt")h /\ witness_path_graph_at caller h(heap_next hp(n2w 128))out root sec live kinds /\
setter_value(heap_next hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros M B Visit Site.
destruct(replay_account_insert_region start en caller addr buf len M B Visit Site)as(s & site & hp & At & Heap & Value).
exists s,site,hp;split;[exact At|split;[exact Heap|]];intros h out root sec live kinds H Graph.
assert(Zone:witness_paths s(w2n hp)(key_workspace_end out)live kinds).
{ destruct Graph as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Paths);exact Paths. }
destruct(Value h out root sec live kinds (AboveAddress(key_workspace_end out)) H Graph Zone)
as(n & Width & Ptr & Len & Handle & End & _ & Safe).
exists n;exact(conj Width(conj Ptr(conj Len(conj Handle(conj End Safe))))).
Qed.
End Qa6N.

Module Qbjv.
Import Base.
Import words.
Import panSem.
Import QaIy.
Open Scope N_scope.
 
Definition replay_path_origins {F}(s t:state 64 F)(hp:word 64) live kinds more ks:Prop:=
forall a,witness_path_cells t more ks a ->witness_path_cells s live kinds a \/w2n hp<=w2n a.
End Qbjv.

Module Qdcs.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QMX Qa73 Qs4 Qanf.
Import Qa6E.
Import QHf Qbrh Q2H.
Import alignment.
Import QOK QIk QQr QxZ.
Import Qaii Qad Qu6 Qats Qarb Qa4d Qbjv QaIy.
Theorem witness_key_binding_value {F}(start st before:state 64 F) handle hp out root sec live kinds vp vn:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
has_word st(strlit "m")handle ->witness_path_graph_at st handle hp out root sec live kinds ->setter_value hp handle kinds live vp vn ->
child_run setter_body st setter_root_site before ->
has_word before(strlit "m")handle /\exists next len,witness_path_graph_at before handle next out root sec live kinds /\
setter_value next handle kinds live vp vn /\
FLOOKUP(locals before)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len]) /\
key_workspace_end out<=w2n hp /\aligned 3 hp /\graph_key_buffer before(w2n next)live kinds hp len /\
w2n hp<=w2n next /\replay_path_origins st before hp live kinds live kinds.
Proof.
intros M B Site Hm (Hp & Out & Room & Low & Above & Apart & Blocks & Floor & Mem & Handle & Valid & Paths & Keys) Value Edge.
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(setter_scratch_workspace start st setter_body M B eq_refl Site) as(Layout & o & _ & Output & x & X & Span).
rewrite Out in Output;injection Output as <-;rewrite Hp in X;injection X as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64) by(pose proof(w2n_lt hp);lia).
pose proof(key_conversion_frame entry z hp n val sponge_state_address sponge_pad_address sponge_frontier out) as Transfer.
destruct(setter_handle_footprint handle root sec hp out Room Low) as(Fh & Ph).
assert(Wf:owned_below(witness_memory handle hp kinds live)hp /\hash_permissions(witness_memory handle hp kinds live)sponge_state_address sponge_pad_address out).
{ destruct(dv_memory_footprint hp kinds live out Blocks Above)as(Fd & Pd);split;[exact Fd|exact Pd]. }
destruct Wf as(Fw & Pw).
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fh Ph Handle Exec) as HandZ.
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fw Pw Mem Exec) as MemZ.
destruct(trie_key_encoding entry z hp n val C Hp Lim En Fit Exec) as(hashed & More & (Ret & Next & NextCap & Slice) & _).
pose proof(full_globals_sound (strlit "mpt_hash_scratch") _ (preserves_key_sound _ 16) _ (proj2 key_preserves_workspaces) entry z _ C Exec) as HashG.
destruct(setter_site_heap start st setter_body M B eq_refl Site) as(actual & HH & _ & _ & Al);rewrite Hp in HH;injection HH as <-.
assert(Window:forall a,key_workspace_end out<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory st a).
{ intros a Lo Hi;set(frame:=word_points_to a(memory st a)).
assert(Foot:owned_below frame hp) by(intros x0 ->;exact Hi).
assert(Safe:hash_permissions frame sponge_state_address sponge_pad_address out).
{ apply above_key_workspace;intros x0 ->;exact Lo. }
exact(Transfer frame C Hp Lim En Fit Layout Out OutBound Foot Safe eq_refl Exec). }
set(next:=heap_next hp(n2w(2*key_words hashed n)))in *.
destruct(frame_existing_path_region entry z(key_workspace_end out)hp(w2n next)kinds live _ _ Al ltac:(lia)
Blocks Above Paths Keys Exec Window) as(New & High).
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm|].
exists next,(n2w(2*key_words hashed n));split.
2:{ split;[apply(setter_value_grow hp next handle kinds kinds live live vp vn Value);auto;lia|].
split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ret;reflexivity|].
split;[lia|split;[exact Al|split]].
- apply(allocated_graph_key _ (w2n hp));[lia|exact Al|apply w2n_lt|exact Blocks|exact Slice].
- split;[lia|];intros addr(nd & sk & l & In & Kind & P & L & Cell);left;exists nd,sk,l.
assert(Field:forall off,off=32 \/off=40 ->memory z(nd+n2w off)%w=memory st(nd+n2w off)%w).
{ intros off Off;apply Window;pose proof(proj1 Blocks nd In)as Bound;pose proof(Above nd In);
destruct Kind as[E|E];rewrite E in Bound;cbn[trie_block_bytes]in Bound;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(memory z(nd+n2w 32)%w=panSem.Word sk)in P;
change(memory z(nd+n2w 40)%w=panSem.Word l)in L;
rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L;auto. }
change(witness_path_graph_at z handle next out root sec live kinds).
split;[exact Next|split;[rewrite HashG;exact Out|]].
split;[lia|split;[exact Low|split;[exact Above|split;[exact Apart|]]]].
split;[destruct Blocks as(Fits & Sep);split;[intros n0 In;specialize(Fits n0 In);lia|exact Sep]|split;[exact Floor|]].
split;[apply(witness_memory_raise handle hp);[lia|exact MemZ]|exact(conj HandZ(conj Valid(conj New High)))].
Qed.
End Qdcs.

Module QcMN.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbBH QhX QaCA Qax Qae Qa2W QaFt Qa90 QaSz Qawe Qad Qcs QarZ QaT QaZ QU QT QN QQ Qba QZ QaB Qau Qaj Qboi Qln Qat.

Open Scope N_scope.
Import Qch7 QbBH Qa0q QaDJ QkM QpJ.
Local Opaque evaluate guest_table.

Local Lemma returning_cleanup_arguments {F} dst f args eid key cleanup cleanup_args tail (s t:state 64 F) out:
evaluate(Seq (panLang.Call (Some(Some(Local,dst),Some(eid,(key,releasing_handler eid key cleanup cleanup_args)))) f args) tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z,
extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn [evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc [ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate Run.
- destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);[|discriminate Run].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate Run.
destruct(_ && _)%bool;[|discriminate Run].
lazymatch type of Run with context[evaluate(releasing_handler _ _ _ _,?entry)]=>set(handler:=entry)in * end.
destruct(evaluate(releasing_handler _ _ _ _,handler))as[[r|]u]eqn:H;[injection Run as -> ->|].
all:exfalso;eapply releasing_handler_exit;[exact H|exact Logic.I].
Qed.

Local Lemma witness_database_same_frame {F}(s t:state 64 F) hp db arr n lo hi:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n arr+16*n<=w2n hp ->
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
owned_witness_database s db arr n lo hi ->owned_witness_database t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(owned_witness_database_keeps s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(descriptor_rows_stay s t arr hp n lo hi Fits
(proj2(owned_witness_database_lookup s db arr n lo hi Db))
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End QcMN.

Module QcMO.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qax Qae Qat QZ QaAC Qa9K Qb0j QaBw Qdj QaAe Qnt Qa6 QhA QbuI Qqx QaNI Qbe6 QZj Qa34.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma length_field_write {F}(s t:state 64 F) q writes len program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 56 old=panSem.Word len) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma descriptor_field_write {F}(s t:state 64 F) q writes arr program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 24 old=panSem.Word arr) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros Fits Arr Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Arr|vm_compute;reflexivity|exact Fits].
Qed.

Local Lemma scratch_branch_descriptor_len {F}(s t:state 64 F) hp fp sp br arr ptr len out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "br")br ->has_word s(strlit "arr")arr ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\
memory t(q+n2w 16)%w=panSem.Word br /\memory t(q+n2w 24)%w=panSem.Word arr /\memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros C Ptr O Br Arr P N Run.
assert(Ready:forall (z u:state 64 F) q,
let entry:=set_var (strlit "rec2")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->
evaluate(frame_init(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\
(memory u(q+n2w 16)%w=panSem.Word br /\memory u(q+n2w 24)%w=panSem.Word arr /\memory u(q+n2w 56)%w=panSem.Word len) /\
forall a,outside_allocation q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:has_word entry(strlit "rec2")q /\has_word entry(strlit "br")br /\
has_word entry(strlit "arr")arr /\has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as (Q & B & A & Ps & Ns).
destruct(initialized_branch_record entry u q br arr ptr len out Q B A Ps Ns Fit Tail)
as(Val & _ & _ & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(initialized_branch_pointer entry u q br arr ptr len out Q B A Ps Ns Tail).
- split;[exact(descriptor_field_write entry u q (branch_writes br arr ptr len) arr _ out
ltac:(repeat constructor) ltac:(reflexivity) (branch_trace _ _ _ _ _ _ Q B A Ps Ns) Tail)|].
exact(length_field_write entry u q (branch_writes br arr ptr len) len _ out
ltac:(repeat constructor) ltac:(reflexivity) (branch_trace _ _ _ _ _ _ Q B A Ps Ns) Tail). }
destruct(scratch_record_footprint (strlit "rec2") s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & Slots & _).
exists q;rewrite Mem;exact(conj Val Slots).
Qed.

Theorem returned_witness_branch_fields_len {F}(s t:state 64 F) hp fp sp arr ptr len lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->w2n arr+272<=w2n hp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
bounded_descriptors s arr 17 lo hi ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\record_descriptor_array t q arr 17 lo hi /\
memory t(q+n2w 16)%w=panSem.Word hp /\
memory t hp=panSem.Word(n2w 3) /\
(forall i,1<=i<22 ->memory t(hp+n2w(8*i))%w=panSem.Word(n2w 0)) /\memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros M Ptr O A Space P N Rows Run.
pose proof(branch_node_heap s t hp fp sp arr ptr len out M Ptr O A P N Run)as Older.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(vs & pc & ls & rt & br & z & u & [= <-] & L & Alloc & Tail & ->).
assert(Lookup:FLOOKUP guest_table(strlit "node_new_branch")=
Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Alloc with evaluate(_,?st)=_=>set(input:=st)in * end.
assert(Al:aligned 3 hp) by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(branch_fresh input z hp _ (proj1 M)(proj1 Ptr)(proj1(proj2 O)) Al Alloc)as Fresh.
destruct(new_branch_fields input z hp _ (proj1 M)(proj1 Ptr)(proj1(proj2 O)) Al Alloc)
as(Tag & Zero).
destruct(fresh_node_arenas input z hp fp sp 176 _ Ptr O Fresh)as(Pt & Ot).
destruct Fresh as(-> & Room & _ & _ & _).
match type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Keys:has_word entry(strlit "br")hp /\has_word entry(strlit "arr")arr /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as(B & Arr & Ps & Ns).
assert(Code:code entry=guest_table)
by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)).
destruct(scratch_branch_descriptor_len entry u _ fp sp hp arr ptr len out Code Pt Ot B Arr Ps Ns Tail)
as(q & Val & Node & Desc & Len56).
pose proof(branch_record_heap entry u _ fp sp hp arr ptr len out Code Pt Ot Room B Arr Ps Ns Tail)as Keep.
exists q;split;[exact Val|split;[split|split;[exact Node|split;[|split]]]].
- exact Desc.
- exact(older_heap_keeps_descriptors s u arr 17 hp lo hi Older Space Rows).
- change(memory u hp=panSem.Word(n2w 3));rewrite Keep;[exact Tag|lia].
- intros i Index;change(memory u(hp+n2w(8*i))%w=panSem.Word(n2w 0));rewrite Keep.
+ exact(Zero i ltac:(lia)).
+ rewrite frame_slot_offset by(pose proof(w2n_lt(heap_next hp(n2w 176)));lia);lia.
- exact Len56.
Qed.



Theorem returned_witness_extension_record_len {F}(s t:state 64 F) hp fp sp arr ptr len path plen flag lo hi out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->w2n arr+32<=w2n hp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]) ->
bounded_descriptors s arr 2 lo hi ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\record_descriptor_array t q arr 2 lo hi /\
memory t(q+n2w 8)%w=panSem.Word(n2w 1) /\memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros C Ptr O Arr Space P N Cn Rows Run.
pose proof(extension_record_heap s t hp fp sp arr ptr len path plen flag out C Ptr O Arr P N Cn Run)as Keep.
apply after_mpt_guard in Run;[|exact C].
assert(Ready:forall (z u:state 64 F) q,
let entry:=set_var (strlit "rec")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->
evaluate(frame_init(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\
(memory u(q+n2w 24)%w=panSem.Word arr /\memory u(q+n2w 8)%w=panSem.Word(n2w 1) /\memory u(q+n2w 56)%w=panSem.Word len) /\
forall a,outside_allocation q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:has_word entry(strlit "rec")q /\has_word entry(strlit "arr")arr /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len /\
FLOOKUP(locals entry)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]))
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as (Q & A & Ps & Ns & Word).
destruct(initialized_extension_record entry u q arr ptr len path plen flag out Q A Ps Ns Word Fit Tail)
as(Val & _ & Tag & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(descriptor_field_write entry u q (extension_writes arr ptr len path plen) arr _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail).
- split;[exact Tag|].
exact(length_field_write entry u q (extension_writes arr ptr len path plen) len _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail). }
destruct(scratch_record_footprint (strlit "rec") s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & (Field & Tag & Len56) & _).
exists q;split;[exact Val|split;[split|rewrite Mem;exact(conj Tag Len56)]].
- rewrite Mem;exact Field.
- exact(older_heap_keeps_descriptors s t arr 2 hp lo hi Keep Space Rows).
Qed.
End QcMO.

Module QciV.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Import QafA QaeS QagU Qs8 Qtp Qap QY Qci Qgu Qa1 QaZ Qae.
Import QaiG Q5J QcR QaM.
Import QaY0 QaB5 Qauf QaAI Qadp QaEg Qig Qj0 QFt Qs4 QbU Qax Qad Qazr QlE QaB QlJ QazJ Qeh QeR Qas9 QazK.
Import Parameters.
Import Qbjc Qa2Q Qa2S Qbrm QaB5 QaYZ QaLR QaEg QaAI Qauf QFt Qadp Qj0 Qeh Qax Qkm QauL Qs4 QbU Qazr QaMo QmI QlJ QaL QeR.
Import alignment.
Import QaLR QaEg QaCB Qavs.
Import QazK.
Import QaK9 Qmo.
Import Qbrl Qa2P Qbow QaB5 Qax Qbl3 QgP.
Import QaLQ Qbjb QaN QhL.
Import Qa2R QaAI Qazr QeR.
Import Qbrk Qa2N Qa2O QaNN QtF QaGF QkZ QaW ProtectedGlobal.
Import QaNO QaEe.
Import Qatc QeB QacM Qanf Qud QQr QOK QIk QHf QvE QQ4 Qh9.
Import QgB Qkm Qa2U Qa0m QlJ Qj0 Qeh.
Import Qa2T QdQ Qg7.
Import Qbx.
Import QaMo QaB QOz.
Import Qa0l Qig QauL QaL QkM QpJ Qln QaG QazJ QhJ.
Import QaVk Qauf QaNM Qa1y Qadp QlE QFt Qs4 Qad QbU QajP.
Import Qdk.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbq Qbm QyD QxZ Qud Qae.
Import QaZ QnC Qba Qhc Qzv Qvf Qzu.
Import QzJ QwN Qme Ql0 QcR QgJ.
Import QAF QaP Qan.
Import Qx3 QmB QxL QhA.
Import QAX QBa QA9 QbU QaG QeE QdD QpJ QZ QvX.
Import QiA Qix QAW QA8 Qln QBw Qit Qax QeR QaB QaM QAk QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.
Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.

Import Qaxn QapT QkM Qazr.
Import Qj6 Qj0 Qas9.
Import QaLQ QaM8 QaKp Qau.
Import QaNM QaNN QaCB Qavs QFt QIk.
Import QaNO QacM QeB Qatc Qs4 QaG QlE QaEe QbU QajP Qad.
Import panSem.
Import asm.
Import QaUq Qa0l QlR Qbx QbP.
Import Qadp QlE Qavs QayS QFt Qad Qax QbU QkM QmL QavQ QtF.
Import Qbg5 QaY0 QaYZ QaLR Qa2P Qa2Q Qa2R Qa2S Qa1y Qa2N QaK9 QaEg QaMo Qa2T Qa2U Qa0m QaAI QaLQ QaNM QaM8 QaVk Qa2O Qbrt Qauf QbuV QarZ Qawe.
Import QeB Qs4 QaG QpJ.
Import QT Qaj Qft Qdw Qba QfW Qkl QaC QaI.
Import QfY Qae Qat QN Qa6 Qdt.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Import QaM QapS Q6p QapR Q8Y.
Import QUa.
Import QaqK Qaqt Qagv.
Import Qaof.
Import Qah0 Qabn.
Import QaiA.
Import QasD Qasj Qasi.
Import Qask.
Import QkU Qld Qaiz.
Import Qmh.
Import Qmr QaRr QaRs.
Import QaTq Qmi Qmk Qmm.
Import QaXv.
Import QaUg QaYP QaYQ.
Import QaYR QayS.
Import QeR QazJ QhA QaUh Qas9 QauL Qj0 QgJ Qeh QlJ.
Import QavP Ql4 Qlz QaVc.
Import QmL QavQ Qa9Q Qa0b QaMi.
Import QaMZ Qa3T Qbc3 Qk5.
Import QpJ QblR QblS QaB1 QapT Qauc Qaxn.
Import QaKp QaCB Qavs QaN Qhn QdS.
Import QgP QiU QkZ Qmo QazK Qkm QkT Qig QbP.
Import QEN QJZ.
Import QkM.
Import QhJ QaT Qes QaA.
Import Qatc QaEe.
Import QacM QeB Qs4 QaG QlE Qa1t QaM8 Qa0g QdD QbU QajP Qad QIk.
Import Base.
Import QlR Qci QaV Qa78.
Import Qatc QaGF Qanf QaNO QaNN.
Import Qbjk QaDJ QbbE QaOG QacM QbBB QbFI Qaof QuZ.
Import QbBG QpE Qnt QbFK QEB QOB.
Import QbKi QbFe Qa9K QgO QaAC.
Import QaI0 Qa7V QaER Qa6 Qaj7 QaBw QbiR QaxJ QaAe Qaj Qqx QbuI QaC QaI.
Import QbOV QbOW QbKm Qa90 QaSz QN Qcy Qac QLF Qau.
Import QbKn Qbx5 QbKo QaCw Qat.
Import Qa91 Qax8 QaV6 QaM Qba QaNI QbQ.
Import Qaid Qcs QaEc Q2T QZv QeR Qa2W QaWl QgB QaZ QaB QiU QaBX QaT.
Import QbiS QbOT Qawb QaG Q2V QkM QpJ QaFs Qbfe QeB.
Import QbKk Qlf QbBI QbKj QaFq Qbdf Qa9Z QaFt Qax Qae QT QU QQ Qs4 Qah QbOY.

Import Qatd QbFL Qln Qawe QaN Qad QZ.
Import QbOU QbKl QbFM Qbro Qbx6 QbFN QbBH QarZ QbUI QaNQ QamJ Qu6.
Import Qa0q QcMO Qa34.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition step_new {F}(t:state 64 F)(hp:word 64)(out:panSem.v 64)(size:word 64):Prop:=
(forall node,out=panSem.RStruct[ValWord(n2w 0);ValWord node] ->node=n2w 0 \/w2n hp<=w2n node) /\
(forall q,out=built_record q ->memory t(q+n2w 56)%w=panSem.Word size /\
(memory t(q+n2w 8)%w=panSem.Word(n2w 2) ->forall br,memory t(q+n2w 16)%w=panSem.Word br ->w2n hp<=w2n br)).
Theorem decoded_step_new {F}(s t:state 64 F)(hp fp sp input size:word 64) lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->step_new t hp out size.
Proof.
intros M Arena Order P N Low High Upper Run.
destruct(decoded_step_witness_rows_state s t hp fp sp input size lo hi out M Arena Order
P N Low High Upper Run)
as[(Empty & End)|(count & entry & final & Map & Pointers & ArenaOrder & Size & Arr & Rows & Pe & Ne & Mem & G & Case)].
{ split;[intros node E;rewrite Empty in E;injection E as <-;now left|intros q E;rewrite Empty in E;unfold built_record in E;discriminate E]. }
destruct Case as[(-> & Pair)|(-> & Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=heap_next hp(n2w 32))in *.
destruct(pair_prefix_old_heap entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)
as(arm & end_arm & base & path & plen & flag & MappedArm & PtrArm & OrderArm & GrowArm &
OldCells & A & Ps & Ns & Compact & GArm & MArm & Arm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(older_heap_keeps_descriptors entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(pair_arms arm end_arm out Arm)as[Leaf|Extension].
+ destruct(decoded_leaf_cache arm end_arm base fp sp hp path plen flag input size lo hi out
MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia) Compact Ps Ns Leaf)
as(ptr & len & Answer & _).
split;[intros node E;rewrite Answer in E;injection E as <-;right;lia|intros q E;rewrite Answer in E;unfold built_record in E;discriminate E].
+ destruct(returned_witness_extension_record_len arm end_arm base fp sp hp input size path plen
(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)
as(record & Answer & Record & Tag8 & Len56).
split;[intros node E;rewrite Answer in E;unfold built_record in E;discriminate E|].
intros q E;rewrite Answer in E;unfold built_record in E;injection E as <-.
split;[rewrite Mem,MArm;exact Len56|].
intros T8;rewrite Mem,MArm,Tag8 in T8;injection T8 as T8;discriminate T8.
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=heap_next hp(n2w 272))in *.
change(w2n hp+272<=w2n base)in Size.
destruct(returned_witness_branch_fields_len entry final base fp sp hp input size lo hi out
Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record & Answer & Record & Link & Tag & Zeros & Len56).
split;[intros node E;rewrite Answer in E;unfold built_record in E;discriminate E|].
intros q E;rewrite Answer in E;unfold built_record in E;injection E as <-.
split;[rewrite Mem;exact Len56|].
intros _ br B;rewrite Mem,Link in B;injection B as <-;lia.
Qed.
End QciV.

Module Qcvr.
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
Import QbKl QaI0 Qa7V QaER Qa6 QaBX Qaj7 QaBw Q2T QaWl Qa34 QaEc QeR QZv Qax8 Qax Qae QbiR QaxJ QaAe QarZ Qbfe QaFs QaG Qs4 Qln QaFt Qa90 Qad QZ QT QQ QN QU QaB QaZ Qaj QaNI Qqx QbuI Qba QaC QaI QbQ Qawe.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qa0q QciV Qa96 QIk.
Local Lemma decode_arm_shape:
decode_arm=DecCall(strlit "d") (Comb [One;One]) (strlit "_decode_step")
[Var Local(strlit "db");Var Local(strlit "cur_p");Var Local(strlit "cur_n")] decode_tail.
Proof. reflexivity. Qed.
Local Lemma decoder_step_lookup:
FLOOKUP guest_table(strlit "_decode_step")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__decode_step,Comb [One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma step_same_frame (m:word_heap) q f g:
frame_fields m q f ->frame_fields m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn [frame_fields];try reflexivity.
- intros A (_ & B & _);rewrite A in B;discriminate B.
- intros (_ & A & _) B;rewrite A in B;discriminate B.
- intros (I & _ & A) (J & _ & B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by
(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.
Local Lemma install_preserves_word {F}(s t:state 64 F) q top frame name w:
name<>top_key ->name<>strlit "slot" ->name<>empty_mode ->
FLOOKUP(locals s)(strlit "d")=Some(built_record q) ->
frame_fields(memory s)q frame ->w2n q+88<=dimword 64 ->
has_word s top_key top ->has_word s name w ->
evaluate(install_witness,s)=(None,t) ->has_word t name w.
Proof.
intros Top Slot Mode D Fields Fit T0 W Run.
destruct(seq_done _ _ _ _ Run)as(u & Link & More).
destruct(seq_done _ _ _ _ More)as(v & PutTop & More').
destruct(seq_done _ _ _ _ More')as(z & Select & PutMode).
destruct(store_keeps_bindings _ _ _ _ Link)as(L & _).
destruct(assignment_state _ _ _ _ PutTop)as(value & Value & ->).
cbn [eval] in Value;rewrite L,D in Value;injection Value as <-.
set(entry:=set_var top_key(ValWord q)u)in *.
assert(T:has_word entry top_key q)by apply bind_same.
assert(M:forall a,a<>q ->memory entry a=memory s a).
{ intros a Other.
unfold entry;cbn [set_var set_locals memory].
assert(Addr:eval s (Op Add [pushed_pointer;Const(n2w 0)])=Some(ValWord q)).
{ cbn [pushed_pointer eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(stored_word s u _ (Var Local top_key) q top Addr T0 Link))a Other). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
assert(Fields':frame_fields(memory entry)q frame).
{ destruct frame;cbn [frame_fields]in *;rewrite ?M by(apply Away;lia);exact Fields. }
rewrite(select_slot entry z q frame T Fields' Select)in PutMode.
destruct(assignment_state _ _ _ _ PutMode)as(value & _ & ->).
apply(bind_other _ empty_mode value name w ltac:(congruence)).
apply(bind_other _ (strlit "slot") (ValWord(first_slot frame)) name w ltac:(congruence)).
unfold entry;apply(bind_other _ top_key (ValWord q) name w ltac:(congruence)).
unfold has_word in *;rewrite L;exact W.
Qed.


 
Theorem decode_iteration_new {F}(s t:state 64 F)
(hp fp sp db top input size:word 64) lo hi frames:
witness_configuration s hp fp sp top frames 1 ->
has_word s(strlit "db")db ->
has_word s(strlit "cur_p")input ->has_word s(strlit "cur_n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(snd witness_loop,s)=(None,t) ->
(forall child,has_word t empty_mode(n2w 0) ->has_word t(strlit "result")child ->child=n2w 0 \/w2n hp<=w2n child) /\
(forall q,has_word t top_key q ->has_word t empty_mode(n2w 2) ->memory t(q+n2w 56)%w=panSem.Word size /\
(memory t(q+n2w 8)%w=panSem.Word(n2w 2) ->forall br,memory t(q+n2w 16)%w=panSem.Word br ->w2n hp<=w2n br)).
Proof.
intros (M & Ptrs & Order & Top & Mode & Chain & Owners & _) Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(enter_decode s Mode),decode_arm_shape in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & u & Args & L & Call & Tail & Exit).
rewrite(proj1 M)in L.
destruct(decode_step_call _ _ _ _ (dec_clock s) z hp fp sp top frames val L M Ptrs Order Chain Owners Call)
as(next & Grow & Post).
cbn [extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as <-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock s))in Call.
assert(P:has_word callee(strlit "p")input).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:has_word callee(strlit "n")size).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(decoded_step_new callee z hp fp sp input size lo hi val M Ptrs Order P N Low High Cap Call)as(NewNode & NewRec).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)
by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Leave:forall k w,k<>strlit "d" ->has_word u k w ->has_word t k w).
{ intros k w Diff W;rewrite Exit;apply leave_word;[congruence|exact W]. }
assert(Mode0:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->
has_word t empty_mode(n2w 0) /\has_word t(strlit "result")child).
{ intros child Answer;rewrite Answer in D;pose proof(child_decode_tail entry u child D Tail)as U.
split;apply Leave;try discriminate;rewrite U.
- apply bind_same.
- apply(bind_other _ empty_mode (ValWord(n2w 0)) (strlit "result") child ltac:(discriminate));apply bind_same. }
assert(NotTwo:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->~has_word t empty_mode(n2w 2)).
{ intros child Answer T2;destruct(Mode0 child Answer)as(T0 & _);unfold has_word in T0,T2;rewrite T0 in T2;
injection T2 as T2;discriminate T2. }
assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->forall c,has_word t(strlit "result")c ->c=child).
{ intros child Answer c R;destruct(Mode0 child Answer)as(_ & Rc);unfold has_word in R,Rc;rewrite Rc in R;injection R as ->;reflexivity. }
destruct Post as[(V & _)|[(child & V & _)|(f & (q & V & NZ & Floor & Room & Arena & Ord & PhysicalFields & Ch) & _)]].
- split;[intros c _ R;left;exact(Child(n2w 0)V c R)|intros q _ T2;exfalso;exact(NotTwo _ V T2)].
- split;[intros c _ R;rewrite(Child child V c R);exact(NewNode child V)|intros q _ T2;exfalso;exact(NotTwo _ V T2)].
- rewrite V in D.
pose proof(record_decode_tail entry u q D Tail)as Install.
assert(T:has_word entry top_key top)
by(unfold entry;apply bind_other;[discriminate|exact Top]).
destruct(install_write_address entry u (ValWord(n2w 1)) q top D T Install)as(Link & Kept).
assert(Mode0':~has_word t empty_mode(n2w 0)).
{ assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_ & _ & _ & _ & B & _);exact B).
destruct(install_witness_state entry u (ValWord(n2w 1)) q top (w2n fp)(w2n sp)scratchEnd
frames f D T NZ Floor Room Lim ltac:(vm_compute;discriminate) PhysicalFields Ch Install)
as(_ & _ & Mode' & _).
intro T0;pose proof(Leave empty_mode(n2w 2)ltac:(discriminate)Mode')as T2.
unfold has_word in T0,T2;rewrite T0 in T2;injection T2 as T2;discriminate T2. }
assert(TopQ:has_word t top_key q).
{ assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_ & _ & _ & _ & B & _);exact B).
destruct(install_witness_state entry u (ValWord(n2w 1)) q top (w2n fp)(w2n sp)scratchEnd
frames f D T NZ Floor Room Lim ltac:(vm_compute;discriminate) PhysicalFields Ch Install)
as(_ & Top' & _).
exact(Leave top_key q ltac:(discriminate) Top'). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;pose proof(w2n_lt sp);apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
split;[intros c T0;exfalso;exact(Mode0' T0)|].
intros q' Tq _;assert(q'=q)as ->by(unfold has_word in Tq,TopQ;rewrite TopQ in Tq;injection Tq as ->;reflexivity).
destruct(NewRec q V)as(L56 & B16).
assert(Mt:forall a,a<>q ->memory t a=memory z a)by(intros a A;rewrite Exit;exact(Kept a A)).
split;[rewrite Mt by(apply Away;lia);exact L56|].
intros T8 br B;rewrite Mt in T8,B by(apply Away;lia);exact(B16 T8 br B).
Qed.
End Qcvr.

Module Qdct.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat Qae Qaj QN QT QU Qba QaZ QZ Qcy QaI QaC QbQ.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition hash_store (off:N)e:prog 64:=Store(increment(strlit "nd")(n2w off))e.

Local Lemma cache_after_hash_fields {F}(s t:state 64 F) base digest ret:
has_word s(strlit "nd")base ->has_word s(strlit "hash")digest ->
w2n base+32<=dimword 64 ->
evaluate(node_tail guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0) /\memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros Nd Hash Limit Run.
change(evaluate(Seq(hash_store 0(Const(n2w 0)))(Seq(hash_store 8(Const(n2w 0)))
(Seq(hash_store 16(Const(n2w 0)))(Seq(hash_store 24(loc "hash"))(panLang.Return(loc "nd"))))),s)=
(Some(panSem.Return ret),t))in Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & R1).
destruct(return_after_store _ _ _ _ _ _ R1)as(v & Put8 & R2).
destruct(return_after_store _ _ _ _ _ _ R2)as(w & Put16 & R3).
destruct(return_after_store _ _ _ _ _ _ R3)as(z & Put24 & Exit).
pose proof(increment_eval _ _ _ (n2w 0) Nd)as Address;rewrite(proj1 WORD_ADD_0)in Address.
destruct(stored_word s u _ (Const(n2w 0)) _ (n2w 0) Address eq_refl Put)as(_ & Tag & _).
destruct(store_keeps_bindings _ _ _ _ Put)as(Lu & _).
destruct(store_keeps_bindings _ _ _ _ Put8)as(Lv & _).
destruct(store_keeps_bindings _ _ _ _ Put16)as(Lw & _).
assert(U:has_word u(strlit "nd")base)by(unfold has_word;rewrite Lu;exact Nd).
assert(V:has_word v(strlit "nd")base)by(unfold has_word;rewrite Lv,Lu;exact Nd).
assert(W:has_word w(strlit "nd")base)by(unfold has_word;rewrite Lw,Lv,Lu;exact Nd).
assert(D:eval w(loc "hash")=Some(ValWord digest))by(cbn [loc eval];rewrite Lw,Lv,Lu;exact Hash).
destruct(stored_word u v _ (Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ (n2w 8)U)eq_refl Put8)as(_ & _ & Keep8).
destruct(stored_word v w _ (Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ (n2w 16)V)eq_refl Put16)as(_ & S16 & Keep16).
destruct(stored_word w z _ _ _ _ (increment_eval _ _ _ (n2w 24)W)D Put24)as(_ & _ & Keep24).
rewrite evaluate_eqn in Exit;cbn [evaluate_body]in Exit.
destruct(eval z _)in Exit;[destruct(_<=?_)in Exit|];try discriminate Exit.
injection Exit as _ <-;split;[change(memory z base=panSem.Word(n2w 0))|change(memory z(base+n2w 16)%w=panSem.Word(n2w 0))].
- rewrite Keep24,Keep16,Keep8;[exact Tag| | |];
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
- rewrite Keep24;[exact S16|];intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.

Theorem returned_hashed_constructor_cache {F}(s t:state 64 F) base digest ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit ->has_word s(strlit "hash")digest ->
evaluate(function_body guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0) /\memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros C Heap Top Hash Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & [= <-] & Look & Call & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 32)val C
eq_refl Call)as(addr & Hp & Room & High & -> & _ & _)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord addr))in Hp.
rewrite Heap in Hp;injection Hp as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(memory final base=panSem.Word(n2w 0) /\memory final(base+n2w 16)%w=panSem.Word(n2w 0)).
apply(cache_after_hash_fields entry final base digest ret).
- apply bind_same.
- apply bind_other;[discriminate|exact Hash].
- specialize(Room Top);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt heap_limit);lia.
- exact Tail.
Qed.
End Qdct.

Module Qdcu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qax QcD QLF QiU QGH QaT Qat QU.
Open Scope N_scope.
Import Qau Qag Qcc QZv.
Local Opaque guest_table evaluate.

Import QpE QanA Q0W QUk Qaoe Q2T QeR QZ Qaqs QaB Q3a.

Import Qagu Qaw0 Qae QZj.
Import Qnt.
Import Parameters.
Import QaNI Qawb QcLF Qdct.
Definition resolved_hash_cache {F}(s:state 64 F) (v:panSem.v 64):Prop:=forall ptr,
v=panSem.RStruct[ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] ->
ptr<>n2w 0 ->memory s ptr=panSem.Word(n2w 0) /\memory s(ptr+n2w 16)%w=panSem.Word(n2w 0).

Theorem resolve_step_cache {F} (s t:state 64 F) hp fp sp out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
resolved_hash_cache t out.
Proof.
intros M Ptr O E;unfold function_body in E;cbn [guestFn__resolve_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it & u & _ & A & ->).
destruct (returned_decl _ _ _ _ _ _ _ A) as (err & y & _ & B & ->).
match type of B with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_caught_rlp _ _ _ _ start y out (proj1 M) B) as (args & pc & ls & rt & v & z & _ & L & Run & Rest).
set (input:=set_locals ls (dec_clock start)) in *.
assert (Pre:framed s input hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof (item_framed _ _ _ _ L s input z hp fp sp v Pre Run) as Post.
destruct (returned_item_words _ _ _ _ input z v L (proj1 M) Run) as (tag & hash & len & total & ->).
match type of Rest with evaluate(_,?st)=_=>set (parsed:=st) in * end.
assert (It:FLOOKUP (locals parsed) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total]))
by (unfold parsed;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply return_path_split in Rest;[|reflexivity];destruct Rest as [Bytes|Inline].
2:{ destruct (return_four _ _ _ _ _ _ _ Inline) as (w & x & sz & h & [= <-] & _ & _ & [= <-] & -> & ->).
intros ptr H _;discriminate H. }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as [Empty|Lookup].
{ destruct (return_four _ _ _ _ _ _ _ Empty) as (w & x & sz & h & [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
intros ptr H Nonzero;injection H as <-;contradiction. }
assert (C:code parsed=guest_table) by exact (proj1 (proj1 Post)).
pose proof (after_mpt_guard _ _ _ parsed y out C Lookup) as DB.
destruct (returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs & b & locals0 & sh & val0 & looked & a & _ & DBL & DBR & Cont & ->).
rewrite C in DBL;pose proof (database_lookup_frame _ _ _ _ DBL s (set_locals locals0 (dec_clock parsed)) looked hp fp sp val0 Post DBR) as PostDB.
match type of Cont with evaluate(_,?st)=_=>set (found:=st) in * end.
assert (IF:FLOOKUP (locals found) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply return_path_split in Cont;[|reflexivity];destruct Cont as [Miss|Hit].
2:{ destruct (return_four _ _ _ _ _ _ _ Hit) as (w & x & sz & h & [= <-] & _ & _ & H & -> & ->).
cbn [eval] in H;rewrite IF in H;injection H as <-.
intros ptr Eq _;discriminate Eq. }
destruct (returned_bind_state _ _ _ _ _ _ _ _ Miss) as (argsH & pcH & lsH & rtH & node & alloc & final & Hargs & LH & Alloc & Ret & ->).
cbn [extra.OPT_MMAP eval] in Hargs;rewrite IF in Hargs;injection Hargs as <-.
destruct PostDB as (Map & _ & P & Low & High).
assert (Code:code found=guest_table) by exact (proj1 Map);rewrite Code in LH.
pose proof (hashed_call_fresh hash pcH lsH rtH (dec_clock found) alloc hp fp sp node LH Code P O Alloc) as Fresh.
assert(Tag:memory alloc hp=panSem.Word(n2w 0) /\memory alloc(hp+n2w 16)%w=panSem.Word(n2w 0)).
{ assert(Fn:FLOOKUP guest_table(strlit "node_new_hashed")=Some
([(strlit "hash",One)],(function_body guestFn_node_new_hashed,One)))by(vm_compute;reflexivity).
pose proof LH as Look;unfold lookup_code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>exact(returned_hashed_constructor_cache st alloc hp hash node
Code (proj1 P) (proj1(proj2 O)) eq_refl Alloc)end. }
destruct Fresh as (-> & Room & Limit & _ & Outside).
destruct (return_four _ _ _ _ _ _ _ Ret) as (w & x & sz & h & [= <-] & X & [= <-] & [= <-] & -> & ->).
cbn [eval set_var set_locals locals] in X;rewrite FLOOKUP_UPDATE in X;injection X as <-.
intros ptr Eq _;injection Eq as EqP;subst ptr;exact Tag.
Qed.
End Qdcu.

Module Qcvs.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QbOV QbOW QbKm QarZ QbiS Qawb QaBX QaV6 QaWl Qa34 QaFt Qa90 QaSz QeR QZv Q2T Qax Qae Qad QQ QaG QaFs Qs4 Qln Qbfe QN QT QU Qba QaZ QZ Qcy QaB Qac QLF Qau QaNI Qawe QaM.

Import Qbmh QHf QOK.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Base.
Import words.
Import lemmas.
Import panSem.
Import Ast.
Import QbiS QbOT Qawb Qax Qae QQ QaG Qs4 Q2V QkM QpJ QaFs Qbfe QeB QZ Qln QT Qawe.
Import Ast.
Import QarZ.
Import QacM QuZ Qa0q Qdcu Qbro QaDJ Qa96 QIk Qud QvE QQ4 Qh9.
Theorem resolved_child_extras {F}(s t:state 64 F)
(hp fp sp child:word 64) lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(witness_value_slices lo hi kinds live)(memory s) ->decoded_extras s live kinds ->
evaluate(function_body guestFn__resolve_step,s)=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord child;ValWord(n2w 0);ValWord(n2w 0)])),t) ->
exists next ks more,arena_pointers t next fp sp /\ordered_arenas next fp sp /\
trie_blocks(w2n next)more ks /\holds(trie_graph_assertion ks more)(memory t) /\
holds(witness_value_slices lo hi ks more)(memory t) /\live_child more child /\
(forall n,live n ->more n /\ks n=kinds n) /\witness_nodes_added_above(w2n hp)live more /\decoded_extras t more ks /\
(forall n,more n ->~live n ->ks n=hashed_block).
Proof.
intros M Arena Order Layout Graph Values Extras Run.
destruct(resolve_step_heap s t hp fp sp _ M Arena Order Run)as(Frame & Child).
pose proof(resolve_step_cache s t hp fp sp _ M Arena Order Run)as TagC.
assert(Tag:forall ptr,_ ->ptr<>n2w 0 ->memory t ptr=panSem.Word(n2w 0))by(intros ptr E N0;exact(proj1(TagC ptr E N0))).
pose proof(decoded_extras_old s t hp live kinds Layout Extras Frame)as OldX.
pose proof Order as(HBase & HCap & _ & _ & _ & HAl & _).
destruct(resolve_step_post s t hp fp sp _ M Arena Order Run)
as(next & Grow & NextOrder & NextArena & _ & Result).
destruct(decide(child=n2w 0))as[->|Nonzero].
- exists next,kinds,live;split;[exact NextArena|split;[exact NextOrder|]].
split.
+ destruct Layout as(A & B);split;[intros n In;specialize(A n In);lia|exact B].
+ exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Graph Frame)
(conj(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Frame)
(conj(or_introl eq_refl)(conj (fun n In=>conj In eq_refl)(conj(fun n In=>or_introl In)(conj OldX(fun n Mn Nn=>False_rect _(Nn Mn)))))))).
- destruct(Child child eq_refl)as[Bad| ->];[contradiction|].
assert(Room:w2n hp+32<=w2n next).
{ destruct Result as[(p & E & Fit)|(p & bytes & hash & E)];[injection E as <-;exact Fit|discriminate E]. }
destruct(publish_hashed_witness_node (memory s)(memory t)hp(w2n next)lo hi kinds live Layout Room
Graph Values Frame (Tag hp eq_refl Nonzero))as(Blocks & Structure & Payload).
exists next,(extended_kind kinds hp hashed_block),(fun n=>live n \/n=hp).
split;[exact NextArena|split;[exact NextOrder|split;[exact Blocks|split;[exact Structure|split;[exact Payload|]]]]].
split;[right;right;reflexivity|split].
+ intros n In;split;[now left|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
destruct Layout as(Fit & _);specialize(Fit hp In);destruct(kinds hp);cbn [trie_block_bytes]in Fit;lia.
+ split;[intros q [In| ->];[now left|right;lia]|].
pose proof NextOrder as(_ & NHi & _).
split.
2:{ intros n [I| ->] NI;[contradiction|unfold extended_kind;destruct(decide(hp=hp));congruence]. }
apply(decoded_extras_extend t live kinds hp hashed_block OldX).
* intro In;destruct Layout as(Fit & _);specialize(Fit hp In);pose proof(trie_minimum_block(kinds hp));lia.
* exact HAl.
* apply fresh_cache_domain;[exact HBase|lia|exact HAl].
* rewrite(proj2(TagC hp eq_refl Nonzero));cbn[theWord];change heapEnd with 33806089704;cbn;lia.
* exact Logic.I.
Qed.


Theorem resolve_iteration_new {F}(s t:state 64 F)
(hp fp sp db originals top:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
witness_forest s hp lo hi kinds live ->
has_word s top_key top ->has_word s empty_mode(n2w 2) ->has_word s(strlit "db")db ->
has_word s(strlit "slot")(n2w(witness_frame_item frame)) ->
evaluate(snd witness_loop,s)=(None,t) ->
(forall a,w2n sp<=w2n a ->a<>(top+n2w 80)%w ->memory t a=memory s a) /\
(forall child,has_word t empty_mode(n2w 0) ->has_word t(strlit "result")child ->child=n2w 0 \/w2n hp<=w2n child).
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(enter_resolution s Mode)in Run.
assert(HpRange:w2n hp<=w2n heap_limit)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array & prev & _ & Descriptor & _ & _ & _).
assert(Small:witness_frame_item frame<witness_record_rows frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_ & _ & _ & (Fits & _) & _);cbn;lia. }
destruct(resolved_witness_slot_bounds s t hp fp sp db originals top rec_array n
(witness_record_rows frame)(witness_frame_item frame)lo hi M Arena Order HpRange DbSize Db
Descriptor Small Top Slot DbLocal Run)
as(callee & mid & finish & value & input & size & Layout & DbC & Exit & InL & InH &
P & N & Call & Tail & Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in *.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in *.
assert(Code:code callee=guest_table)by exact(eq_trans(f_equal (@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal (@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal (@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal (@globals _ _)Layout).
assert(Ptrs:arena_pointers callee hp fp sp)by(unfold arena_pointers;rewrite G;exact Arena).
destruct(resolve_step_post callee mid hp fp sp value Map Ptrs Order Call)
as(next & Grow & NextOrder & Next & High & Choice).
assert(T:has_word enter top_key top)
by(unfold has_word,enter,before,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)
by(unfold enter;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Above _];change(memory mid a=memory s a);rewrite <-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(resolve_tail_footprint enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_ & Low & End & _);apply frame_slot_offset;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_ & Low & _);destruct NextOrder as(_ & A & B & C & _);lia. }
destruct(resolve_step_heap callee mid hp fp sp value Map Ptrs Order Call)as(Old & At).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->
has_word finish key w ->has_word t key w).
{ intros key w Diff Arr W;rewrite Exit;apply leave_word;[congruence|apply leave_word;[congruence|exact W]]. }
split.
{ intros a A N80;rewrite Exit;change(memory finish a=memory s a);rewrite KeepMeta by exact N80;rewrite <-Mem;apply High;exact A. }
intros c T0 Rc.
destruct Choice as[(child & Result & ChildBound)|(p0 & n0 & hash & Result)].
- rewrite Result in R.
destruct(resolved_witness_state false enter finish top child (n2w 0)(n2w 0)
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(_ & _ & Child & _).
pose proof(Final(strlit "result")child ltac:(discriminate) ltac:(discriminate) Child)as Ct.
unfold has_word in Rc,Ct;rewrite Ct in Rc;injection Rc as <-.
destruct(At child Result)as[->| ->];[now left|right;lia].
- rewrite Result in Call.
destruct(resolved_reference_payload_words callee mid input size p0 n0 hash Code P N Call)
as(ptr & len & -> & ->).
rewrite Result in R.
destruct(resolved_witness_state true enter finish top ptr len hash
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(_ & Md & _).
pose proof(Final empty_mode _ ltac:(discriminate) ltac:(discriminate) Md)as Mt.
unfold has_word in T0,Mt;rewrite Mt in T0;injection T0 as T0;discriminate T0.
Qed.

Theorem resolve_iteration_paths {F}(s t:state 64 F)
(hp fp sp db originals top:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
witness_forest s hp lo hi kinds live ->decoded_extras s live kinds ->separated_graph_paths s(w2n hp)live kinds ->
has_word s top_key top ->has_word s empty_mode(n2w 2) ->has_word s(strlit "db")db ->
has_word s(strlit "slot")(n2w(witness_frame_item frame)) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next ks more descends,w2n hp<=w2n next /\
arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key top /\has_word t empty_mode(n2w(resolve_mode descends)) /\
witness_chain(memory t)(w2n sp)scratchEnd top(frame::rest) /\
active_witness_records t next lo hi ks more top(frame::rest) /\
separated_record_arrays (memory t) top(frame::rest) ks more /\
owned_witness_database t db originals n lo hi /\
witness_forest t next lo hi ks more /\witness_next_payload t lo hi more descends /\
witness_nodes_added_above(w2n hp)live more /\old_heap_words s t hp /\(forall n0,live n0 ->ks n0=kinds n0) /\
has_word t(strlit "db")db /\(forall v,has_word s go_key v ->has_word t go_key v) /\decoded_extras t more ks /\separated_graph_paths t(w2n next)more ks /\
(forall L,path_cells_above s L live kinds ->path_cells_above t L more ks).
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Extras Paths Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(enter_resolution s Mode)in Run.
assert(HpRange:w2n hp<=w2n heap_limit)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array & prev & _ & Descriptor & _ & _ & _).
assert(Small:witness_frame_item frame<witness_record_rows frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_ & _ & _ & (Fits & _) & _);cbn;lia. }
destruct(resolved_witness_slot_bounds s t hp fp sp db originals top rec_array n
(witness_record_rows frame)(witness_frame_item frame)lo hi M Arena Order HpRange DbSize Db
Descriptor Small Top Slot DbLocal Run)
as(callee & mid & finish & value & input & size & Layout & DbC & Exit & InL & InH &
P & N & Call & Tail & Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in *.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in *.
assert(Code:code callee=guest_table)by exact(eq_trans(f_equal (@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal (@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal (@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal (@globals _ _)Layout).
assert(Ptrs:arena_pointers callee hp fp sp)by(unfold arena_pointers;rewrite G;exact Arena).
destruct(resolve_step_post callee mid hp fp sp value Map Ptrs Order Call)
as(next & Grow & NextOrder & Next & High & Choice).
assert(T:has_word enter top_key top)
by(unfold has_word,enter,before,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)
by(unfold enter;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Above _];change(memory mid a=memory s a);rewrite <-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(resolve_tail_footprint enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_ & Low & End & _);apply frame_slot_offset;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_ & Low & _);destruct NextOrder as(_ & A & B & C & _);lia. }
destruct(resolve_step_heap callee mid hp fp sp value Map Ptrs Order Call)as(Old & _).
assert(Kept:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepNew by lia;rewrite Old by exact Low;rewrite Mem;reflexivity. }
assert(KeptRecords:forall a,active_witness_record_cell(memory s)top(frame::rest)a ->memory t a=memory s a).
{ intros a Seat;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepMeta;[|exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ _ Chain Ceiling Seat (or_intror(or_intror eq_refl)))].
destruct(active_record_observations_in_scratch top(frame::rest)(memory s)(w2n sp)scratchEnd a Chain Ceiling Seat)
as(Above & _);rewrite <-Mem;apply High;exact Above. }
assert(Incoming:witness_forest callee hp lo hi kinds live)by(unfold witness_forest;rewrite Mem;exact Forest).
destruct Incoming as(Blocks & Graph & Values).
assert(ExC:decoded_extras callee live kinds)by(unfold decoded_extras,witness_edges,slot_at;rewrite Mem;exact Extras).
pose proof Order as(_ & _ & _ & _ & _ & HpAl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Dc & _ & Bc & _).
assert(PathC:separated_graph_paths callee(w2n hp)live kinds).
{ intros q Q Pb;destruct(Paths q Q Pb)as(key & len & P1 & P2 & Sl & Dj);exists key,len;rewrite Mem.
split;[exact P1|split;[exact P2|split;[|exact Dj]]].
destruct Sl as[Z|(Kf & Pre)];[now left|right;split;[exact Kf|]].
intros q0 Q0;destruct(Pre q0 Q0)as(w & Lw & Sw);exists w;split;[|exact Sw].
unfold loaded_byte,mem_load_byte in *;assert(BL:be callee=be s)by(pose proof(f_equal(@be _ _)Layout)as X;cbn in X;exact X).
rewrite Mem,(proj2 Map),BL,<-(proj2 M);exact Lw. }
assert(Outcome:exists ks more descends,witness_forest mid next lo hi ks more /\decoded_extras mid more ks /\separated_graph_paths mid(w2n next)more ks /\
(forall q,more q ->~live q ->~path_block(ks q)) /\
(forall n0,live n0 ->more n0 /\ks n0=kinds n0) /\witness_nodes_added_above(w2n hp)live more /\
has_word finish top_key top /\has_word finish empty_mode(n2w(resolve_mode descends)) /\
witness_next_payload finish lo hi more descends /\
globals finish=globals mid /\witness_chain(memory finish)(w2n sp)scratchEnd top(frame::rest)).
{ destruct Choice as[(child & Result & ChildBound)|(p0 & n0 & hash & Result)].
- rewrite Result in Call,R.
destruct(resolved_child_extras callee mid hp fp sp child lo hi kinds live
Map Ptrs Order Blocks Graph Values ExC Call)
as(end_heap & ks & more & Ptr & _ & NewBlocks & NewGraph & NewValues & Live & Monotone & Growth & XMid & HashNew).
pose proof(proj1 Ptr)as End;rewrite(proj1 Next)in End;injection End as <-.
destruct(resolved_witness_state false enter finish top child (n2w 0)(n2w 0)
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop & Md & Child & Global & Ch & _).
exists ks,more,false;split;[exact(conj NewBlocks(conj NewGraph NewValues))|split;[exact XMid|split;[intros q Q Pb;destruct(classical_dec(live q))as[Lq|Nq];[exact(old_paths_survive callee mid hp next live kinds more ks PathC Blocks HpAl Grow Dc Bc Old Growth(fun n0 H=>proj2(Monotone n0 H))q Lq Pb)|rewrite(HashNew q Q Nq)in Pb;destruct Pb as[E|E];discriminate E]|]]].
split;[intros q Q Nq Pb;rewrite(HashNew q Q Nq)in Pb;destruct Pb as[E|E];discriminate E|].
split;[exact Monotone|split;[exact Growth|]].
split;[exact FinalTop|split;[exact Md|split;[exists child;auto|auto]]].
- rewrite Result in Call.
destruct(resolved_reference_payload_words callee mid input size p0 n0 hash Code P N Call)
as(ptr & len & -> & ->).
destruct(Bounds ptr len hash Result)as(L & H).
rewrite Result in R.
destruct(resolved_witness_state true enter finish top ptr len hash
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop & Md & (CurP & CurN) & Global & Ch & _).
exists kinds,live,true;split;[|split;[exact(decoded_extras_old callee mid hp live kinds Blocks ExC Old)|split;[intros q Q Pb;exact(old_paths_survive callee mid hp next live kinds live kinds PathC Blocks HpAl Grow Dc Bc Old(fun n0 H=>or_introl H)(fun n0 H=>eq_refl)q Q Pb)|]]].
+ split.
* destruct Blocks as(Fit & Disjoint);split;[intros q In;specialize(Fit q In);lia|exact Disjoint].
* exact(conj(preserve_older_witness_graph _ _ hp _ _ Blocks Graph Old)
(preserve_older_witness_values _ _ hp lo hi _ _ Blocks Values Old)).
+ split;[intros q Q Nq;contradiction|split;[intros q In;exact(conj In eq_refl)|split;[intros q In;now left|]]].
split;[exact FinalTop|split;[exact Md|split;[exists ptr,len;auto|auto]]]. }
destruct Outcome as(ks & more & descends & (LayoutMid & GraphMid & ValuesMid) & XMid & PathMid & NewNP &
Extends & NewAbove & FinalTop & Md & Payload & Global & Ch).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->
has_word finish key w ->has_word t key w).
{ intros key w Diff Arr W;rewrite Exit;apply leave_word;[congruence|apply leave_word;[congruence|exact W]]. }
assert(NextT:arena_pointers t next fp sp).
{ rewrite Exit;change(arena_pointers finish next fp sp);unfold arena_pointers;rewrite Global;exact Next. }
assert(Owned:owned_witness_database t db originals n lo hi).
{ destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
refine(owned_witness_database_keeps s t db originals n lo hi hp Db (proj1 Arena)
_ Dom Endian _ _).
- exists next;split;[exact(proj1 NextT)|split;[exact Grow|exact(proj1(proj2 NextOrder))]].
- intros a Above Low;exact(Kept a Low).
- apply(descriptor_rows_stay s t originals hp n lo hi DbSize
(proj2(owned_witness_database_lookup s db originals n lo hi Db))).
intros a Above Low;exact(Kept a Low). }
exists next,ks,more,descends;split;[exact Grow|split;[exact NextT|split;[exact NextOrder|]]].
split;[apply Final;[discriminate|discriminate|exact FinalTop]|].
split;[apply Final;[discriminate|discriminate|exact Md]|].
split;[rewrite Exit;exact Ch|].
split;[exact(preserve_active_witness_records s t hp next lo hi kinds live ks more
top(frame::rest)Records Grow Extends Kept KeptRecords)|].
split;[exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more top(frame::rest)
Records Separated NewAbove (fun j J=>proj2(Extends j J)) KeptRecords)|].
split;[exact Owned|split].
- rewrite Exit;change(witness_forest finish next lo hi ks more);split;[exact LayoutMid|].
exact(conj(preserve_older_witness_graph _ _ next _ _ LayoutMid GraphMid KeepNew)
(preserve_older_witness_values _ _ next lo hi _ _ LayoutMid ValuesMid KeepNew)).
- split;[|split;[exact NewAbove|split;[exact Kept|split;[intros j J;exact(proj2(Extends j J))|split]]]].
2:{ unfold has_word;rewrite(QaM.framed_sound (strlit "db") resolve_arm eq_refl s t None Run Logic.I);exact DbLocal. }
2:{ split;[intros v V;unfold has_word;rewrite(QaM.framed_sound go_key resolve_arm eq_refl s t None Run Logic.I);exact V|].
split;[apply(decoded_extras_old mid t next more ks LayoutMid XMid);intros a Below;rewrite Exit;exact(KeepNew a Below)|].
pose proof NextOrder as(_ & _ & _ & _ & _ & NAl & _).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dw & _ & Bw & _).
split.
{ intros q Q Pb;apply(old_paths_survive mid t next next more ks more ks PathMid LayoutMid NAl(N.le_refl _));
[rewrite Dw,Dc,(proj2 Map),(proj2 M);reflexivity|rewrite Bw,Bc;pose proof(f_equal(@be _ _)Layout)as X;cbn in X;exact(eq_sym X)|intros a Below;rewrite Exit;exact(KeepNew a Below)|intros n0 H;now left|intros n0 H;reflexivity|exact Q|exact Pb]. }
intros L Ab.
assert(AbC:path_cells_above callee L live kinds)by(unfold path_cells_above;rewrite Mem;exact Ab).
assert(AbM:path_cells_above mid L more ks).
{ intros q Q Pb key len K Lq a A;destruct(classical_dec(live q))as[Lv|Nv].
- exact(old_cells_survive callee mid hp L live kinds ks AbC Blocks Old(fun n0 H=>proj2(Extends n0 H))q Lv Pb key len K Lq a A).
- exfalso;exact(NewNP q Q Nv Pb). }
assert(KeepT:forall a,w2n a+8<=w2n next ->memory t a=memory mid a)by(intros a0 B0;rewrite Exit;exact(KeepNew a0 B0)).
intros q Q Pb key len K Lq a A;exact(old_cells_survive mid t next L more ks ks AbM LayoutMid KeepT(fun n0 _=>eq_refl)q Q Pb key len K Lq a A). }
destruct descends.
+ destruct Payload as(p & n0 & CurP & CurN & L & H).
exists p,n0;split;[apply Final;[discriminate|discriminate|exact CurP]|].
split;[apply Final;[discriminate|discriminate|exact CurN]|auto].
+ destruct Payload as(child & Returned & Live);exists child;split.
* apply Final;[discriminate|discriminate|exact Returned].
* exact Live.
Qed.
End Qcvs.

Module Qdcv.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QbFM Qbro Qbx6 QarZ Qa91 Qawe Qa2W QaFt QaWl QaEc Qcs Qaid QZv QeR Q2T Qax Qae Qax8 QaV6 QaBX Qad Qs4 Qln QU QaM Qba QQ QaNI QbQ QaZ.

Open Scope N_scope.


Import QbFN QaEc QaWs QbUV Qcvr Qcvs Qb1n QciV Qa0q QacM QaI0 QGH Qa7V.
Local Opaque evaluate.




Local Lemma witness_database_rows_fit {F}(s:state 64 F) db arr n lo hi end_db:
protected_witness_database s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_ & _ & _ & _ & _ & _ & _ & Fit & _);exact Fit. Qed.

Lemma witness_chain_unique m lo lo' hi top fs fs':witness_chain m lo hi top fs ->witness_chain m lo' hi top fs' ->fs=fs'.
Proof.
revert top lo lo' fs';induction fs as[|f rest IH];intros top lo lo' fs' A B;destruct fs' as[|g more].
- reflexivity.
- destruct B as(NZ & _);cbn in A;contradiction.
- destruct A as(NZ & _);cbn in B;contradiction.
- destruct A as(_ & _ & _ & Ff & prev & L & Ta);destruct B as(_ & _ & _ & Fg & prev' & L' & Tb).
rewrite L in L';injection L' as <-.
assert(f=g)as ->.
{ destruct f as[|i],g as[|j];cbn in Ff,Fg.
- reflexivity.
- destruct Fg as(_ & T2 & _);rewrite Ff in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(_ & T2 & _);rewrite Fg in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(Ii & _ & Ci);destruct Fg as(Ij & _ & Cj);rewrite Ci in Cj;injection Cj as Cj.
change(dimword 64)with 18446744073709551616 in Cj.
rewrite !N.mod_small in Cj by lia;subst;reflexivity. }
f_equal;exact(IH prev _ _ more Ta Tb).
Qed.
End Qdcv.

Module Qdcw.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaCw QZj QhA Qb8u Qa91 Qa2W Qawe QaWl QZv Q2T QeR Qax Qae QarZ Qs4 Qln QaB Qba QaZ QU QQ.
Import finite_map.
Import panSem.
Import Qbx5 QbKo QeR Qax Qae Q2T QarZ Qa91 Qawe Qa2W QaWl Qs4 Qln Qbro QaB QU QaM QQ Qat QaT.
Import QbKn Qbx6 Qa0q QaWs QciU Qb1n QacM QZv QGH QaCw Qb8u QZ QpJ QkM QaDJ.
Import QbUV Qa97 Qa96 QIk QaNF.
Import Qbmh QHf QOK.
Open Scope N_scope.
Local Opaque evaluate.
Theorem resume_iteration_paths {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
has_word s(strlit "db")db ->has_word s go_key(n2w 1) ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
asm_extras s top(frame::rest)0 live kinds hi ->(forall n,live n ->n<>n2w 0) ->hi<=heapEnd ->
separated_graph_paths s(w2n hp)live kinds ->record_paths s top(frame::rest)(w2n hp)live kinds ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next parent frames mode ks more,
w2n hp<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key parent /\has_word t empty_mode(n2w mode) /\
has_word t(strlit "db")db /\has_word t go_key(n2w 1) /\
witness_chain(memory t)(w2n sp)scratchEnd parent frames /\
witness_forest t next lo hi ks more /\
active_witness_records t next lo hi ks more parent frames /\
separated_record_arrays (memory t) parent frames ks more /\
protected_witness_database t db arr n lo hi end_db /\
witness_range_separated 0 (w2n end_db)ks more /\
((mode=0 /\exists node,has_word t(strlit "result")node /\live_child more node) \/
(mode=2 /\exists f tail,frames=f::tail /\has_word t(strlit "slot")(n2w(witness_frame_item f)))) /\
asm_extras t parent frames mode more ks hi /\
separated_graph_paths t(w2n next)more ks /\record_paths t parent frames(w2n next)more ks /\
(forall L,L<=w2n hp ->path_cells_above s L live kinds ->record_above s top(frame::rest)L ->
path_cells_above t L more ks /\record_above t parent frames L).
Proof.
intros M Arena Order Top Mode Child Live Db Go Chain Forest Records Separated Owned Prefix Hi End Asm NZ HiE Paths RecP Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(DomT & _ & BeT & _).
pose proof Chain as ChainC.
destruct(hash_entry_extras s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Order Top Mode Child Live Chain Forest Records Separated Owned Prefix Run)
as(entry & last & Arm & Exit & Map & Ptrs & Ch & Trees & Records' & Sep & Owned' & Locals & WritesE & AboveE).
destruct(evaluate_invariants _ _ _ _ Arm)as(DomA & _ & BeA & _).
assert(DomL:memaddrs t=memaddrs last)by(rewrite Exit;reflexivity).
assert(BeL:be t=be last)by(rewrite Exit;reflexivity).
assert(MemL:memory t=memory last)by(rewrite Exit;reflexivity).
assert(DomE:memaddrs entry=memaddrs s)by(rewrite <-DomA,<-DomL;exact DomT).
assert(BeE:be entry=be s)by(rewrite <-BeA,<-BeL;exact BeT).
pose proof(w2n_lt hp)as HpL.
destruct(hash_writes_cells s entry hp live kinds(proj1 Forest)WritesE)as(ExE & HdE).
pose proof(paths_writes s entry(w2n hp)live kinds HpL DomE BeE ExE HdE Paths)as PathsE.
pose proof(record_paths_writes s entry(w2n sp)top(frame::rest)(w2n hp)live kinds ChainC HpL RecP DomE BeE ExE(fun a A _ _ _=>AboveE a A))as RecPE.
assert(ExL:forall fl lv kd a,memory t a<>memory last a ->live_node_cell lv kd a \/fl<=w2n a)
by(intros fl lv kd a Cg;exfalso;apply Cg;rewrite MemL;reflexivity).
assert(ToT:forall fl lv kd,fl<dimword 64 ->separated_graph_paths last fl lv kd ->separated_graph_paths t fl lv kd).
{ intros fl lv kd Cap Pl;apply(paths_writes last t fl lv kd Cap DomL BeL(ExL fl lv kd));[|exact Pl].
intros;rewrite MemL;split;reflexivity. }
assert(ToR:forall fl lv kd pa fs,fl<dimword 64 ->witness_chain(memory last)(w2n sp)scratchEnd pa fs ->
record_paths last pa fs fl lv kd ->record_paths t pa fs fl lv kd).
{ intros fl lv kd pa fs Cap Cl Rl;apply(record_paths_writes last t(w2n sp)pa fs fl lv kd Cl Cap Rl DomL BeL(ExL fl lv kd)).
intros;rewrite MemL;reflexivity. }
assert(AsmE:asm_extras entry top(frame::rest)0 live kinds hi).
{ destruct Asm as(XS & RecS & DupS & ResS).
pose proof(chain_cells_from_frame(memory s)(memory entry)(w2n sp)top(frame::rest)ChainC(fun a A _ _ _=>AboveE a A))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecE & BrsE).
split;[exact(extras_hash_writes s entry hp live kinds(proj1 Forest)XS WritesE)|split;[exact RecE|split;[rewrite BrsE;exact DupS|]]].
intros _ r R;pose proof(Locals(strlit "result")child ltac:(discriminate)Child)as CE.
unfold has_word in R,CE;rewrite CE in R;injection R as <-;rewrite BrsE;exact(ResS eq_refl child Child). }
assert(Final:forall name w,name<>strlit "hash" ->has_word last name w ->has_word t name w).
{ intros name w Ne W;rewrite Exit;apply leave_word;[congruence|exact W]. }
assert(RecordLeave:forall heap ks more parent frames,
active_witness_records last heap lo hi ks more parent frames ->
active_witness_records t heap lo hi ks more parent frames).
{ intros heap ks more parent frames Recorded.
apply(preserve_active_witness_records last t heap heap lo hi ks more ks more parent frames Recorded);
[reflexivity|intros node In;auto|intros a _;rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(DatabaseLeave:protected_witness_database last db arr n lo hi end_db ->
protected_witness_database t db arr n lo hi end_db).
{ intros H;apply(protected_witness_database_keeps last t db arr n lo hi end_db H);
[rewrite Exit;reflexivity|rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(CE:forall L,path_cells_above s L live kinds ->path_cells_above entry L live kinds).
{ intros L Ab nd In Pb kx lx Kx Lx ax Ax;rewrite(proj1(HdE nd In Pb))in Kx;rewrite(proj2(HdE nd In Pb))in Lx;exact(Ab nd In Pb kx lx Kx Lx ax Ax). }
assert(RAE:forall L,record_above s top(frame::rest)L ->record_above entry top(frame::rest)L).
{ intros L RA;exact(record_above_keep s entry(w2n sp)top(frame::rest)L ChainC RA(fun a A _ _ _=>AboveE a A)). }
assert(CL:forall L lv kd,path_cells_above last L lv kd ->path_cells_above t L lv kd)
by(intros L lv kd C0;unfold path_cells_above;rewrite MemL;exact C0).
assert(RL:forall L pa fs,witness_chain(memory last)(w2n sp)scratchEnd pa fs ->record_above last pa fs L ->record_above t pa fs L)
by(intros L pa fs C0 R0;exact(record_above_keep last t(w2n sp)pa fs L C0 R0(fun a _ _ _ _=>f_equal(fun m=>m a)MemL))).
rewrite(enter_resume s top Mode Top (proj1 Chain))in Run.
assert(Db':has_word t(strlit "db")db).
{ unfold has_word;rewrite(QaM.framed_sound (strlit "db") resume_nonempty eq_refl s t None Run Logic.I).
exact Db. }
assert(Go':has_word t go_key(n2w 1)).
{ unfold has_word;rewrite(QaM.framed_sound go_key resume_nonempty eq_refl s t None Run Logic.I).
exact Go. }
assert(T:has_word entry top_key top)by exact(Locals top_key top ltac:(discriminate)Top).
assert(Md:has_word entry empty_mode(n2w 0))by exact(Locals empty_mode (n2w 0) ltac:(discriminate)Mode).
assert(R:has_word entry(strlit "result")child)by exact(Locals (strlit "result") child ltac:(discriminate)Child).
destruct frame as[|slot].
- destruct(ext_state_extras entry last hp fp sp top child db arr end_db n lo hi
rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix End AsmE HiE Arm)
as(parent & Rise & A & O & P & Mode' & Result & C & New & Active & S & Database & Disjoint & XL).
destruct(ext_state_paths entry last hp fp sp top child lo hi rest kinds live Map Ptrs Order T R Live Ch Trees PathsE RecPE Arm)as(PT & RT & CT).
pose proof Ch as(_ & LowE & _ & _ & saved & LinkE & _).
destruct(extension_resume_footprint entry last hp fp sp top saved Map Ptrs Order T LinkE LowE Arm)as(PS & _).
assert(PE:parent=saved)by(unfold has_word in P,PS;rewrite P in PS;injection PS as E;exact E).
subst parent;rewrite LinkE in RT;cbn[theWord]in RT.
exists(heap_next hp(n2w 56)),saved,rest,0,(extended_kind kinds hp extension_block),(fun node=>live node \/node=hp).
split;[exact Rise|split;[rewrite Exit;exact A|split;[exact O|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Disjoint|]]].
split;[left;split;[reflexivity|exists hp;split;[apply Final;[discriminate|exact Result]|right;right;reflexivity]]|].
split;[apply(asm_transfer last t saved rest 0 _ _ hi XL);[rewrite Exit;reflexivity|]|].
{ intros _ r Rt;pose proof(Final(strlit "result")hp ltac:(discriminate)Result)as Ht;unfold has_word in Rt,Ht;rewrite Ht in Rt;injection Rt as <-;exact Result. }
split;[exact(ToT _ _ _(w2n_lt _)PT)|split;[exact(ToR _ _ _ _ _(w2n_lt _)C RT)|]].
intros L _ Ab RA;destruct(CT L(CE L Ab)(RAE L RA))as(C1 & R1);rewrite LinkE in R1;cbn[theWord]in R1.
exact(conj(CL _ _ _ C1)(RL _ _ _ C R1)).
- destruct(branch_state_extras entry last hp fp sp top child db arr end_db n lo hi
slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix Hi End AsmE NZ HiE Arm)
as(parent & frames & mode & P & Mode' & A & C & New & Active & S & Database & Cases & XB).
destruct(branch_state_paths entry last hp fp sp top child lo hi slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Hi PathsE RecPE Arm)as(PT & CB & RF).
pose proof(ToT _ _ _ HpL PT)as PT'.
pose proof(ToR _ _ _ _ _ HpL C(proj1(RF parent frames P C)))as RT'.
assert(CT':forall L,L<=w2n hp ->path_cells_above s L live kinds ->record_above s top(BranchFrame slot::rest)L ->
path_cells_above t L live kinds /\record_above t parent frames L).
{ intros L _ Ab RA;exact(conj(CL _ _ _(CB L(CE L Ab)))(RL _ _ _ C(proj2(RF parent frames P C)L(RAE L RA)))). }
exists hp,parent,frames,mode,kinds,live.
split;[reflexivity|split;[rewrite Exit;exact A|split;[exact Order|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Prefix|]]].
destruct Cases as[(-> & node & Node & In)|(-> & j & Frames & Slot)].
+ split;[left;split;[reflexivity|exists node;split;[apply Final;[discriminate|exact Node]|exact In]]|].
split;[apply(asm_transfer last t parent frames 0 _ _ hi XB);[rewrite Exit;reflexivity|]|exact(conj PT'(conj RT' CT'))].
intros _ r Rt;pose proof(Final(strlit "result")node ltac:(discriminate)Node)as Ht;unfold has_word in Rt,Ht;rewrite Ht in Rt;injection Rt as <-;exact Node.
+ split;[right;split;[reflexivity|exists(BranchFrame j),rest;split;[exact Frames|apply Final;[discriminate|exact Slot]]]|].
split;[apply(asm_transfer last t parent frames 2 _ _ hi XB);[rewrite Exit;reflexivity|intro E;discriminate E]|exact(conj PT'(conj RT' CT'))].
Qed.
End Qdcw.

Module Qdcx.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qax Qae Qat QZ QaAC Qa9K Qb0j QaBw Qdj QaAe Qnt Qa6 QhA QbuI Qqx QaNI Qbe6 QZj Qa34 QcMO.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma descriptor_field_write {F}(s t:state 64 F) q writes arr program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 24 old=panSem.Word arr) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros Fits Arr Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Arr|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma length_field_write {F}(s t:state 64 F) q writes len program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 56 old=panSem.Word len) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma key_field_write64 {F}(s t:state 64 F) q writes len program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 64 old=panSem.Word len) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 64)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma key_field_write72 {F}(s t:state 64 F) q writes len program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 72 old=panSem.Word len) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 72)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Theorem returned_witness_extension_record_keys {F}(s t:state 64 F) hp fp sp arr ptr len path plen flag lo hi out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->w2n arr+32<=w2n hp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]) ->
bounded_descriptors s arr 2 lo hi ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\record_descriptor_array t q arr 2 lo hi /\
memory t(q+n2w 8)%w=panSem.Word(n2w 1) /\memory t(q+n2w 56)%w=panSem.Word len /\
memory t(q+n2w 64)%w=panSem.Word path /\memory t(q+n2w 72)%w=panSem.Word plen.
Proof.
intros C Ptr O Arr Space P N Cn Rows Run.
pose proof(extension_record_heap s t hp fp sp arr ptr len path plen flag out C Ptr O Arr P N Cn Run)as Keep.
apply after_mpt_guard in Run;[|exact C].
assert(Ready:forall (z u:state 64 F) q,
let entry:=set_var (strlit "rec")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->
evaluate(frame_init(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\
(memory u(q+n2w 24)%w=panSem.Word arr /\memory u(q+n2w 8)%w=panSem.Word(n2w 1) /\memory u(q+n2w 56)%w=panSem.Word len /\
memory u(q+n2w 64)%w=panSem.Word path /\memory u(q+n2w 72)%w=panSem.Word plen) /\
forall a,outside_allocation q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:has_word entry(strlit "rec")q /\has_word entry(strlit "arr")arr /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len /\
FLOOKUP(locals entry)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]))
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as (Q & A & Ps & Ns & Word).
destruct(initialized_extension_record entry u q arr ptr len path plen flag out Q A Ps Ns Word Fit Tail)
as(Val & _ & Tag & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(descriptor_field_write entry u q (extension_writes arr ptr len path plen) arr _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail).
- split;[exact Tag|].
split;[exact(length_field_write entry u q (extension_writes arr ptr len path plen) len _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail)|].
split;[exact(key_field_write64 entry u q (extension_writes arr ptr len path plen) path _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail)|].
exact(key_field_write72 entry u q (extension_writes arr ptr len path plen) plen _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail). }
destruct(scratch_record_footprint (strlit "rec") s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & (Field & Tag & Len56 & K64 & K72) & _).
exists q;split;[exact Val|split;[split|rewrite Mem;exact(conj Tag(conj Len56(conj K64 K72)))]].
- rewrite Mem;exact Field.
- exact(older_heap_keeps_descriptors s t arr 2 hp lo hi Keep Space Rows).
Qed.
End Qdcx.

Module QbUW.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Import QafA QaeS QagU Qs8 Qtp Qap QY Qci Qgu Qa1 QaZ Qae.
Import QaiG Q5J QcR QaM.
Import QaY0 QaB5 Qauf QaAI Qadp QaEg Qig Qj0 QFt Qs4 QbU Qax Qad Qazr QlE QaB QlJ QazJ Qeh QeR Qas9 QazK.
Import Parameters.
Import Qbjc Qa2Q Qa2S Qbrm QaB5 QaYZ QaLR QaEg QaAI Qauf QFt Qadp Qj0 Qeh Qax Qkm QauL Qs4 QbU Qazr QaMo QmI QlJ QaL QeR.
Import alignment.
Import QaLR QaEg QaCB Qavs.
Import QazK.
Import QaK9 Qmo.
Import Qbrl Qa2P Qbow QaB5 Qax Qbl3 QgP.
Import QaLQ Qbjb QaN QhL.
Import Qa2R QaAI Qazr QeR.
Import Qbrk Qa2N Qa2O QaNN QtF QaGF QkZ QaW ProtectedGlobal.
Import QaNO QaEe.
Import Qatc QeB QacM Qanf Qud QQr QOK QIk QHf QvE QQ4 Qh9.
Import QgB Qkm Qa2U Qa0m QlJ Qj0 Qeh.
Import Qa2T QdQ Qg7.
Import Qbx.
Import QaMo QaB QOz.
Import Qa0l Qig QauL QaL QkM QpJ Qln QaG QazJ QhJ.
Import QaVk Qauf QaNM Qa1y Qadp QlE QFt Qs4 Qad QbU QajP.
Import Qdk.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbq Qbm QyD QxZ Qud Qae.
Import QaZ QnC Qba Qhc Qzv Qvf Qzu.
Import QzJ QwN Qme Ql0 QcR QgJ.
Import QAF QaP Qan.
Import Qx3 QmB QxL QhA.
Import QAX QBa QA9 QbU QaG QeE QdD QpJ QZ QvX.
Import QiA Qix QAW QA8 Qln QBw Qit Qax QeR QaB QaM QAk QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.
Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.

Import Qaxn QapT QkM Qazr.
Import Qj6 Qj0 Qas9.
Import QaLQ QaM8 QaKp Qau.
Import QaNM QaNN QaCB Qavs QFt QIk.
Import QaNO QacM QeB Qatc Qs4 QaG QlE QaEe QbU QajP Qad.
Import panSem.
Import asm.
Import QaUq Qa0l QlR Qbx QbP.
Import Qadp QlE Qavs QayS QFt Qad Qax QbU QkM QmL QavQ QtF.
Import Qbg5 QaY0 QaYZ QaLR Qa2P Qa2Q Qa2R Qa2S Qa1y Qa2N QaK9 QaEg QaMo Qa2T Qa2U Qa0m QaAI QaLQ QaNM QaM8 QaVk Qa2O Qbrt Qauf QbuV QarZ Qawe.
Import QeB Qs4 QaG QpJ.
Import QT Qaj Qft Qdw Qba QfW Qkl QaC QaI.
Import QfY Qae Qat QN Qa6 Qdt.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Import QaM QapS Q6p QapR Q8Y.
Import QUa.
Import QaqK Qaqt Qagv.
Import Qaof.
Import Qah0 Qabn.
Import QaiA.
Import QasD Qasj Qasi.
Import Qask.
Import QkU Qld Qaiz.
Import Qmh.
Import Qmr QaRr QaRs.
Import QaTq Qmi Qmk Qmm.
Import QaXv.
Import QaUg QaYP QaYQ.
Import QaYR QayS.
Import QeR QazJ QhA QaUh Qas9 QauL Qj0 QgJ Qeh QlJ.
Import QavP Ql4 Qlz QaVc.
Import QmL QavQ Qa9Q Qa0b QaMi.
Import QaMZ Qa3T Qbc3 Qk5.
Import QpJ QblR QblS QaB1 QapT Qauc Qaxn.
Import QaKp QaCB Qavs QaN Qhn QdS.
Import QgP QiU QkZ Qmo QazK Qkm QkT Qig QbP.
Import QEN QJZ.
Import QkM.
Import QhJ QaT Qes QaA.
Import Qatc QaEe.
Import QacM QeB Qs4 QaG QlE Qa1t QaM8 Qa0g QdD QbU QajP Qad QIk.
Import Base.
Import QlR Qci QaV Qa78.
Import Qatc QaGF Qanf QaNO QaNN.
Import Qbjk QaDJ QbbE QaOG QacM QbBB QbFI Qaof QuZ.
Import QbBG QbFK QEB QOB.
Import Qbhb Q13.
Import QayQ Qnt QpE.
Import QbKi QbFe Qa9K QgO QaAC.
Import QaI0 Qa7V QaER Qa6 Qaj7 QaBw QbiR QaxJ QaAe Qaj Qqx QbuI QaC QaI.
Import QbOV QbOW QbKm Qa34 Qa90 QaSz QN Qcy Qac QLF Qau.
Import QbKn Qbx5 QbKo QaCw Qat.
Import Qa91 Qax8 QaV6 QaM Qba QaNI QbQ.
Import Qaid Qcs QaEc Q2T QZv QeR Qa2W QaWl QgB QaZ QaB QiU QaBX QaT.
Import QbiS QbOT Qawb QaG Q2V QkM QpJ QaFs Qbfe QeB.
Import QbKk Qlf QbBI QbKj QaFq Qbdf Qa9Z QaFt Qax Qae QT QU QQ Qs4 Qah QbOY.

Import Qatd QbFL Qln Qawe QaN Qad QZ.
Import QbOU QbKl QbFM Qbro Qbx6 QbFN QbBH QarZ QbUI QaNQ QamJ Qu6.
Import Qbmh QHf QOK.
Open Scope N_scope.
Import QbKl QaI0 Qa7V QaER Qa6 QaBX Qaj7 QaBw Q2T QaWl Qa34 QaEc QeR QZv Qax8 Qax Qae QbiR QaxJ QaAe QarZ Qbfe QaFs QaG Qs4 Qln QaFt Qa90 Qad QZ QT QQ QN QU QaB QaZ Qaj QaNI Qqx QbuI Qba QaC QaI QbQ Qawe.
Import Qa0q QciV Qa96 QIk Qcvr Qdcx Qa97 Qb0j QOK Qud QQr Qbho QcMM.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->trie_blocks hp live kinds ->trie_blocks upper live kinds.
Proof.
intros Grow [Fit Sep];split;[intros n In;exact(N.le_trans _ _ _ (Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends (hp base:word 64) kinds live kind:
trie_blocks(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\extended_kind kinds base kind node=kinds node.
Proof.
intros(Fit & _) Grow n In;split;[left;exact In|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn [trie_block_bytes]in Fit;lia.
Qed.
Local Example witness_list_binding_shape:list_site=witness_list_binding.
Proof. reflexivity. Qed.
Local Example list_slices_lookup:
FLOOKUP guest_table(strlit "rlp_list_to_slices")=
Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma list_slice_call_args(data rem:word 64):
lookup_code guest_table(strlit "rlp_list_to_slices")[ValWord data;ValWord rem]=
Some(function_body guestFn_rlp_list_to_slices,
(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord rem),Comb[One;One])).
Proof.
unfold lookup_code;rewrite list_slices_lookup.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.
Local Lemma step_same_frame_sp (m:word_heap) q f g:
frame_fields m q f ->frame_fields m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn [frame_fields];try reflexivity.
- intros A (_ & B & _);rewrite A in B;discriminate B.
- intros (_ & A & _) B;rewrite A in B;discriminate B.
- intros (I & _ & A) (J & _ & B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by
(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.
Theorem decoded_step_record_paths {F}(s t:state 64 F)
(hp fp sp input size:word 64) lo hi kinds live out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
witness_forest s hp lo hi kinds live ->decoded_extras s live kinds ->separated_graph_paths s(w2n hp)live kinds ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
exists next ks more,heap_ptr_at t next /\w2n hp<=w2n next /\
witness_forest t next lo hi ks more /\
(forall n,live n ->more n /\ks n=kinds n) /\
witness_nodes_added_above(w2n hp)live more /\
witness_step_fields t next lo hi ks more out /\decoded_extras t more ks /\separated_graph_paths t(w2n next)more ks /\
(forall L,L<=w2n hp ->path_cells_above s L live kinds ->path_cells_above t L more ks) /\
(forall q,out=built_record q ->frame_fields(memory t)q ExtensionFrame ->exists key len,
memory t(q+n2w 64)%w=panSem.Word key /\memory t(q+n2w 72)%w=panSem.Word len /\
(len=n2w 0 \/nibble_slice t key len(w2n next)) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell more ks) /\
(forall a,nibble_cells key(w2n len)a ->w2n hp<=w2n a)).
Proof.
intros M Arena Order P N Low High Upper (Layout & Graph & Values) Extras Paths Run.
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & BeR & _).
pose proof(decode_step_old_heap s t hp fp sp input size out M Arena Order P N Run)as Keep.
pose proof(decoded_extras_old s t hp live kinds Layout Extras Keep)as OldX.
pose proof Order as(HBase & HCap & _ & _ & _ & HAl & _).
assert(Below:forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n hp)by exact(proj1 Layout).
pose proof(preserve_older_witness_graph _ _ hp _ _ Layout Graph Keep)as Structure.
pose proof(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Keep)as Payload.
destruct(decoded_step_rows_be s t hp fp sp input size lo hi out M Arena Order
P N Low High Upper Run)
as[(Empty & End)|(count & entry & final & Map & Pointers & ArenaOrder & Size & Arr & Rows & Pe & Ne & BeE & Mem & G & Case)].
{ exists hp,kinds,live;split;[exact(proj1 End)|split;[lia|]].
split;[exact(conj Layout(conj Structure Payload))|split;[intros q Q;auto|]].
split;[intros q Q;now left|].
split;[left;exists(n2w 0);split;[exact Empty|left;reflexivity]|split;[exact OldX|]].
split;[intros q Q Pb;exact(old_paths_survive s t hp hp live kinds live kinds Paths Layout HAl(N.le_refl _)DomR BeR Keep(fun n I=>or_introl I)(fun n I=>eq_refl)q Q Pb)|].
split;[intros Lb _ Ab q Q Pb kx lx Kx Lq ax Ax;exact(old_cells_survive s t hp Lb live kinds kinds Ab Layout Keep(fun _ _=>eq_refl)q Q Pb kx lx Kx Lq ax Ax)|].
intros q0 Hq _;rewrite Empty in Hq;unfold built_record in Hq;discriminate Hq. }
destruct Case as[(-> & Pair)|(-> & Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=heap_next hp(n2w 32))in *.
destruct(pair_prefix_paths entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)
as(arm & end_arm & base & path & plen & flag & MappedArm & PtrArm & OrderArm & GrowArm &
OldCells & A & Ps & Ns & Compact & GArm & MArm & Arm & PathEq & PathFit & PathNib & BeArm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(older_heap_keeps_descriptors entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(pair_arms arm end_arm out Arm)as[Leaf|Extension].
+ destruct(decoded_leaf_keys arm end_arm base fp sp hp path plen flag input size lo hi out
MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia) Compact Ps Ns Leaf)
as(ptr & len & Answer & Value & Length & L & H & Tag & Cache16 & K32 & K40 & LeafOld & LeafDom & LeafBe).
destruct(decode_leaf_node arm end_arm base fp sp path plen flag input size out MappedArm
PtrArm OrderArm Compact Ps Ns Leaf)as(_ & Room & Next & ONext & _).
set(next:=heap_next base(n2w 64))in *.
set(ks:=extended_kind kinds base leaf_block).
set(more:=fun n=>live n \/n=base).
pose proof(publish_witness_graph_node (memory t)(memory t)base(w2n next)lo hi kinds live leaf_block
(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)Room Structure Payload (fun _ _=>eq_refl)
ltac:(rewrite Mem,MArm;exact Tag) Logic.I
(fresh_witness_leaf_value (memory t)base lo hi ptr len
ltac:(rewrite Mem,MArm;exact Value)ltac:(rewrite Mem,MArm;exact Length)L H))
as(New & NewGraph & NewValue).
exists next,ks,more;split;[unfold heap_ptr_at;rewrite G,GArm;exact(proj1 Next)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q [Q| ->];[now left|right;lia]|].
split;[left;exists base;split;[exact Answer|right;right;reflexivity]|].
pose proof OrderArm as(BLo & _ & _ & _ & _ & BAl & _);pose proof ONext as(_ & NHi & _).
split.
2:{ split;[|split;[|intros q0 Hq _;rewrite Answer in Hq;unfold built_record in Hq;discriminate Hq]].
2:{ intros Lb LeL Ab q [Q| ->] Pb kx lx Kx Lq ax Ax.
- refine(old_cells_survive s t hp Lb live kinds(extended_kind kinds base leaf_block)Ab Layout Keep _ q Q Pb kx lx Kx Lq ax Ax).
intros r R;unfold extended_kind;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(trie_minimum_block(kinds base));lia|reflexivity].
- rewrite Mem,MArm,K32 in Kx;injection Kx as <-;rewrite Mem,MArm,K40 in Lq;injection Lq as <-.
pose proof HAl as HA8;apply aligned_w2n in HA8;change(w2n hp mod 8=0)in HA8.
assert(Fit:w2n hp<=w2n path /\w2n path+w2n plen<dimword 64)by(pose proof(w2n_lt base);subst path;lia).
pose proof(nibble_cells_floor path plen(w2n hp)ax HA8(proj1 Fit)(proj2 Fit)Ax);lia. }
pose proof OrderArm as(_ & _ & _ & _ & _ & BAl2 & _).
assert(MemT:forall a,memory t a=memory end_arm a)by(intro a;rewrite Mem,MArm;reflexivity).
intros q [Q| ->] Pb.
-- apply(old_paths_survive s t hp next live kinds(fun n=>live n \/n=base)(extended_kind kinds base leaf_block) Paths Layout HAl ltac:(lia) DomR BeR Keep);
[intros r [R| ->];[now left|right;lia]|intros r R;try unfold ks;try unfold more;unfold extended_kind;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(trie_minimum_block(kinds base));lia|reflexivity]|exact Q|exact Pb].
-- exists path,plen;split;[rewrite MemT;exact K32|split;[rewrite MemT;exact K40|split]].
++ right;split;[subst path;lia|].
apply(nibble_prefix_frame arm t path(w2n plen)base);
[rewrite DomR,(proj2 M),(proj2 MappedArm);reflexivity|rewrite BeR,BeArm,BeE;reflexivity|
intros a A0;rewrite MemT;exact(LeafOld a A0)|subst path;lia|exact BAl2|pose proof(w2n_lt plen);lia|pose proof(w2n_lt base);subst path;lia|exact PathNib].
++ subst path;apply(new_path_disjoint list_end plen base live kinds _ _ hp);[lia|lia|exact Layout|exact HAl|intros r [R| ->];[now left|now right]|].
intros r R;try unfold ks;try unfold more;unfold extended_kind;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(trie_minimum_block(kinds base));lia|reflexivity]. }
apply(decoded_extras_extend t live kinds base leaf_block OldX).
* intro Lb;pose proof(Below base Lb);pose proof(trie_minimum_block(kinds base));lia.
* exact BAl.
* apply fresh_cache_domain;[exact BLo|lia|exact BAl].
* rewrite Mem,MArm,Cache16;cbn[theWord];change heapEnd with 33806089704;change scratchStart with 2952790016 in HCap;lia.
* exact Logic.I.
+ destruct(returned_witness_extension_record arm end_arm base fp sp hp input size path plen
(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)
as(record & Answer & Record & _).
destruct(extension_record_owner arm end_arm base fp sp(n2w 0)[]hp input size path plen
(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm eq_refl Logic.I A Ps Ns Compact Extension)
as((fresh & Ret & _ & _ & _ & End & _ & Fields & _) & _).
rewrite Answer in Ret;unfold built_record in Ret;injection Ret as Match;subst fresh.
exists base,kinds,live.
split;[unfold heap_ptr_at;rewrite G,GArm;exact(proj1 End)|split;[lia|]].
split;[exact(conj(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)(conj Structure Payload))|
split;[intros q Q;auto|]].
split;[intros q Q;now left|].
split;[|split;[exact OldX|split;[intros q Q Pb;exact(old_paths_survive s t hp base live kinds live kinds Paths Layout HAl ltac:(lia) DomR BeR Keep(fun n I=>or_introl I)(fun n I=>eq_refl)q Q Pb)|
split;[intros Lb _ Ab q Q Pb kx lx Kx Lq ax Ax;exact(old_cells_survive s t hp Lb live kinds kinds Ab Layout Keep(fun _ _=>eq_refl)q Q Pb kx lx Kx Lq ax Ax)|]]]].
2:{ intros q0 Hq _.
destruct(returned_witness_extension_record_keys arm end_arm base fp sp hp input size path plen(ValWord flag)lo hi out
(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)as(q1 & A1 & _ & _ & _ & K64 & K72).
rewrite Hq in A1;unfold built_record in A1;injection A1 as E;rewrite <-E in K64,K72.
pose proof(extension_record_heap arm end_arm base fp sp hp input size path plen(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm A Ps Ns Compact Extension)as ArmOld.
pose proof OrderArm as(_ & _ & _ & _ & _ & BAl2 & _).
exists path,plen;split;[rewrite Mem,MArm;exact K64|split;[rewrite Mem,MArm;exact K72|split]].
- right;split;[subst path;lia|].
apply(nibble_prefix_frame arm t path(w2n plen)base);
[rewrite DomR,(proj2 M),(proj2 MappedArm);reflexivity|rewrite BeR,BeArm,BeE;reflexivity|
intros a A0;rewrite Mem,MArm;exact(ArmOld a A0)|subst path;lia|exact BAl2|pose proof(w2n_lt plen);lia|pose proof(w2n_lt base);subst path;lia|exact PathNib].
- split;[subst path;apply(new_path_disjoint list_end plen base live kinds live kinds hp);[lia|lia|exact Layout|exact HAl|intros r R;now left|intros r R;reflexivity]|].
intros a A0;pose proof HAl as HA8;apply aligned_w2n in HA8;change(w2n hp mod 8=0)in HA8.
assert(Fit:w2n hp<=w2n path /\w2n path+w2n plen<dimword 64)by(pose proof(w2n_lt base);subst path;lia).
exact(nibble_cells_floor path plen(w2n hp)a HA8(proj1 Fit)(proj2 Fit)A0). }
right;exists ExtensionFrame,record,hp;split;[exact Answer|split;[now left|split;[exact Available|]]].
split.
* unfold record_descriptor_array,bounded_descriptors,descriptor in *;rewrite Mem,MArm;exact Record.
* split;[exact Logic.I|split;[rewrite Mem,MArm;exact Fields|]].
intros q Q;left;exact(proj1 Layout q Q).
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=heap_next hp(n2w 272))in *.
change(w2n hp+272<=w2n base)in Size.
destruct(returned_witness_branch_fields entry final base fp sp hp input size lo hi out
Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record & Answer & Record & Link & Tag & Zeros).
destruct(decode_branch_node entry final base fp sp(n2w 0)[]hp input size out Map Pointers
ArenaOrder eq_refl Logic.I Arr Pe Ne Branch)as((fresh & Ret & _ & _ & _ & End & ONext & Fields & _) & _).
rewrite Answer in Ret;unfold built_record in Ret;injection Ret as Match;subst fresh.
set(next:=heap_next base(n2w 176))in *.
assert(Room:w2n base+176<=w2n next).
{ pose proof(proj1(proj2 ArenaOrder))as B;change(w2n base<=2952790016)in B.
exact(proj1(rounded_heap_interval base 176 ltac:(change(w2n base+176+7<18446744073709551616);lia))). }
assert(NextEdges:stored_edges(fun n=>live n \/n=base)branch_block(memory t)base).
{ intros j J;left;unfold slot_at,slot_address.
rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;reflexivity. }
assert(Zero:memory t(base+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Mem;exact(Zeros 21 ltac:(lia)). }
pose proof(publish_witness_graph_node (memory t)(memory t)base(w2n next)lo hi kinds live branch_block
(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)Room Structure Payload(fun _ _=>eq_refl)
ltac:(rewrite Mem;exact Tag)NextEdges(fresh_witness_branch_value _ _ _ _ Zero))
as(New & NewGraph & NewValue).
exists next,(extended_kind kinds base branch_block),(fun n=>live n \/n=base).
split;[unfold heap_ptr_at;rewrite G;exact(proj1 End)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q [Q| ->];[now left|right;lia]|].
split.
2: { pose proof ONext as(_ & NHi & _).
assert(BAl:aligned 3 base)by(unfold base,heap_next;apply aligned_align).
assert(Bnz:base<>n2w 0)by(intro Z;rewrite Z in Size;change(w2n(n2w 0:word 64))with 0 in Size;lia).
split.
2:{ split;[|split;[|intros q0 Hq Ff;rewrite Answer in Hq;unfold built_record in Hq;injection Hq as E;subst q0;
exact(match step_same_frame_sp(memory t)record ExtensionFrame(BranchFrame 0)Ff ltac:(rewrite Mem;exact Fields)with eq_refl=>Logic.I end)]].
2:{ intros Lb _ Ab q [Q| ->] Pb kx lx Kx Lq ax Ax.
- refine(old_cells_survive s t hp Lb live kinds(extended_kind kinds base branch_block)Ab Layout Keep _ q Q Pb kx lx Kx Lq ax Ax).
intros r R;unfold extended_kind;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(trie_minimum_block(kinds base));lia|reflexivity].
- exfalso;unfold extended_kind in Pb;destruct(decide(base=base))as[_|Nb];[destruct Pb as[E|E];discriminate E|exact(Nb eq_refl)]. }
intros q [Q| ->] Pb.
- apply(old_paths_survive s t hp next live kinds(fun n=>live n \/n=base)(extended_kind kinds base branch_block) Paths Layout HAl ltac:(lia) DomR BeR Keep);
[intros r [R| ->];[now left|right;lia]|intros r R;try unfold ks;try unfold more;unfold extended_kind;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(trie_minimum_block(kinds base));lia|reflexivity]|exact Q|exact Pb].
- exfalso;unfold extended_kind in Pb;destruct(decide(base=base))as[_|Nb];[destruct Pb as[E|E];discriminate E|exact(Nb eq_refl)]. }
apply(decoded_extras_extend t live kinds base branch_block OldX).
* intro Lb;pose proof(Below base Lb);pose proof(trie_minimum_block(kinds base));lia.
* exact BAl.
* apply fresh_cache_domain;[lia|lia|exact BAl].
* rewrite Mem;replace 16 with(8*2)by lia;rewrite Zeros by lia;cbn[theWord];change heapEnd with 33806089704;cbn;lia.
* intros j J;unfold slot_at,slot_address;rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;cbn[theWord];intro E;apply Bnz;symmetry;exact E. }
right;exists(BranchFrame 0),record,hp;split;[exact Answer|split;[now right|]].
split;[change(w2n hp+272<=w2n next);lia|].
split.
+ unfold record_descriptor_array,bounded_descriptors,descriptor in *;rewrite Mem;exact Record.
+ split.
* exists base;split;[right;reflexivity|split;[unfold extended_kind;destruct(decide _);congruence|rewrite Mem;exact Link]].
* split;[rewrite Mem;exact Fields|].
intros q [Q| ->].
-- left;rewrite(proj2(fresh_kind_extends hp base kinds live branch_block Layout ltac:(lia)q Q)).
exact(proj1 Layout q Q).
-- right;change(w2n hp+272<=w2n base);exact Size.
Qed.
Import asm.
Local Lemma decode_arm_shape:
decode_arm=DecCall(strlit "d") (Comb [One;One]) (strlit "_decode_step")
[Var Local(strlit "db");Var Local(strlit "cur_p");Var Local(strlit "cur_n")] decode_tail.
Proof. reflexivity. Qed.
Local Lemma decoder_step_lookup:
FLOOKUP guest_table(strlit "_decode_step")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__decode_step,Comb [One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma step_same_frame (m:word_heap) q f g:
frame_fields m q f ->frame_fields m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn [frame_fields];try reflexivity.
- intros A (_ & B & _);rewrite A in B;discriminate B.
- intros (_ & A & _) B;rewrite A in B;discriminate B.
- intros (I & _ & A) (J & _ & B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by
(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.
Local Lemma install_preserves_word {F}(s t:state 64 F) q top frame name w:
name<>top_key ->name<>strlit "slot" ->name<>empty_mode ->
FLOOKUP(locals s)(strlit "d")=Some(built_record q) ->
frame_fields(memory s)q frame ->w2n q+88<=dimword 64 ->
has_word s top_key top ->has_word s name w ->
evaluate(install_witness,s)=(None,t) ->has_word t name w.
Proof.
intros Top Slot Mode D Fields Fit T0 W Run.
destruct(seq_done _ _ _ _ Run)as(u & Link & More).
destruct(seq_done _ _ _ _ More)as(v & PutTop & More').
destruct(seq_done _ _ _ _ More')as(z & Select & PutMode).
destruct(store_keeps_bindings _ _ _ _ Link)as(L & _).
destruct(assignment_state _ _ _ _ PutTop)as(value & Value & ->).
cbn [eval] in Value;rewrite L,D in Value;injection Value as <-.
set(entry:=set_var top_key(ValWord q)u)in *.
assert(T:has_word entry top_key q)by apply bind_same.
assert(M:forall a,a<>q ->memory entry a=memory s a).
{ intros a Other.
unfold entry;cbn [set_var set_locals memory].
assert(Addr:eval s (Op asm.Add [pushed_pointer;panLang.Const(n2w 0)])=Some(ValWord q)).
{ cbn [pushed_pointer eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(stored_word s u _ (Var Local top_key) q top Addr T0 Link))a Other). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
assert(Fields':frame_fields(memory entry)q frame).
{ destruct frame;cbn [frame_fields]in *;rewrite ?M by(apply Away;lia);exact Fields. }
rewrite(select_slot entry z q frame T Fields' Select)in PutMode.
destruct(assignment_state _ _ _ _ PutMode)as(value & _ & ->).
apply(bind_other _ empty_mode value name w ltac:(congruence)).
apply(bind_other _ (strlit "slot") (ValWord(first_slot frame)) name w ltac:(congruence)).
unfold entry;apply(bind_other _ top_key (ValWord q) name w ltac:(congruence)).
unfold has_word in *;rewrite L;exact W.
Qed.
Theorem decode_iteration_records {F}(s t:state 64 F)
(hp fp sp db originals top input size:word 64)n lo hi frames kinds live:
witness_configuration s hp fp sp top frames 1 ->
owned_witness_database s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays (memory s) top frames kinds live ->
witness_forest s hp lo hi kinds live ->decoded_extras s live kinds ->separated_graph_paths s(w2n hp)live kinds ->record_paths s top frames(w2n hp)live kinds ->
has_word s(strlit "db")db ->
has_word s(strlit "cur_p")input ->has_word s(strlit "cur_n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next scratch top' frames' mode ks more,
w2n hp<=w2n next /\witness_configuration t next fp scratch top' frames' mode /\
owned_witness_database t db originals n lo hi /\
active_witness_records t next lo hi ks more top' frames' /\
separated_record_arrays (memory t) top' frames' ks more /\
witness_forest t next lo hi ks more /\
witness_nodes_added_above(w2n hp)live more /\old_heap_words s t hp /\
(forall n0,live n0 ->ks n0=kinds n0) /\
(forall k w,k<>top_key ->k<>empty_mode ->k<>strlit "result" ->k<>strlit "slot" ->
has_word s k w ->has_word t k w) /\
((mode=0 /\exists child,has_word t(strlit "result")child /\live_child more child) \/
(mode=2 /\exists f,frames'=f::frames /\
(f=ExtensionFrame \/f=BranchFrame 0) /\has_word t(strlit "slot")(first_slot f))) /\decoded_extras t more ks /\separated_graph_paths t(w2n next)more ks /\
record_paths t top' frames'(w2n next)more ks /\
(forall L,L<=w2n hp ->path_cells_above s L live kinds ->record_above s top frames L ->
path_cells_above t L more ks /\record_above t top' frames' L).
Proof.
intros (M & Ptrs & Order & Top & Mode & Chain & Owners & _) Owned Size Rows Separated Forest Extras Paths RecP
Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(enter_decode s Mode),decode_arm_shape in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & u & Args & L & Call & Tail & Exit).
rewrite(proj1 M)in L.
destruct(decode_step_call _ _ _ _ (dec_clock s) z hp fp sp top frames val L M Ptrs Order Chain Owners Call)
as(next & Grow & Post).
cbn [extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as <-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock s))in Call.
assert(P:has_word callee(strlit "p")input).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:has_word callee(strlit "n")size).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(KeepOld:forall a,w2n a+8<=w2n hp ->memory z a=memory s a)
by(exact(decode_step_old_heap callee z hp fp sp input size val M Ptrs Order P N Call)).
destruct(decoded_step_record_paths callee z hp fp sp input size lo hi kinds live val
M Ptrs Order P N Low High Cap Forest Extras Paths Call)
as(forest_heap & ks & more & Heap & _ & (Blocks & Graph & Values) & Extends & NewAbove & Fields & ExtZ & PathZ & CellZ & RecZ).
destruct(decode_iteration_slice s t hp fp sp top frames M Ptrs Order Top Mode Chain Owners Whole)
as(ScratchKeep & _).
assert(KeepRecords:forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a).
{ intros a A;apply ScratchKeep.
pose proof(active_record_observations_in_scratch top frames (memory s)(w2n sp)scratchEnd a
Chain ltac:(vm_compute;discriminate) A);lia. }
assert(Map:mapped t)by exact(mapped_preserved _ _ _ _ Whole M).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
pose proof Order as(_ & _ & _ & _ & _ & HAl & _).
assert(RecOld:(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->record_paths t top frames(w2n next)more ks).
{ intros Old;apply(record_paths_survive s t hp next(w2n sp)top frames live kinds more ks Chain RecP HAl Grow Dom Endian Old NewAbove(fun n0 H=>proj2(Extends n0 H)));
intros a A _ _ _;exact(ScratchKeep a A). }
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)
by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(EntryWord:forall k w,k<>strlit "d" ->has_word s k w ->has_word entry k w).
{ intros k w Diff W;unfold entry;apply bind_other;[congruence|exact W]. }
assert(T:has_word entry top_key top)by exact(EntryWord top_key top ltac:(discriminate) Top).
assert(Leave:forall k w,k<>strlit "d" ->has_word u k w ->has_word t k w).
{ intros k w Diff W;rewrite Exit;apply leave_word;[congruence|exact W]. }
match goal with |- ?goal => assert(Finish:forall scratch new_top new_frames mode,
arena_pointers t next fp scratch ->ordered_arenas next fp scratch ->
heap_ptr_at z next ->
witness_chain(memory t)(w2n scratch)scratchEnd new_top new_frames ->
branch_owners(memory t)new_top new_frames(w2n next) ->
has_word t top_key new_top ->has_word t empty_mode(n2w mode) ->
live_mode t next new_frames mode ->
(forall a,w2n a+8<=w2n next ->memory t a=memory z a) ->
active_witness_records t next lo hi ks more top frames /\
separated_record_arrays (memory t) top frames ks more /\
(active_witness_records t next lo hi ks more new_top new_frames ->
separated_record_arrays (memory t) new_top new_frames ks more ->
(forall k w,k<>top_key ->k<>empty_mode ->k<>strlit "result" ->k<>strlit "slot" ->
has_word s k w ->has_word t k w) ->
((mode=0 /\exists child,has_word t(strlit "result")child /\live_child more child) \/
(mode=2 /\exists f,new_frames=f::frames /\
(f=ExtensionFrame \/f=BranchFrame 0) /\has_word t(strlit "slot")(first_slot f))) ->
record_paths t new_top new_frames(w2n next)more ks ->
(forall L,L<=w2n hp ->path_cells_above s L live kinds ->record_above s top frames L ->record_above t new_top new_frames L) ->
goal)) end.
{ intros q top' frames' mode Arena Order' Pointer Chain' Owners' Top' Mode' Ready Keep.
pose proof Order' as(_ & _ & _ & _ & _ & NextAl & _).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dw & _ & Bw & _);destruct(evaluate_invariants _ _ _ _ Call)as(Dc & _ & Bc & _).
assert(DomZ:memaddrs t=memaddrs z)by(rewrite Dw,Dc;reflexivity).
assert(BeZ:be t=be z)by(rewrite Bw,Bc;reflexivity).
assert(HeapEq:forest_heap=next).
{ unfold heap_ptr_at in Heap,Pointer;rewrite Pointer in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fits;rewrite Keep by lia;exact(KeepOld a Fits). }
split;[exact(preserve_active_witness_records s t hp next lo hi kinds live ks more
top frames Rows Grow Extends Old KeepRecords)|].
split;[exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more
top frames Rows Separated NewAbove (fun n0 H=>proj2(Extends n0 H)) KeepRecords)|].
intros Active Sep Locals Choice RecT RAT.
exists next,q,top',frames',mode,ks,more;split;[exact Grow|].
split;[exact(conj Map(conj Arena(conj Order'(conj Top'(conj Mode'(conj Chain'(conj Owners' Ready)))))))|].
split.
- refine(owned_witness_database_keeps s t db originals n lo hi hp Owned (proj1 Ptrs)
_ Dom Endian _ _).
+ exists next;split;[exact(proj1 Arena)|split;[exact Grow|exact(proj1(proj2 Order'))]].
+ intros a _ Fits;exact(Old a Fits).
+ refine(descriptor_rows_stay s t originals hp n lo hi Size
(proj2(owned_witness_database_lookup s db originals n lo hi Owned)) _).
intros a _ Fits;exact(Old a Fits).
- split;[exact Active|split;[exact Sep|]].
split;[|exact(conj NewAbove(conj Old(conj (fun n0 H=>proj2(Extends n0 H))(conj Locals(conj Choice(conj(decoded_extras_old z t next more ks Blocks ExtZ Keep)
(conj(fun q Q Pb=>old_paths_survive z t next next more ks more ks PathZ Blocks NextAl(N.le_refl _)DomZ BeZ Keep(fun n I=>or_introl I)(fun n I=>eq_refl)q Q Pb)
(conj RecT(fun L Le Ab RA=>conj(fun q Q Pb kx lx Kx Lx ax Ax=>old_cells_survive z t next L more ks ks(CellZ L Le Ab)Blocks Keep(fun _ _=>eq_refl)q Q Pb kx lx Kx Lx ax Ax)(RAT L Le Ab RA))))))))))].
exact(conj Blocks(conj(preserve_older_witness_graph _ _ next _ _ Blocks Graph Keep)
(preserve_older_witness_values _ _ next lo hi _ _ Blocks Values Keep))). }
match goal with |- ?goal =>
assert(ReturnChild:forall child,val=panSem.RStruct [ValWord(n2w 0);ValWord child] ->
w2n child+32<=w2n next ->arena_pointers z next fp sp ->ordered_arenas next fp sp ->
witness_chain(memory z)(w2n sp)scratchEnd top frames ->
branch_owners(memory z)top frames(w2n next) ->goal)
end.
{ intros child Answer Fit Arena Ord Ch Own;rewrite Answer in D.
pose proof(child_decode_tail entry u child D Tail)as U.
assert(Mem:memory t=memory z)by(rewrite Exit,U;reflexivity).
assert(End:arena_pointers t next fp sp)by(rewrite Exit,U;exact Arena).
assert(Child:has_word t(strlit "result")child).
{ apply Leave;[discriminate|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) (strlit "result") child
ltac:(discriminate));apply bind_same. }
assert(Result:live_child more child).
{ destruct Fields as[(child' & Ans & In)|(f & rec & arr & Ans & _)];
rewrite Answer in Ans;[injection Ans as <-;exact In|unfold built_record in Ans;discriminate Ans]. }
assert(Top':has_word t top_key top).
{ apply Leave;[discriminate|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) top_key top ltac:(discriminate)).
apply(bind_other _ (strlit "result") (ValWord child) top_key top ltac:(discriminate));exact T. }
assert(Mode':has_word t empty_mode(n2w 0))
by(apply Leave;[discriminate|rewrite U;apply bind_same]).
destruct(Finish sp top frames 0 End Ord (proj1 Arena)
ltac:(rewrite Mem;exact Ch) ltac:(rewrite Mem;exact Own) Top' Mode'
ltac:(right;left;split;[reflexivity|exists child;auto]) (fun a _=>f_equal (fun m=>m a)Mem))
as(Active & Sep & Finish').
apply Finish';[exact Active|exact Sep| |left;split;[reflexivity|exists child;auto]|
apply RecOld;intros a A;rewrite Mem;exact(KeepOld a A)|
intros L _ _ RA;exact(record_above_keep s t(w2n sp)top frames L Chain RA(fun a A _ _ _=>ScratchKeep a A))].
intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
- rewrite Exit;unfold has_word,leave_local,res_var;cbn [set_locals locals].
unfold has_word in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
- apply Leave;[exact Diff|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) k w ltac:(congruence)).
apply(bind_other _ (strlit "result") (ValWord child) k w ltac:(congruence)).
exact(EntryWord k w Diff W). }
destruct Post as[(V & Arena & Ord & Ch & Own)|
[(child & V & Fit & Arena & Ord & Ch & Own)|(f & (q & V & NZ & Floor & Room & Arena & Ord & PhysicalFields & Ch) & Owner)]].
- apply(ReturnChild(n2w 0)V);try assumption.
change(32<=w2n next);pose proof(proj1 Ord)as Lower;change(2701131776<=w2n next)in Lower;lia.
- apply(ReturnChild child V);try assumption;lia.
- destruct Fields as[(child & Ans & _)|(frame & record & arr & Ans & Fresh & Extent & Desc & Branch & Frame & SepNew)].
{ rewrite V in Ans;unfold built_record in Ans;discriminate Ans. }
rewrite V in Ans;unfold built_record in Ans;injection Ans as Same;subst record.
pose proof(step_same_frame (memory z) q f frame PhysicalFields Frame)as FrameEq;subst frame.
destruct Owner as(record & Ans & Own & OldOwn).
rewrite V in Ans;unfold built_record in Ans;injection Ans as Same;subst record.
assert(HeapEq:forest_heap=next).
{ unfold heap_ptr_at in Heap;rewrite(proj1 Arena)in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
rewrite V in D.
pose proof(record_decode_tail entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_ & _ & _ & _ & B & _);exact B).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(install_witness_state entry u (ValWord(n2w 1)) q top (w2n fp)(w2n sp)scratchEnd
frames f D T NZ Floor Room Lim Ceiling PhysicalFields Ch Install)
as(Ch' & Top' & Mode' & Slot & G & _).
pose proof(install_branch_owners entry u (ValWord(n2w 1)) q top
(w2n sp)scratchEnd frames f (w2n next) D T NZ Room Lim Ceiling PhysicalFields Own Ch OldOwn Install)
as Own'.
destruct(install_write_address entry u (ValWord(n2w 1)) q top D T Install)as(Link & Kept).
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory t a=memory z a).
{ intros a Fits;rewrite Exit;apply Kept.
intros ->;destruct Ord as(_ & B & A & C & _);lia. }
assert(End:arena_pointers t next fp q).
{ rewrite Exit;change(arena_pointers u next fp q);unfold arena_pointers;rewrite G;exact Arena. }
assert(TopFinal:has_word t top_key q)by exact(Leave top_key q ltac:(discriminate) Top').
assert(MdFinal:has_word t empty_mode(n2w 2))by exact(Leave empty_mode (n2w 2) ltac:(discriminate) Mode').
assert(SlotFinal:has_word t(strlit "slot")(first_slot f))
by exact(Leave (strlit "slot") (first_slot f) ltac:(discriminate) Slot).
destruct(Finish q q (f::frames) 2 End Ord (proj1 Arena)
ltac:(rewrite Exit;exact Ch') ltac:(rewrite Exit;exact Own') TopFinal MdFinal
ltac:(left;split;[reflexivity|discriminate]) KeepNew)as(Old & SepOld & Finish').
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
apply Finish'.
+ change(exists a prev,w2n a+16*witness_record_rows f<=w2n next /\
record_descriptor_array t q a(witness_record_rows f)lo hi /\
witness_record_branch t ks more q f /\memory t q=panSem.Word prev /\
active_witness_records t next lo hi ks more prev frames).
exists arr,top;split;[exact Extent|].
split.
* destruct Desc as(A & B);split.
-- rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact A.
--
exact(older_heap_keeps_descriptors z t arr (witness_record_rows f)next lo hi KeepNew Extent B).
* split.
-- destruct f;[exact Logic.I|].
destruct Branch as(br & In & K & Field);exists br;split;[exact In|split;[exact K|]].
rewrite Exit;change(memory u(q+n2w 16)%w=panSem.Word br).
rewrite Kept by(apply Away;lia);exact Field.
-- split;[rewrite Exit;exact Link|exact Old].
+ exists arr,top;split.
* rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact(proj1 Desc).
* split;[rewrite Exit;exact Link|exact(conj SepNew SepOld)].
+ intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
* rewrite Exit;unfold has_word,leave_local,res_var;cbn [set_locals locals].
unfold has_word in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
* apply Leave;[exact Diff|].
exact(install_preserves_word entry u q top f k w OtherTop OtherSlot OtherMode D PhysicalFields
ltac:(pose proof(w2n_lt sp);lia) T (EntryWord k w Diff W) Install).
+ right;split;[reflexivity|exists f;exact(conj eq_refl(conj Fresh SlotFinal))].
+ assert(LinkT:memory t q=panSem.Word top)by(rewrite Exit;exact Link).
cbn[record_paths];split.
* intros ->.
destruct(RecZ q V PhysicalFields)as(key & len & K64 & K72 & Sl & Dj & _).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dw & _ & Bw & _);destruct(evaluate_invariants _ _ _ _ Call)as(Dc & _ & Bc & _).
pose proof Ord as(_ & _ & _ & _ & _ & NAl & _).
destruct(slice_survives z t next next key len more ks more ks NAl(N.le_refl _)ltac:(rewrite Dw,Dc;reflexivity)
ltac:(rewrite Bw,Bc;reflexivity)KeepNew(fun n I=>or_introl I)(fun n I=>eq_refl)Sl Dj)as(Sl' & Dj').
exists key,len;split;[|split;[|exact(conj Sl' Dj')]];rewrite Exit;cbn[leave_local set_locals memory];
rewrite Kept by(apply Away;lia);[exact K64|exact K72].
* rewrite LinkT;cbn[theWord];apply RecOld;intros a A;rewrite KeepNew by lia;exact(KeepOld a A).
+ intros L LeL Ab RA.
assert(LinkT:memory t q=panSem.Word top)by(rewrite Exit;exact Link).
cbn[record_above];split.
* intros -> kx lx Kx Lx ax Ax.
destruct(RecZ q V PhysicalFields)as(key & len & K64 & K72 & _ & _ & Up).
rewrite Exit in Kx,Lx;cbn[leave_local set_locals memory]in Kx,Lx;rewrite Kept in Kx,Lx by(apply Away;lia).
assert(E1:panSem.Word kx=panSem.Word key)by(rewrite <-Kx,<-K64;reflexivity);injection E1 as ->.
assert(E2:panSem.Word lx=panSem.Word len)by(rewrite <-Lx,<-K72;reflexivity);injection E2 as ->.
pose proof(Up ax Ax);lia.
* rewrite LinkT;cbn[theWord];exact(record_above_keep s t(w2n sp)top frames L Chain RA(fun a A _ _ _=>ScratchKeep a A)).
Qed.
End QbUW.

Module Qdcy.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QbFM Qbro Qbx6 QarZ Qa91 Qawe Qa2W QaFt QaWl QaEc Qcs Qaid QZv QeR Q2T Qax Qae Qax8 QaV6 QaBX Qad Qs4 Qln QU QaM Qba QQ QaNI QbQ QaZ.

Import Qbmh QHf QOK.
Open Scope N_scope.


Import QbFN QaWs QbUV Qcvr Qcvs Qb1n QciV Qa0q QacM QaI0 QGH Qa7V.
Import QbFM Qbro Qbx6 QarZ Qa91 Qawe Qa2W QaFt QaWl QaEc Qcs Qaid QZv QeR Q2T Qax Qae Qax8 QaV6 QaBX Qad Qs4 Qln QU QaM Qba QQ QaNI QbQ QaZ.
Import Ast.
Import Qaid Qcs Q2T QarZ Qax Qae QZv QeR Qa2W QaFt Qawe QaWl Qs4 Qln QT QU Qad QQ QgB QaZ QaB QiU QaBX QaT.
Import QbFN QbBH QaEc QaWs Qdcv Qa0q.
Import Qdcw QbUW Qa97 Qa96 QIk Qcvs.
Open Scope N_scope.
Local Opaque evaluate.
Definition witness_building_p {F}(s:state 64 F) db arr end_db n lo hi fp(L:N):Prop:=
exists hp sp top frames mode kinds live,
witness_assembly s db arr end_db n lo hi fp hp sp top frames mode kinds live /\asm_extras s top frames mode live kinds hi /\
separated_graph_paths s(w2n hp)live kinds /\record_paths s top frames(w2n hp)live kinds /\
L<=w2n hp /\path_cells_above s L live kinds /\record_above s top frames L.
Definition witness_built_p {F}(s:state 64 F)(end_db fp:word 64)lo hi(L:N):Prop:=
exists hp sp kinds live root,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
witness_forest s hp lo hi kinds live /\
witness_range_separated 0 (w2n end_db)kinds live /\
has_word s go_key(n2w 0) /\has_word s(strlit "result")root /\live_child live root /\decoded_extras s live kinds /\
separated_graph_paths s(w2n hp)live kinds /\path_cells_above s L live kinds.
Local Lemma witness_database_rows_fit {F}(s:state 64 F) db arr n lo hi end_db:
protected_witness_database s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_ & _ & _ & _ & _ & _ & _ & Fit & _);exact Fit. Qed.

Lemma record_paths_same {F}(s t:state 64 F) top frames floor live kinds:floor<dimword 64 ->
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
record_paths s top frames floor live kinds ->record_paths t top frames floor live kinds.
Proof.
intros Cap Mem D Be;revert top;induction frames as[|f rest IH];intros top RP;[exact Logic.I|].
destruct RP as(Head & RR);cbn[record_paths];rewrite Mem;split;[|exact(IH _ RR)].
intros E;destruct(Head E)as(key & len & P & L & Sl & Dj);exists key,len;split;[exact P|split;[exact L|split;[|exact Dj]]].
apply(slice_writes s t key len floor live kinds Cap D Be);[intros a Ch;exfalso;apply Ch;rewrite Mem;reflexivity|exact Sl|exact Dj].
Qed.
Theorem witness_assembly_step_p {F}(s t:state 64 F) db arr end_db n lo hi fp Lf:
witness_building_p s db arr end_db n lo hi fp Lf ->hi<=heapEnd ->sourceBase<=w2n end_db ->
evaluate(snd witness_loop,s)=(None,t) ->
witness_building_p t db arr end_db n lo hi fp Lf \/witness_built_p t end_db fp lo hi Lf.
Proof.
intros(hp & sp & top & frames & mode & kinds & live &
[M Arena Ord Top Mode Go DbWord Chain Forest Records Ranges Db DbRange End Cap Payload] & Asm & Paths & RecP & LeL & CA & RA) HiE Base Run.
pose proof Ord as(_ & _ & _ & _ & _ & HAl & _).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & BeR & _).
assert(NZ:forall q,live q ->q<>n2w 0).
{ intros q L Z;subst q;destruct(DbRange _ L)as[X|X];[pose proof(trie_minimum_block(kinds(n2w 0)));lia|
change(w2n(n2w 0:word 64))with 0 in X;change sourceBase with 2701131776 in Base;lia]. }
pose proof(record_brs_live s hp lo hi kinds live top frames Records)as BrsLive.
assert(Fresh:forall c,w2n hp<=w2n c ->~List.In c(record_brs(memory s)top frames)).
{ intros c C I;pose proof(BrsLive c I)as L;pose proof(proj1(proj1 Forest)c L);pose proof(trie_minimum_block(kinds c));lia. }
pose proof Asm as(X & RecS & DupS & ResS).
assert(Map:mapped t)by exact(mapped_preserved _ _ _ _ Run M).
assert(DbFit:w2n arr+16*n<=w2n hp)
by(pose proof(witness_database_rows_fit _ _ _ _ _ _ _ Db);lia).
assert(Owned:owned_witness_database s db arr n lo hi).
{ apply(protected_witness_database_owned _ _ _ _ _ _ _ Db).
exists hp;split;[exact(proj1 Arena)|split;[exact End|exact(proj1(proj2 Ord))]]. }
assert(KeepDb:old_heap_words s t hp ->protected_witness_database t db arr n lo hi end_db).
{ intros Kept;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Below;apply Kept;lia. }
destruct Payload as[(-> & child & Result & Live)|[(-> & p & length & P & N & Lo & Hi)|(-> & frame & rest & -> & Slot)]].
- destruct frames as[|frame rest].
+ change(top=n2w 0)in Chain;subst top.
rewrite(empty_witness_body s Mode Top)in Run.
destruct(assignment_state _ _ _ _ Run)as(value & [= <-] & ->).
right;exists hp,sp,kinds,live,child.
split;[exact Arena|split;[exact Ord|split;[exact Forest|split;[exact DbRange|split;[apply bind_same|]]]]].
split;[exact(bind_other _ go_key(ValWord(n2w 0))(strlit "result")child ltac:(discriminate)Result)|split;[exact Live|split;[exact X|split;[exact Paths|exact CA]]]].
+ destruct(resume_iteration_paths s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Ord Top Mode Result Live DbWord Go Chain Forest Records Ranges Db DbRange Cap End Asm NZ HiE Paths RecP Run)
as(next & parent & frames & mode & ks & more & Rise & P & O & T & Md & D & G & Ch & Trees &
Rs & S & Database & Sep & Choice & XT & PT & RT & CT).
left;exists next,sp,parent,frames,mode,ks,more.
split;[|assert(LeN:Lf<=w2n next)by lia;destruct(CT Lf LeL CA RA)as(CA' & RA');exact(conj XT(conj PT(conj RT(conj LeN(conj CA' RA')))))].
constructor;try assumption;try lia.
destruct Choice as[Stop|Next];[now left|right;now right].
- assert(Config:witness_configuration s hp fp sp top frames 1).
{ split;[exact M|split;[exact Arena|split;[exact Ord|split;[exact Top|split;[exact Mode|split;[exact Chain|]]]]]].
split;[exact(active_records_have_branch_owners s hp lo hi kinds live top frames Records(proj1 Forest))|].
right;right;reflexivity. }
destruct(decode_iteration_records s t hp fp sp db arr top p length n lo hi frames kinds live
Config Owned DbFit Records Ranges Forest X Paths RecP DbWord P N Lo Hi Cap Run)
as(next & scratch & parent & frames' & mode & ks & more & Rise &
(_ & Ptr & Ord' & T & Md & Ch & _ & _) & _ & Rs & S & Trees & Added & Old & Same & Locals & Choice & XT & PT & RT & CT).
destruct(decode_iteration_new s t hp fp sp db top p length lo hi frames Config DbWord P N Lo Hi Cap Run)as(New0 & New2).
destruct(decode_iteration_slice s t hp fp sp top frames M Arena Ord Top Mode Chain
(active_records_have_branch_owners s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(Above & _).
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top frames Chain(fun a A _ _ _=>Above a A))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT & BrsEq).
left;exists next,scratch,parent,frames',mode,ks,more.
split.
2:{ split;[|assert(LeN:Lf<=w2n next)by lia;destruct(CT Lf LeL CA RA)as(CA' & RA');exact(conj PT(conj RT(conj LeN(conj CA' RA'))))].
split;[exact XT|].
destruct Choice as[(-> & child & Child & _)|(-> & f & -> & Shape & _)].
- assert(parent=top)as ->.
{ destruct(decode_iteration_slice s t hp fp sp top frames M Arena Ord Top Mode Chain
(active_records_have_branch_owners s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(_ & [(_ & Tt)|(q & Tq & M2 & _)]).
- unfold has_word in T,Tt;rewrite Tt in T;injection T as <-;reflexivity.
- unfold has_word in Md,M2;rewrite Md in M2;injection M2 as M2;discriminate M2. }
assert(frames'=frames)as ->.
{ apply(witness_chain_unique(memory t)(w2n scratch)(w2n sp)scratchEnd top);[exact Ch|].
apply(witness_chain_protected frames(memory s)(memory t)(w2n sp)(w2n sp)scratchEnd top(N.le_refl _)ltac:(vm_compute;discriminate));[|exact Chain].
intros a(A & _);exact(Above a A). }
split;[exact RecT|split;[rewrite BrsEq;exact DupS|]].
intros _ r R;destruct(New0 r Md R)as[Z|Hi'];[now left|right;rewrite BrsEq;exact(Fresh r Hi')].
- destruct(New2 parent T Md)as(L56 & B16).
destruct(decode_iteration_slice s t hp fp sp top frames M Arena Ord Top Mode Chain
(active_records_have_branch_owners s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(_ & [(M0 & _)|(q & Tq & M2 & Lq & Room & _)]).
{ unfold has_word in Md,M0;rewrite Md in M0;injection M0 as M0;discriminate M0. }
assert(q=parent)as ->by(unfold has_word in T,Tq;rewrite T in Tq;injection Tq as ->;reflexivity).
split;[split;[exists length;split;[exact L56|lia]|rewrite Lq;exact RecT]|].
split;[|intro E;discriminate E].
cbn[record_brs];rewrite Lq;cbn[theWord];rewrite BrsEq.
destruct Shape as[->| ->];[exact DupS|].
pose proof Ch as(_ & _ & _ & (_ & T8 & _) & _).
destruct(memory t(parent+n2w 16)%w)as[br]eqn:B;cbn[theWord app].
apply NoDup_cons;[exact(Fresh br(B16 T8 br eq_refl))|exact DupS]. }
constructor;try assumption;try lia.
+ exact(Locals go_key (n2w 1) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Go).
+ exact(Locals (strlit "db") db ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) DbWord).
+ exact(KeepDb Old).
+ exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+ destruct Choice as[Child|(-> & f & Frames & Shape & Slot)];[now left|right;right].
split;[reflexivity|exists f,frames;split;[exact Frames|]].
destruct Shape as[->| ->];exact Slot.
- destruct(resolve_iteration_paths s t hp fp sp db arr top n lo hi frame rest kinds live
M Arena Ord Owned DbFit Chain Records Ranges Forest X Paths Top Mode DbWord Slot Run)
as(next & ks & more & descends & Rise & P & O & T & Md & Ch & Rs & S & _ & Trees &
NewPayload & Added & Old & Same & DbWord' & Go' & XT & PT & CT).
destruct(resolve_iteration_new s t hp fp sp db arr top n lo hi frame rest kinds live
M Arena Ord Owned DbFit Chain Records Ranges Forest Top Mode DbWord Slot Run)as(KeepR & New0).
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top(frame::rest)Chain(fun a A _ _ N80=>KeepR a A N80))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT & BrsEq).
left;exists next,sp,top,(frame::rest),(resolve_mode descends),ks,more.
split.
2:{ split;[|split;[exact PT|]].
2:{ split;[apply(record_paths_survive s t hp next(w2n sp)top(frame::rest)live kinds more ks Chain RecP HAl Rise DomR BeR Old Added Same);
intros a A _ _ N80;exact(KeepR a A N80)|].
split;[lia|split;[exact(CT Lf CA)|exact(record_above_keep s t(w2n sp)top(frame::rest)Lf Chain RA(fun a A _ _ N80=>KeepR a A N80))]]. }
split;[exact XT|split;[exact RecT|split;[rewrite BrsEq;exact DupS|]]].
intros Z r R;destruct(New0 r ltac:(rewrite <-Z;exact Md) R)as[Zr|Hi'];[now left|right;rewrite BrsEq;exact(Fresh r Hi')]. }
constructor;try assumption;try lia.
+ exact(Go' _ Go).
+ exact(KeepDb Old).
+ exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+ destruct descends.
* right;left;exact(conj eq_refl NewPayload).
* left;exact(conj eq_refl NewPayload).
Qed.
Lemma record_above_same {F}(s t:state 64 F) top frames L:memory t=memory s ->record_above s top frames L ->record_above t top frames L.
Proof.
intros Mem;revert top;induction frames as[|f rest IH];intros top RA;[exact Logic.I|].
destruct RA as(H & R);cbn[record_above];rewrite Mem;split;[exact H|exact(IH _ R)].
Qed.
Lemma witness_assembly_after_tick_p {F}(s:state 64 F)db arr end_db n lo hi fp L:
witness_building_p s db arr end_db n lo hi fp L ->
witness_building_p (dec_clock s) db arr end_db n lo hi fp L.
Proof.
intros(hp & sp & top & frames & mode & kinds & live & Inv & Asm & Paths & RecP & Tail).
exists hp,sp,top,frames,mode,kinds,live.
destruct Tail as(LeL & CA & RA).
split;[|exact(conj Asm(conj Paths(conj(record_paths_same s(dec_clock s)top frames(w2n hp)live kinds(w2n_lt hp)eq_refl eq_refl eq_refl RecP)(conj LeL(conj CA(record_above_same s(dec_clock s)top frames L eq_refl RA))))))].
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(preserve_active_witness_records s (dec_clock s) hp hp lo hi kinds live kinds live
top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.
Theorem witness_loop_builds_p {F}(s t:state 64 F)db arr end_db n lo hi fp L:
witness_building_p s db arr end_db n lo hi fp L ->hi<=heapEnd ->sourceBase<=w2n end_db ->
evaluate(witness_scan,s)=(None,t) ->
witness_built_p t end_db fp lo hi L.
Proof.
remember(clock s)as ticks eqn:Tick;revert s t Tick.
induction ticks as[ticks IH]using(well_founded_induction N.lt_wf_0).
intros s t Clock Build HiE Base Run.
pose proof Build as (_ & _ & _ & _ & _ & _ & _ & [_ _ _ _ _ Go _ _ _ _ _ _ _ _ _ _] & _).
unfold witness_scan in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
assert(Guard:eval s(fst witness_loop)=Some(ValWord(n2w 1))).
{ change(eval s(Cmp asm.NotEqual(Var Local go_key)(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn [eval];rewrite Go;reflexivity. }
rewrite Guard in Run;cbn [ValWord]in Run.
assert(Yes:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by reflexivity.
rewrite Yes in Run.
destruct(clock s=?0)eqn:ClockZero;[discriminate Run|].
apply N.eqb_neq in ClockZero.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(snd witness_loop,dec_clock s))as[[exit|]u]eqn:Body.
- pose proof(witness_ordinary _ _ _ Body)as Ordinary.
destruct exit;try contradiction;discriminate Run.
- destruct(witness_assembly_step_p (dec_clock s)u db arr end_db n lo hi fp L
(witness_assembly_after_tick_p _ _ _ _ _ _ _ _ _ Build)HiE Base Body)as[Next|Finished].
+ pose proof(evaluate_clock _ _ _ _ Body)as Used.
cbn [dec_clock set_clock clock]in Used.
exact(IH(clock u)ltac:(lia)u t eq_refl Next HiE Base Run).
+ destruct Finished as(hp & sp & ks & more & root & Arena & Ord & Forest & Sep & Stop & R & Live & XT & PT & CA).
change(evaluate(witness_scan,u)=(None,t))in Run.
rewrite(stopped_witness u Stop)in Run;injection Run as <-.
exists hp,sp,ks,more,root;exact(conj Arena(conj Ord(conj Forest(conj Sep(conj Stop(conj R(conj Live(conj XT(conj PT CA))))))))).
Qed.
Definition returns_witness_forest_p {F}(s:state 64 F) program (initial fp:word 64) lo hi:Prop:=
forall ret t,evaluate(program,s)=(Some(panSem.Return ret),t) ->
exists hp sp kinds live root,
ret=ValWord root /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\
witness_forest t hp lo hi kinds live /\witness_range_separated 0 (w2n initial)kinds live /\live_child live root /\
decoded_extras t live kinds /\separated_graph_paths t(w2n hp)live kinds /\path_cells_above t(w2n initial)live kinds.

Local Lemma witness_forest_declarations_p {F} p (s:state 64 F) initial fp lo hi:
after_declarations s p (fun u=>returns_witness_forest_p u (drop_declarations p) initial fp lo hi) ->
returns_witness_forest_p s p initial fp lo hi.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn [after_declarations drop_declarations].
intros H ret t Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(arg & u & V & Eval & ->).
exact(IH p _ (H _ V) ret u Eval).
Qed.

Theorem witness_body_paths {F}(s:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
has_word s(strlit "db")db ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
returns_witness_forest_p s (function_body guestFn__decode_witness_node_body) hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap.
apply witness_forest_declarations_p.
change(drop_declarations(function_body guestFn__decode_witness_node_body))with
(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold returns_witness_forest_p.
cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp PV curn NV mode [= <-] slot [= <-] go [= <-].
cbn [eval set_var set_locals locals]in PV,NV.
rewrite !FLOOKUP_UPDATE,P in PV;injection PV as <-.
rewrite !FLOOKUP_UPDATE,N in NV;injection NV as <-.
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set(entry:=st) end.
assert(T:has_word entry top_key(n2w 0)).
{ unfold entry,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mode:has_word entry empty_mode(n2w 1)).
{ unfold entry,has_word,empty_mode;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Build:witness_building_p entry db arr hp n lo hi fp(w2n hp)).
{ exists hp,sp,(n2w 0),[],1,(fun _=>hashed_block),(fun _=>False).
split.
2:{ split;[split;[split;[intros q []|intros q []]|split;[exact Logic.I|split;[constructor|intro E;discriminate E]]]|split;[intros q []|split;[exact Logic.I|split;[lia|split;[intros q []|exact Logic.I]]]]]. }
constructor.
- exact M.
- exact Arena.
- exact Order.
- exact T.
- exact Mode.
- reflexivity.
- unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact DB.
- reflexivity.
- split.
+ split;[intros node []|intros a b []].
+ split;[intros node []|intros node off []].
- exact Logic.I.
- exact Logic.I.
- apply(protected_witness_database_keeps s entry db arr n lo hi hp
(protect_existing_witness_database s db arr n lo hi hp Db (proj1 Arena)Extent));reflexivity.
- intros node [].
- reflexivity.
- exact Cap.
- right;left;split;[reflexivity|exists input,size].
unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
exact(conj eq_refl(conj eq_refl(conj Low High))). }
intros ret t Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:Loop.
- injection Run as Eq _;subst res.
assert(Rank:witness_ranked entry(decoder_rank(w2n sp-w2n fp)[]1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact Arena|split;[exact Order|]]].
split;[exact T|split;[exact Mode|split;[reflexivity|split;[exact Logic.I|right;right;reflexivity]]]]. }
assert(Frame:ordered_at_frame entry fp)by(exists hp,sp;split;assumption).
destruct(witness_scan_frame _ entry fp Rank Frame _ _ Loop Logic.I)as(Bad & _);discriminate Bad.
- destruct(witness_loop_builds_p entry u db arr hp n lo hi fp(w2n hp)Build
ltac:(destruct Order as(_ & HC & _);change heapEnd with 33806089704;change scratchStart with 2952790016 in HC;lia)(proj1 Order)Loop)
as(next & scratch & kinds & live & root & Pointers & ArenaOrder & Forest & Sep & _ & Result & Live & XT & PT & CA).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval]in Run;rewrite Result in Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run].
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Pointers(conj ArenaOrder(conj Forest(conj Sep(conj Live(conj XT(conj PT CA)))))))).
Qed.
End Qdcy.

Module QcMP.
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
Import QbUG QarZ QbOX QaCA QeR Qax Qae QZ QaI QaC Qad QaT Qat QU QT QN QaZ QaB Qba QaA Qbx QJ Qac QlC QcP Qa8 Qs4 Qln QaFs QaG QaN Qbfe.
Import panSem.
Import QbUG Qch7 Qax Qae QaSz QaFt Qch4 QpE QarZ Qs4 Qln QaFs QaG Qawe QQ QT QU QaN Qa9Z Qad.
Import Qcuv QbBI QcMN Qa0q QbUV QaDJ QkM QpJ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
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
witness_hash_suffix=Seq(If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))).
Proof. reflexivity. Qed.
Local Lemma witness_hash_copy_frame {F}(s t:state 64 F) dst src:
code s=guest_table ->has_word s(strlit "h")dst ->has_word s(strlit "root_hash")src ->
w2n dst+32<=dimword 64 ->evaluate(root_hash_copy,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 32.
Proof.
intros C D H Space Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & rv & z & (args & A & L & _) & Call & Frame & Locals).
cbn [extra.OPT_MMAP eval]in A;rewrite D,H in A;injection A as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Destination:has_word callee(strlit "dst")dst).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "dst")=Some(ValWord dst)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Count:has_word callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:32+32<dimword 64)by(change(64<18446744073709551616);lia).
pose proof(copied_range callee z dst 32 rv Destination Count Fits Space Call)as Keep.
split;[exact Locals|split].
- change(globals(state_frame t)=globals(state_frame callee));rewrite Frame.
exact(memcpy_globals callee z _ C Call).
- intros a Away;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(Keep a Away).
Qed.
Theorem root_hash_suffix_extras {F}(s t:state 64 F) (hp node hash:word 64) lo hi kinds live ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nd")node ->has_word s(strlit "root_hash")hash ->
live_child live node ->witness_forest s hp lo hi kinds live ->decoded_extras s live kinds ->
evaluate(witness_hash_suffix,s)=(Some(panSem.Return ret),t) ->
decoded_extras t live kinds.
Proof.
intros C Hp Limit Nd Hash Live Forest XS Run.
rewrite witness_suffix_shape in Run.
destruct(returning_sequence (If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))) s t ret eq_refl Run)as(u & Cache & Return).
assert(G:eval s root_hash_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1))).
{ unfold root_hash_guard;cbn [eval];rewrite Nd;cbn [ValWord word_cmp].
destruct(bool_decide(node=n2w 0));reflexivity. }
destruct(bool_decide(node=n2w 0))eqn:IsZero.
- rewrite take_false in Cache by exact G.
rewrite(evaluate_eqn Skip)in Cache;injection Cache as <-.
destruct(returned_cached_local s t (strlit "nd")node ret Nd Return)as(-> & ->).
exact XS.
- rewrite take_true in Cache by exact G.
assert(In:live node).
{ destruct Live as[Eq|In];[|exact In].
apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(normal_bind _ _ _ _ _ _ _ Cache)as(args & b & ls & rt & v & z & finish & A & L & Alloc & Tail & ->).
injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Bytes:has_word callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(heap_alloc_return callee z (n2w 32)v C Bytes Alloc)as(allocated & Old & Room & Top & -> & Mem & Global).
change(heap_ptr_at s allocated)in Old;unfold heap_ptr_at in Old,Hp;rewrite Hp in Old;injection Old as Eq;subst allocated.
specialize(Room Limit);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt(heap_next hp(n2w 32)))as WordLimit.
set(entry:=set_var (strlit "h")(ValWord hp)(set_locals(locals s)z))in Tail.
assert(H:has_word entry(strlit "h")hp)by apply bind_same.
assert(Hs:has_word entry(strlit "root_hash")hash)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hash).
assert(Node:has_word entry(strlit "nd")node)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Cs:code entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
destruct(seq_done _ _ _ _ Tail)as(copied & Copy & Put).
destruct(witness_hash_copy_frame entry copied hp hash Cs H Hs ltac:(lia)Copy)as(Loc & CopyG & Keep).
assert(Nc:has_word copied(strlit "nd")node)by(unfold has_word;rewrite Loc;exact Node).
assert(Who:has_word copied(strlit "h")hp)by(unfold has_word;rewrite Loc;exact H).
destruct(stored_word copied finish _ (Var Local(strlit "h")) _ hp
(increment_eval copied _ _ (n2w 24)Nc) Who Put)as(_ & _ & Write).
unfold increment in Write.
destruct(store_keeps_bindings _ _ _ _ Put)as(Same & StoreG).
assert(Ret:has_word(leave_local s finish(strlit "h"))(strlit "nd")node).
{ apply leave_word;[discriminate|unfold has_word;rewrite Same;exact Nc]. }
destruct(returned_cached_local _ t (strlit "nd")node ret Ret Return)as(-> & ->).
destruct Forest as(Layout & Graph & Values).
assert(OldHeap:forall a,w2n a+8<=w2n hp ->memory copied a=memory s a).
{ intros a Below;rewrite Keep;[change(memory z a=memory s a);rewrite Mem;reflexivity|now left]. }
pose proof(decoded_extras_old s copied hp live kinds Layout XS OldHeap)as Xc.
apply(extras_hash_writes copied finish hp live kinds Layout Xc).
intros a Changed;exists node;split;[exact In|].
destruct(decide(a=(node+n2w 24)%w))as[E|E];[exact E|exfalso;apply Changed;apply Write;exact E].
Qed.
End QcMP.

Module Qb85.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Import QafA QaeS QagU Qs8 Qtp Qap QY Qci Qgu Qa1 QaZ Qae.
Import QaiG Q5J QcR QaM.
Import QaY0 QaB5 Qauf QaAI Qadp QaEg Qig Qj0 QFt Qs4 QbU Qax Qad Qazr QlE QaB QlJ QazJ Qeh QeR Qas9 QazK.
Import Parameters.
Import Qbjc Qa2Q Qa2S Qbrm QaB5 QaYZ QaLR QaEg QaAI Qauf QFt Qadp Qj0 Qeh Qax Qkm QauL Qs4 QbU Qazr QaMo QmI QlJ QaL QeR.
Import alignment.
Import QaLR QaEg QaCB Qavs.
Import QazK.
Import QaK9 Qmo.
Import Qbrl Qa2P Qbow QaB5 Qax Qbl3 QgP.
Import QaLQ Qbjb QaN QhL.
Import Qa2R QaAI Qazr QeR.
Import Qbrk Qa2N Qa2O QaNN QtF QaGF QkZ QaW ProtectedGlobal.
Import QaNO QaEe.
Import Qatc QeB QacM Qanf Qud QQr QOK QIk QHf QvE QQ4 Qh9.
Import QgB Qkm Qa2U Qa0m QlJ Qj0 Qeh.
Import Qa2T QdQ Qg7.
Import Qbx.
Import QaMo QaB QOz.
Import Qa0l Qig QauL QaL QkM QpJ Qln QaG QazJ QhJ.
Import QaVk Qauf QaNM Qa1y Qadp QlE QFt Qs4 Qad QbU QajP.
Import Qdk.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbq Qbm QyD QxZ Qud Qae.
Import QaZ QnC Qba Qhc Qzv Qvf Qzu.
Import QzJ QwN Qme Ql0 QcR QgJ.
Import QAF QaP Qan.
Import Qx3 QmB QxL QhA.
Import QAX QBa QA9 QbU QaG QeE QdD QpJ QZ QvX.
Import QiA Qix QAW QA8 Qln QBw Qit Qax QeR QaB QaM QAk QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.
Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.

Import Qaxn QapT QkM Qazr.
Import Qj6 Qj0 Qas9.
Import QaLQ QaM8 QaKp Qau.
Import QaNM QaNN QaCB Qavs QFt QIk.
Import QaNO QacM QeB Qatc Qs4 QaG QlE QaEe QbU QajP Qad.
Import panSem.
Import asm.
Import QaUq Qa0l QlR Qbx QbP.
Import Qadp QlE Qavs QayS QFt Qad Qax QbU QkM QmL QavQ QtF.
Import Qbg5 QaY0 QaYZ QaLR Qa2P Qa2Q Qa2R Qa2S Qa1y Qa2N QaK9 QaEg QaMo Qa2T Qa2U Qa0m QaAI QaLQ QaNM QaM8 QaVk Qa2O Qbrt Qauf QbuV QarZ Qawe.
Import Qa8 QLZ QL0 QQs Qes QwZ Qkc.
Import QafA QaeS QagU Qs8 Qtp Qap Qa1.
Import QeB Qs4 QaG QpJ.
Import QT Qaj Qft Qdw Qba QfW Qkl QaC QaI.
Import QfY Qae Qat QN Qa6 Qdt.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qcp QgC QaW ProtectedGlobal.
Import Q3b.
Import Q50 QSU Qa6 QaI Q2C.
Import QgY QgO Qqx QSl QfG QLF QOo Qau QGH.
Import Q13 QYF QpE.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Import QapS Q6p QapR Q8Y.
Import QUa.
Import QaqK Qaqt Qagv.
Import Qaof.
Import Qah0 Qabn.
Import QaiA.
Import QasD Qasj Qasi.
Import Qask.
Import QkU Qld Qaiz.
Import Qmh.
Import Qmr QaRr QaRs.
Import QaTq Qmi Qmk Qmm.
Import QaXv.
Import QaUg QaYP QaYQ.
Import QaYR QayS.
Import QazJ QhA QaUh Qas9 QauL Qj0 QlJ.
Import QavP Ql4 Qlz QaVc.
Import QmL QavQ Qa9Q Qa0b QaMi.
Import QaMZ Qa3T Qbc3 Qk5.
Import QblR QblS QaB1 QapT Qauc Qaxn.
Import QaKp QaCB Qavs Qhn QdS.
Import QgP QiU QkZ Qmo QazK Qkm QkT Qig QbP.
Import Qaf QG QN QT QU Qbn QJ Qbq Qbm QyD QxZ Qud Qae.
Import QaZ QnC Qba Qhc QQ Qzv Qvf Qzu Qaj.
Import QzJ QwN Qme Ql0 QcR QgJ.
Import QAF QbX QaV Qck QaP Qx3 Qan.
Import QAX QBa QA9 Qap QeE QpJ QZ QvX.
Import QiA Qix QAW QA8 Qln QBw Qit Qax QeR QaB QaM QAk QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QaC Qyq Qer.
Import QDO QC8 QDB Qnj Qnm Qnr Qnv Qa0 QvE Qhi.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QEN QJZ.
Import QkM.
Import QhJ QaT Qes QaA.
Import Qatc QaEe.
Import QacM QeB Qs4 QaG QlE Qa1t QaM8 Qa0g QdD QbU QajP Qad QIk.
Import Base.
Import QeB Qs4 QaG QlR Qci QaV Qa78 QT QN QU.
Import Qatc Qad QaGF Qanf QaNO QaNN QaFs Qbjk.
Import alignment.
Import Parameters SourceSemantics.
Import Qbjk QaDJ QbbE QaOG QacM QbBB QbFI QeB Qaof QuZ QkM QaFs.
Open Scope N_scope.
Import Qu6 Qa0q QcMP QaFt Qa9Z QbBI.
Local Opaque evaluate guest_table.
Theorem floor_split_values {F}(s:state 64 F)(ws hp:word64) lo hi kinds live:
w2n sponge_frontier<=lo ->hi<=w2n ws ->aligned 3 ws ->w2n ws<=w2n hp ->w2n hp<=w2n heap_limit ->
(forall n,live n ->w2n ws<=w2n n) ->(forall n,live n ->trie_value_offset(kinds n)<>None ->sourceBase<=w2n n /\aligned 3 n /\w2n n+trie_block_bytes(kinds n)<=w2n heap_limit) ->
holds(witness_value_slices lo hi kinds live)(memory s) ->holds(disjoint_values hp kinds live)(memory s).
Proof.
intros Low Top Al Room Cap High Nodes Slices n off In Key.
pose proof(Nodes n In ltac:(rewrite Key;discriminate))as(Base & Aln & Fit).
assert(Fields:w2n n+off+16<=w2n heap_limit /\off mod 8=0).
{ destruct(kinds n);cbn[trie_value_offset trie_block_bytes]in Key,Fit;try discriminate;injection Key as <-;split;[lia|reflexivity|lia|reflexivity]. }
assert(Dom:forall o,o mod 8=0 ->w2n n+o+8<=w2n heap_limit ->ordinaryDomain(n+n2w o)%w).
{ intros o Om Ob;assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;change(w2n heap_limit)with 2952790016 in Ob;lia).
apply heap_word_access;[rewrite P;lia|rewrite P;change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Ob;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Aln;change(w2n n mod 8=0)in Aln.
change((w2n n+o)mod 8=0);rewrite N.add_mod by discriminate;rewrite Aln,Om;reflexivity. }
split;[apply Dom;lia|split;[apply Dom;[rewrite N.add_mod by discriminate;rewrite(proj2 Fields);reflexivity|lia]|]].
pose proof(Slices n off In Key)as Span;cbn[holds witness_value_slices]in Span.
set(ptr:=theWord(memory s(n+n2w off)%w))in *;set(len:=theWord(memory s(n+n2w(off+8))%w))in *.
apply aligned_iff in Al;change(w2n ws mod 8=0)in Al.
destruct Span as[(O & ->)|(L & H)].
- split;[change heapEnd with 33806089704;cbn;lia|intro Pos;discriminate Pos].
- split;[change heapEnd with 33806089704;change(w2n heap_limit)with 2952790016 in Cap;lia|intros Pos].
pose proof(value_end_le ptr len(w2n ws)ltac:(lia)Al)as E.
assert(A:w2n(byte_align ptr)<=w2n ptr)by(rewrite byte_align_w2n;pose proof(N.mul_div_le(w2n ptr)8 ltac:(discriminate));lia).
assert(Sa:w2n sponge_frontier<=w2n(byte_align ptr)).
{ rewrite byte_align_w2n;change(w2n sponge_frontier)with 2701132496 in *.
assert(T:2701132496/8*8<=w2n ptr/8*8)by(apply N.mul_le_mono_r,N.div_le_mono;lia);exact T. }
split;[|split;[exact Sa|split;[lia|intros m Im;left;pose proof(High m Im);lia]]].
apply heap_word_access;[change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Sa;lia|
pose proof(High n In);pose proof(value_end_first ptr len Pos);change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Fit;lia|unfold byte_align;apply aligned_align].
Qed.
 
Theorem decoded_root_dv_pool {F}(t:state 64 F)(floor bound hp:word64) lo hi kinds live:
witness_forest t bound lo hi kinds live ->witness_range_separated 0(w2n floor)kinds live ->decoded_extras t live kinds ->
heap_ptr_at t hp ->w2n bound<=w2n hp ->w2n floor<=w2n hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=lo ->hi<=w2n floor ->w2n sponge_frontier+16<=w2n floor ->aligned 3 floor ->
dv_pool t hp live kinds.
Proof.
intros(Blocks & Graph & Slices) Sep (Cache & Edges) Hp Grow Room Cap Low Top Floor Al.
assert(High:forall n,live n ->w2n floor<=w2n n).
{ intros n In;destruct(Sep n In)as[Z|Z];[pose proof(trie_minimum_block(kinds n));lia|exact Z]. }
split;[exact Hp|split;[split;[intros n In;pose proof(proj1 Blocks n In);lia|exact(proj2 Blocks)]|split;[exact Graph|]]].
split;[intros n In;pose proof(High n In);lia|split;[|split;[exact Cache|exact Edges]]].
apply(floor_split_values t floor hp lo hi kinds live Low Top Al Room Cap High);[|exact Slices].
intros n In _;pose proof(High n In);pose proof(proj1 Blocks n In);split;[change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Floor;lia|split;[exact(proj1(Cache n In))|lia]].
Qed.
 
End Qb85.

Module QbUX.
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
Import QbUG QarZ QbOX QaCA QeR Qax Qae QZ QaI QaC Qad QaT Qat QU QT QN QaZ QaB Qba QaA Qbx QJ Qac QlC QcP Qa8 Qs4 Qln QaFs QaG QaN Qbfe.
Import panSem.
Import QbUG Qch4 QpE Qs4 QaFs QaG QaN.
Import Qcuv QbBI.
Import QhX QaCA Qax Qae Qa2W QaFt Qa90 QaSz Qawe Qad Qcs QarZ QaT QaZ QU QT QN QQ Qba QZ QaB Qau Qaj Qboi Qln Qat.

Import Qch7 QbBH Qa0q QaDJ QkM QpJ.
Import Qdcy Qa97 Qa96 QIk QOK QbUV QcMP QcMN Qb85 Qu6 Qud QQr QvE Qh9 QQ4 QaWs Qaa QacM Qap Qa9Z.
Import alignment.
Import Qbmh QHf QOK.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Lemma returning_cleanup_arguments {F} dst f args eid key cleanup cleanup_args tail (s t:state 64 F) out:
evaluate(Seq (panLang.Call (Some(Some(Local,dst),Some(eid,(key,releasing_handler eid key cleanup cleanup_args)))) f args) tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z,
extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn [evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc [ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate Run.
- destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);[|discriminate Run].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate Run.
destruct(_ && _)%bool;[|discriminate Run].
lazymatch type of Run with context[evaluate(releasing_handler _ _ _ _,?entry)]=>set(handler:=entry)in * end.
destruct(evaluate(releasing_handler _ _ _ _,handler))as[[r|]u]eqn:H;[injection Run as -> ->|].
all:exfalso;eapply releasing_handler_exit;[exact H|exact Logic.I].
Qed.

Local Lemma witness_database_same_frame {F}(s t:state 64 F) hp db arr n lo hi:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n arr+16*n<=w2n hp ->
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
owned_witness_database s db arr n lo hi ->owned_witness_database t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(owned_witness_database_keeps s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(descriptor_rows_stay s t arr hp n lo hi Fits
(proj2(owned_witness_database_lookup s db arr n lo hi Db))
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.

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
witness_hash_suffix=Seq(If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))).
Proof. reflexivity. Qed.
Local Lemma witness_hash_copy_frame {F}(s t:state 64 F) dst src:
code s=guest_table ->has_word s(strlit "h")dst ->has_word s(strlit "root_hash")src ->
w2n dst+32<=dimword 64 ->evaluate(root_hash_copy,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 32.
Proof.
intros C D H Space Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & rv & z & (args & A & L & _) & Call & Frame & Locals).
cbn [extra.OPT_MMAP eval]in A;rewrite D,H in A;injection A as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Destination:has_word callee(strlit "dst")dst).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "dst")=Some(ValWord dst)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Count:has_word callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:32+32<dimword 64)by(change(64<18446744073709551616);lia).
pose proof(copied_range callee z dst 32 rv Destination Count Fits Space Call)as Keep.
split;[exact Locals|split].
- change(globals(state_frame t)=globals(state_frame callee));rewrite Frame.
exact(memcpy_globals callee z _ C Call).
- intros a Away;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(Keep a Away).
Qed.

Local Lemma reached_byte_order_rp {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R as[|q u b v Visit IH Edge];[reflexivity|rewrite <-IH].
destruct Edge;try reflexivity;
match goal with Run:evaluate(_,_)=_ |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) end.
Qed.
Lemma paths_floor_up {F}(s:state 64 F) f1 f2 live kinds:f1<=f2 ->separated_graph_paths s f1 live kinds ->separated_graph_paths s f2 live kinds.
Proof.
intros Le Sep n In Pb;destruct(Sep n In Pb)as(key & len & P & L & Sl & Dj);exists key,len.
split;[exact P|split;[exact L|split;[destruct Sl as[Z|(Kf & Pre)];[now left|right;split;[lia|exact Pre]]|exact Dj]]].
Qed.
 
Lemma paths_hash_frame {F}(s t:state 64 F)(hp:word 64) live kinds:
trie_blocks(w2n hp)live kinds ->aligned 3 hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w) ->
separated_graph_paths s(w2n hp)live kinds ->separated_graph_paths t(w2n hp)live kinds.
Proof.
intros Blocks Al D Be W Sep n In Pb;pose proof(w2n_lt hp)as HpL.
assert(Keep:forall m o,live m ->o+8<=trie_block_bytes(kinds m) ->o<>24 ->memory t(m+n2w o)%w=memory s(m+n2w o)%w).
{ intros m o Im Fit O;pose proof(proj1 Blocks m Im)as MF.
destruct(decide(memory t(m+n2w o)%w=memory s(m+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
assert(Lo:w2n(m+n2w o)%w+8<=w2n hp)by(rewrite frame_slot_offset by lia;lia).
destruct(W _ Lo Ch)as(k & Ik & Eq);destruct(decide(m=k))as[->|Ne].
- pose proof(trie_minimum_block(kinds k));apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- exact(block_words_differ hp m k live kinds o 24 Blocks Im Ik Ne Fit ltac:(pose proof(trie_minimum_block(kinds k));lia) Eq). }
destruct(Sep n In Pb)as(key & len & P & L & Sl & Dj).
assert(R:48<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
exists key,len;rewrite !Keep by first[exact In|lia];split;[exact P|split;[exact L|split;[|exact Dj]]].
destruct Sl as[Z|(Kf & Pre)];[now left|right;split;[exact Kf|]].
intros j J;destruct(Pre j J)as(w & Lb & Sm);exists w;split;[|exact Sm].
unfold loaded_byte,mem_load_byte in *;rewrite D,Be.
assert(A:w2n(byte_align(key+n2w j)%w)+8<=w2n hp).
{ rewrite byte_align_w2n.
assert(Pk:w2n(key+n2w j)%w=w2n key+j)by(apply frame_slot_offset;lia).
rewrite Pk;apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
assert(Bd:w2n hp=w2n hp/8*8)by(pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia).
assert(Q:(w2n key+j)/8<w2n hp/8)by(apply N.div_lt_upper_bound;[discriminate|lia]).
lia. }
destruct(decide(memory t(byte_align(key+n2w j)%w)=memory s(byte_align(key+n2w j)%w)))as[Same|Ch];[rewrite Same;exact Lb|exfalso].
destruct(W _ A Ch)as(m & Im & Eq).
apply(Dj(byte_align(key+n2w j)%w));[exists j;split;[exact J|reflexivity]|exists m;split;[exact Im|]].
rewrite Eq;pose proof(proj1 Blocks m Im);pose proof(trie_minimum_block(kinds m));rewrite frame_slot_offset by lia;lia.
Qed.
Lemma cells_hash_frame {F}(s t:state 64 F)(hp:word 64) lo live kinds:
trie_blocks(w2n hp)live kinds ->
(forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w) ->
path_cells_above s lo live kinds ->path_cells_above t lo live kinds.
Proof.
intros Blocks W Ab n In Pb kx lx Kx Lx;pose proof(w2n_lt hp)as HpL.
assert(Keep:forall m o,live m ->o+8<=trie_block_bytes(kinds m) ->o<>24 ->memory t(m+n2w o)%w=memory s(m+n2w o)%w).
{ intros m o Im Fit O;pose proof(proj1 Blocks m Im)as MF.
destruct(decide(memory t(m+n2w o)%w=memory s(m+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
assert(Lo:w2n(m+n2w o)%w+8<=w2n hp)by(rewrite frame_slot_offset by lia;lia).
destruct(W _ Lo Ch)as(k & Ik & Eq);destruct(decide(m=k))as[->|Ne].
- pose proof(trie_minimum_block(kinds k));apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- exact(block_words_differ hp m k live kinds o 24 Blocks Im Ik Ne Fit ltac:(pose proof(trie_minimum_block(kinds k));lia) Eq). }
assert(R:48<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
rewrite Keep in Kx,Lx by first[exact In|lia].
exact(Ab n In Pb kx lx Kx Lx).
Qed.
Theorem root_hash_suffix_frame {F}(s t:state 64 F) (hp node hash:word 64) live ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nd")node ->has_word s(strlit "root_hash")hash ->
live_child live node ->
evaluate(witness_hash_suffix,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->live node /\a=(node+n2w 24)%w.
Proof.
intros C Hp Limit Nd Hash Live Run.
rewrite witness_suffix_shape in Run.
destruct(returning_sequence (If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))) s t ret eq_refl Run)as(u & Cache & Return).
assert(G:eval s root_hash_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1))).
{ unfold root_hash_guard;cbn [eval];rewrite Nd;cbn [ValWord word_cmp].
destruct(bool_decide(node=n2w 0));reflexivity. }
destruct(bool_decide(node=n2w 0))eqn:IsZero.
- rewrite take_false in Cache by exact G.
rewrite(evaluate_eqn Skip)in Cache;injection Cache as <-.
destruct(returned_cached_local s t (strlit "nd")node ret Nd Return)as(-> & ->).
intros a _ Ch;exfalso;apply Ch;reflexivity.
- rewrite take_true in Cache by exact G.
assert(In:live node).
{ destruct Live as[Eq|In];[|exact In].
apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(normal_bind _ _ _ _ _ _ _ Cache)as(args & b & ls & rt & v & z & finish & A & L & Alloc & Tail & ->).
injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Bytes:has_word callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(heap_alloc_return callee z (n2w 32)v C Bytes Alloc)as(allocated & Old & Room & Top & -> & Mem & Global).
change(heap_ptr_at s allocated)in Old;unfold heap_ptr_at in Old,Hp;rewrite Hp in Old;injection Old as Eq;subst allocated.
specialize(Room Limit);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt(heap_next hp(n2w 32)))as WordLimit.
set(entry:=set_var (strlit "h")(ValWord hp)(set_locals(locals s)z))in Tail.
assert(H:has_word entry(strlit "h")hp)by apply bind_same.
assert(Hs:has_word entry(strlit "root_hash")hash)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hash).
assert(Node:has_word entry(strlit "nd")node)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Cs:code entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
destruct(seq_done _ _ _ _ Tail)as(copied & Copy & Put).
destruct(witness_hash_copy_frame entry copied hp hash Cs H Hs ltac:(lia)Copy)as(Loc & CopyG & Keep).
assert(Nc:has_word copied(strlit "nd")node)by(unfold has_word;rewrite Loc;exact Node).
assert(Who:has_word copied(strlit "h")hp)by(unfold has_word;rewrite Loc;exact H).
destruct(stored_word copied finish _ (Var Local(strlit "h")) _ hp
(increment_eval copied _ _ (n2w 24)Nc) Who Put)as(_ & _ & Write).
unfold increment in Write.
destruct(store_keeps_bindings _ _ _ _ Put)as(Same & StoreG).
assert(Ret:has_word(leave_local s finish(strlit "h"))(strlit "nd")node).
{ apply leave_word;[discriminate|unfold has_word;rewrite Same;exact Nc]. }
destruct(returned_cached_local _ t (strlit "nd")node ret Ret Return)as(-> & ->).
intros a Below Ch;split;[exact In|].
destruct(decide(a=(node+n2w 24)%w))as[E|E];[exact E|exfalso;apply Ch].
change(memory finish a=memory s a);rewrite Write by exact E.
rewrite Keep;[change(memory z a=memory s a);rewrite Mem;reflexivity|now left].
Qed.
Theorem mpt_cleanup_paths {F}(s:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
has_word s(strlit "db")db ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
returns_witness_forest_p s (function_body guestFn__decode_witness_node_mpt) hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap ret t Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd & z & _ & Tail & ->).
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)
as(args & pc & ls & shape & value & mid & Args & Look & Call & Finish).
cbn [extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,DB,P,N in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "_decode_witness_node_body")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code]in Look;rewrite(proj1 M),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Dbc:owned_witness_database callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi (proj1 Arena)(proj1(proj2 Order))Extent);
try reflexivity;exact Db. }
assert(W:has_word callee(strlit "db")db /\has_word callee(strlit "p")input /\has_word callee(strlit "n")size).
{ unfold callee,has_word;cbn [set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(witness_body_paths callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent
(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap value mid Call)
as(next & scratch & kinds & live & root & -> & Ptrs & Ord & Forest & Sep & In & XT & PT & CA).
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in * end.
assert(Ret:has_word returning(strlit "nd")root)
by(unfold returning,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_cached_local returning z (strlit "nd")root ret Ret Finish)as(-> & ->).
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Ptrs(conj Ord(conj Forest(conj Sep(conj In(conj XT(conj PT CA)))))))).
Qed.

Theorem witness_node_paths {F}(s t:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
has_word s(strlit "db")db ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return ret),t) ->
exists next kinds live root,
ret=ValWord root /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
witness_forest t next lo hi kinds live /\witness_range_separated 0 (w2n hp)kinds live /\live_child live root /\
decoded_extras t live kinds /\separated_graph_paths t(w2n next)live kinds /\path_cells_above t(w2n hp)live kinds.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & mark & z & u & [= <-] & Look & Call & Rest & ->).
rewrite(proj1 M)in Look.
destruct(mark_result pc ls rt s z sp mark Look (proj2(proj2 Arena))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e & y & _ & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd & exit & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)
as(vs & block & bindings & shape & item & parsed & Args & Lookup & Parse & After).
assert(A:extra.OPT_MMAP(eval start)
[Var Local(strlit "db");Var Local(strlit "p");Var Local(strlit "n");Var Local(strlit "mark")]=
Some[ValWord db;ValWord input;ValWord size;ValWord sp]).
{ unfold start;cbn [extra.OPT_MMAP eval set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,DB,P,N;reflexivity. }
rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "_decode_witness_node_mpt")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],
(function_body guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=guest_table)by exact(proj1 M).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Parse with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Dbc:owned_witness_database callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi (proj1 Arena)(proj1(proj2 Order))Extent);
try reflexivity;exact Db. }
assert(W:has_word callee(strlit "db")db /\has_word callee(strlit "p")input /\has_word callee(strlit "n")size).
{ unfold callee,has_word;cbn [set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(mpt_cleanup_paths callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent
(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap item parsed Parse)
as(next & scratch & kinds & live & root & -> & Ptrs & Ord & Forest & Sep & In & XT & PT & CA).
assert(NoReturn:forall (a b:state 64 F) w,
evaluate(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "mark")],a)<>
(Some(panSem.Return w),b)).
{ intros a b w H.
destruct(ordinary_call_exit _ _ _ _ _ H Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _).
discriminate Bad. }
destruct(seq_return_after _ _ _ _ _ NoReturn After)as(released & Rel & Finish).
destruct(ordinary_call_exit _ _ _ _ _ Rel Logic.I)
as(args' & pc' & ls' & rt' & value & done0 & Args' & Look' & Ran & _ & ->).
set(before:=set_var (strlit "nd")(ValWord root)(set_locals(locals start)parsed))in *.
assert(Mark:has_word before(strlit "mark")sp).
{ unfold before,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval before)[Var Local(strlit "mark")]=Some args')in Args'.
cbn [extra.OPT_MMAP eval]in Args';rewrite Mark in Args';injection Args' as <-.
unfold before in Look';cbn [set_var set_locals code]in Look'.
rewrite(proj1(mapped_preserved _ _ _ _ Parse M))in Look'.
destruct(release_result _ _ _ _ _ _ _ Look' Ran)as[G Mem].
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in * end.
assert(R:has_word returning(strlit "nd")root).
{ unfold returning,before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(returned_cached_local returning exit (strlit "nd")root ret R Finish)as(-> & ->).
exists next,kinds,live,root;split;[reflexivity|split;[|split]].
- change(arena_pointers done0 next fp sp).
destruct Ptrs as(Hp & Fp & _);unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;exact(conj Hp(conj Fp eq_refl)).
- destruct Ord as(Base & Limit & _ & _ & _ & Al & _).
destruct Order as(_ & _ & Floor & Between & High' & _ & Fp & Sp).
exact(conj Base(conj Limit(conj Floor(conj Between(conj High'(conj Al(conj Fp Sp))))))).
- split;[|split;[exact Sep|split;[exact In|]]].
+ change(witness_forest done0 next lo hi kinds live);unfold witness_forest in *.
rewrite Mem;exact Forest.
+ split;[change(decoded_extras done0 live kinds);unfold decoded_extras,witness_edges,slot_at in *;rewrite Mem;exact XT|].
destruct(evaluate_invariants _ _ _ _ Ran)as(Dr & _ & Br & _).
split;[apply(paths_writes parsed done0(w2n next)live kinds(w2n_lt next));
[rewrite Dr;reflexivity|rewrite Br;reflexivity|intros a Ch;exfalso;apply Ch;rewrite Mem;reflexivity|intros;rewrite Mem;split;reflexivity|exact PT]|].
change(path_cells_above done0(w2n hp)live kinds);unfold path_cells_above in *;rewrite Mem;exact CA.
Qed.

Theorem decoded_witness_root_paths {F}(s t:state 64 F)
(hp fp sp db hash arr:word 64)n lo hi ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->hi<=w2n hp ->
has_word s(strlit "db")db ->has_word s(strlit "root_hash")hash ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->
exists bound kinds live root,ret=ValWord root /\allocated_through(w2n bound)(globals t) /\
witness_forest t bound lo hi kinds live /\witness_range_separated 0 (w2n hp)kinds live /\live_child live root /\
decoded_extras t live kinds /\separated_graph_paths t(w2n bound)live kinds /\path_cells_above t(w2n hp)live kinds.
Proof.
intros M Arena Order Db Extent Cap D Hash Run.
destruct(decide(ret=ValWord(n2w 0)))as[->|Nonzero].
- exists hp,(fun _=>hashed_block),(fun _=>False),(n2w 0).
split;[reflexivity|split;[exact(public_decoder_heap_floor s t hp fp sp _ M Arena Order Run)|]].
split;[|split;[intros node []|split;[now left|split;[split;[intros node []|intros node []]|split;[intros node []|intros node []]]]]].
split;[split;[intros node []|intros a b []]|split;[intros node []|intros node off []]].
- destruct(returned_witness_root_input s t db hash arr n lo hi ret
(proj1 M)D Hash(owned_witness_database_lookup s db arr n lo hi Db)Run Nonzero)
as(en & decoded & p & length & child & post & closed & Reach & DbWord & P & N & Low & High & Decode &
Frame & Nd & H & C & Mem & G & Tail & Memory & GlobalEnd).
pose proof(Frame hp fp sp M Arena Order)as Entry.
assert(Dbc:owned_witness_database en db arr n lo hi).
{ exact(rlp_frame_keeps_registered_database s en hp fp sp db arr n lo hi
(proj1 Arena)(proj1(proj2 Order))Extent Db Entry). }
destruct Entry as(Map & Ord & Pointers & _ & _).
destruct(witness_node_paths en decoded hp fp sp db arr p length n lo hi child
Map Pointers Ord Dbc Extent DbWord P N Low High Cap Decode)
as(next & kinds & live & root & -> & Ptrs & O & Forest & Sep & In & XT & PT & CA).
assert(Heap:heap_ptr_at post next)by(unfold heap_ptr_at;rewrite G;exact(proj1 Ptrs)).
assert(AtPost:witness_forest post next lo hi kinds live)by(unfold witness_forest;rewrite Mem;exact Forest).
assert(XP:decoded_extras post live kinds)by(unfold decoded_extras,witness_edges,slot_at in *;rewrite Mem;exact XT).
pose proof(root_hash_suffix_extras post closed next root hash lo hi kinds live ret
C Heap (proj1(proj2 O))Nd H In AtPost XP Tail)as XC.
destruct(returning_root_hash_suffix post closed next root hash lo hi kinds live ret
C Heap (proj1(proj2 O))Nd H In AtPost Tail)as(-> & End & Alloc).
exists next,kinds,live,root;split;[reflexivity|split;[rewrite GlobalEnd;exact Alloc|]].
split;[|split;[exact Sep|split;[exact In|split;[unfold decoded_extras,witness_edges,slot_at in *;rewrite Memory;exact XC|]]]].
2:{ destruct(evaluate_invariants _ _ _ _ Run)as(DomRun & _ & BeRun & _);destruct(evaluate_invariants _ _ _ _ Decode)as(Dd & _ & Bd0 & _).
pose proof(root_hash_suffix_frame post closed next root hash live _ C Heap(proj1(proj2 O))Nd H In Tail)as SF.
pose proof O as(_ & _ & _ & _ & _ & NAl & _).
split;[|apply(cells_hash_frame decoded t next(w2n hp)live kinds(proj1 Forest));[|exact CA];
intros a A Ch;rewrite Memory,<-Mem in Ch;destruct(SF a A Ch)as(Il & E);exists root;exact(conj Il E)].
apply(paths_hash_frame decoded t next live kinds(proj1 Forest)NAl);
[rewrite DomRun,Dd,(proj2 M),(proj2 Map);reflexivity|rewrite BeRun,Bd0,(reached_byte_order_rp _ _ _ _ Reach);reflexivity|
intros a A Ch;rewrite Memory,<-Mem in Ch;destruct(SF a A Ch)as(Il & E);exists root;exact(conj Il E)|exact PT]. }
unfold witness_forest;rewrite Memory;exact End.
Qed.
End QbUX.

Module QaHb.
Import Base.
Import words.
Import panSem.
Import QakJ QHf QaIy QIk QOK QQr QaG QbUX.
Open Scope N_scope.

Theorem protect_decoded_region {F}(s:state 64 F) (hp handle:word 64) lo end_ live kinds:
w2n handle<=w2n hp ->separated_graph_paths s(w2n handle)live kinds ->
path_cells_above s lo live kinds ->
witness_paths s(w2n hp)(OutsideInterval lo (w2n handle) end_)live kinds.
Proof.
intros Room Paths Above;split;[exact(paths_floor_up s _ _ live kinds Room Paths)|].
intros n In K key len P L a Cell;split;[exact(Above n In K key len P L a Cell)|left].
destruct(Paths n In K)as(k & l & P' & L' & Sl & _).
rewrite P in P';injection P' as <-;rewrite L in L';injection L' as <-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i & Bound & _);change(i<0)in Bound;lia|].
exact(nibble_cells_below key len _ a Fit(w2n_lt handle)Cell).
Qed.

Lemma region_path_address {F}(s:state 64 F) floor lo left_edge right_edge live kinds a:
witness_paths s floor(OutsideInterval lo left_edge right_edge)live kinds ->
witness_path_cells s live kinds a ->
lo<=w2n a /\(w2n a<left_edge \/right_edge<=w2n a).
Proof. intros(_ & Zone)(n & k & l & In & K & P & L & Cell);exact(Zone n In K k l P L a Cell). Qed.
End QaHb.

Module Qb86.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaii Qdcs QakJ Qbjv QaHb Qarb QaIy QIk QHf QJ Qaf QG QQ QvX Qms Qa0 QU QN QT QtF QOK Q2H.
Open Scope N_scope.

Lemma transport_path_region {F}(s t:state 64 F) floor next (hp:word 64) region live kinds more ks:
witness_paths s floor region live kinds ->path_fresh_floor region<=w2n hp ->
replay_path_origins s t hp live kinds more ks ->separated_graph_paths t next more ks ->
witness_paths t next region more ks.
Proof.
intros(_ & Before) Limit Origin Sep;split;[exact Sep|].
intros n In K key len P L a Cell.
assert(End:witness_path_cells t more ks a)by(exists n,key,len;auto).
destruct(Origin a End)as[(old & k & l & Was & Kind & Ptr & Len & At)|Fresh].
- exact(Before old Was Kind k l Ptr Len a At).
- apply path_allowed_fresh;lia.
Qed.
Theorem protected_key_binding {F}(start st before:state 64 F) handle hp out root sec live kinds vp vn region:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
has_word st(strlit "m")handle ->witness_path_graph_at st handle hp out root sec live kinds ->
setter_value hp handle kinds live vp vn ->witness_paths st(w2n hp)region live kinds ->
path_fresh_floor region<=w2n hp ->child_run setter_body st setter_root_site before ->
has_word before(strlit "m")handle /\exists next len,witness_path_graph_at before handle next out root sec live kinds /\
setter_value next handle kinds live vp vn /\
FLOOKUP(locals before)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len]) /\
path_fresh_floor region<=w2n hp /\aligned 3 hp /\graph_key_buffer before(w2n next)live kinds hp len /\
w2n hp<=w2n next /\witness_paths before(w2n next)region live kinds.
Proof.
intros M B Visit H G V Paths Room Child.
destruct(witness_key_binding_value start st before handle hp out root sec live kinds vp vn M B Visit H G V Child)
as(Handle & next & len & End & Value & Key & _ & Al & Buf & Grow & Origins).
split;[exact Handle|];exists next,len;split;[exact End|split;[exact Value|split;[exact Key|split;[exact Room|split;[exact Al|split;[exact Buf|]]]]]].
split;[exact Grow|];apply(transport_path_region st before _ _ hp region live kinds live kinds Paths Room Origins).
destruct End as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sep & _);exact Sep.
Qed.
End Qb86.

Module Qbmj.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qarb Qats Qa6M Qa4d QaY6 Qbfj Qbfk Qud QvE QQ4 Qh9 Q4a QabD Qu6 Qab Qad Q5I Q3Q Ql0 QAw Qom QaM4 QsH Qme QIk QOK Qanf.
 
Lemma slice_suffix_nibble {F}(s:state 64 F)(key len pl:word 64) floor:
floor<dimword 64 ->(len=n2w 0 \/nibble_slice s key len floor) ->w2n pl<=w2n len ->(len-pl)%w<>n2w 0 ->
exists i,i<16 /\w2n(byte_align(key+pl)%w)<floor /\eval s(LoadByte(panLang.Const(key+pl)%w))=Some(ValWord(n2w i)).
Proof.
intros Cap[Z|(Fit & Bytes)]Le Nz.
- subst len;exfalso;apply Nz;change(w2n(n2w 0:word 64))with 0 in Le;
assert(pl=n2w 0)by(rewrite <-(n2w_w2n pl);f_equal;lia);subst pl;word_ring.
- assert(Lt:w2n pl<w2n len).
{ destruct(N.eq_dec(w2n pl)(w2n len))as[E|E];[exfalso;apply Nz;assert(pl=len)by(rewrite <-(n2w_w2n pl),<-(n2w_w2n len),E;reflexivity);subst;word_ring|lia]. }
pose proof(Bytes(w2n pl)Lt)as B;rewrite n2w_w2n in B.
destruct(small_nibble_index s _ B)as(i & I & R);exists i;split;[exact I|split;[|exact R]].
unfold byte_align;rewrite w2n_align;change(w2n(key+pl)%w/8*8<floor).
assert(P:w2n(key+pl)%w=w2n key+w2n pl)by(rewrite <-(n2w_w2n pl);rewrite frame_slot_offset by lia;rewrite n2w_w2n;reflexivity).
rewrite P;pose proof(N.mul_div_le(w2n key+w2n pl)8 ltac:(lia));lia.
Qed.
Lemma witness_pool_same {F}(s t:state 64 F) h hp out sec live kinds:
memory t=memory s ->globals t=globals s ->witness_pool_at s h hp out sec live kinds ->witness_pool_at t h hp out sec live kinds.
Proof. intros Mem G P;unfold witness_pool_at,heap_ptr_at in *;rewrite Mem,G;exact P. Qed.
Lemma slice_same {F}(s t:state 64 F) key len floor:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->(len=n2w 0 \/nibble_slice s key len floor) ->(len=n2w 0 \/nibble_slice t key len floor).
Proof. intros Mem D Be;unfold nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Mem,D,Be;auto. Qed.
 


Lemma leaf_probe_shape:leaf_probe=If(Cmp asm.Equal(Var Local(strlit "el"))(Var Local(strlit "rl")))
(DecCall(strlit "eq")One(strlit "memeq")[Var Local(strlit "ek");Var Local(strlit "rk");Var Local(strlit "el")]
(If(Cmp asm.NotEqual(Var Local(strlit "eq"))(panLang.Const(n2w 0)))replace_leaf_payload panLang.Skip))panLang.Skip.
Proof. vm_compute;reflexivity. Qed.
 
End Qbmj.

Module Qbmk.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import alignment.
Import Qarb Qats Qa6M Qa4d QaY6 Qu6 QeB QkM QpJ Qad QacM QaWs QaZ.
Import Qbfj QakJ Qa97 QHf Qbfk Qaf.
 
Theorem witness_terminal_store_paths {F}(s t:state 64 F) h hp out sec live kinds node v vl vp vn lo:
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=branch_block ->
has_word s(strlit "br")node ->has_word s v vp ->has_word s vl vn ->witness_paths s(w2n hp)lo live kinds ->
evaluate(terminal_stores(strlit "br")v vl,s)=(None,t) ->witness_paths t(w2n hp)lo live kinds.
Proof.
intros Pool In Kn N Vp Vn Paths Run;pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
unfold terminal_stores in Run;destruct(seq_done _ _ _ _ Run)as(u & W1 & W2).
destruct(header_store s u (strlit "br") node 160 (Var Local v) vp N Vp W1) as(Lu & Gu & S1).
assert(Nu:has_word u(strlit "br")node) by(unfold has_word;rewrite Lu;exact N).
assert(Vu:has_word u vl vn) by(unfold has_word;rewrite Lu;exact Vn).
destruct(header_store u t (strlit "br") node 168 (Var Local vl) vn Nu Vu W2) as(Lt & Gt & S2).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
apply(witness_paths_node_writes s t hp node lo live kinds[160;168]Blocks In);[|exact D|exact Be| |exact Paths].
- intros o[<-|[<-|[]]];rewrite Kn;split;[cbn[trie_block_bytes];lia|intros[E|E];discriminate E|cbn[trie_block_bytes];lia|intros[E|E];discriminate E].
- intros a Ch;rewrite S2,S1 in Ch;destruct(decide _)as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|].
destruct(decide _)as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction].
Qed.
Theorem witness_split_attach_paths {F}(start s t:state 64 F) h hp out sec live kinds node lf k l v vl key len vp vn i lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(split_attach lf k l v vl)s ->
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=branch_block ->setter_value hp h kinds live vp vn ->
has_word s(strlit "br")node ->has_word s k key ->has_word s l len ->has_word s v vp ->has_word s vl vn ->
lf<>strlit "br" ->lf<>k ->w2n(byte_align key)<w2n hp ->i<16 ->
eval s(LoadByte(panLang.Const key))=Some(ValWord(n2w i)) ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds(key+n2w 1)%w(len-n2w 1)%w ->
evaluate(split_attach lf k l v vl,s)=(None,t) ->
witness_paths t(w2n(heap_next hp(n2w 64)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block).
Proof.
intros M B At Pool In Kn V Br K L Vp Vn FB FK KeyLow I Byte Paths Ks Run.
pose proof(normal_bind_clock _ _ _ _ _ _ _ Run)as Ck.
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & b & ls & sh & ret & z & u & Args & Look & Alloc & Write & ->).
assert(Enter:QJ.entry_call s(strlit "node_new_leaf")(split_leaf_args k l v vl)b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtLeaf.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn [split_leaf_args extra.OPT_MMAP eval] in Args;rewrite K,L,Vp,Vn in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Pc:witness_pool_at callee h hp out sec live kinds)by exact Pool.
assert(Hc:has_word callee(strlit "nib")(key+n2w 1)%w /\has_word callee(strlit "nlen")(len-n2w 1)%w /\
has_word callee(strlit "vptr")vp /\has_word callee(strlit "vlen")vn).
{ unfold callee,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3 & H4).
assert(Pac:witness_paths callee(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:witness_key_slice callee(w2n hp)lo live kinds(key+n2w 1)%w(len-n2w 1)%w)by exact Ks.
pose proof(witness_new_leaf_paths start callee z h hp out sec live kinds _ _ vp vn ret lo M B AtLeaf Pc V H1 H2 H3 H4 Pac Ksc Alloc)as Pz.
destruct(witness_pool_new_leaf start callee z h hp out sec live kinds _ _ vp vn ret M B AtLeaf Pc V H1 H2 H3 H4 Alloc)as(-> & G & Below & Pool').
set(entry:=set_var lf(ValWord hp)(set_locals(locals s)z))in Write.
assert(Nb:has_word entry(strlit "br")node)by(unfold entry;apply bind_other;[congruence|exact Br]).
assert(Kk:has_word entry k key)by(unfold entry;apply bind_other;[congruence|exact K]).
assert(Leaf:has_word entry lf hp)by apply bind_same.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz & _ & Bz & _).
assert(KeyByte:eval entry(LoadByte(panLang.Const key))=Some(ValWord(n2w i))).
{ rewrite(keep_split_byte s entry key Dz Bz);[exact Byte|change(memory z(byte_align key)=memory s(byte_align key));apply Below;exact KeyLow]. }
pose proof(split_slot_address entry _ _ node key i Nb Kk KeyByte) as Addr.
destruct(stored_word _ _ _ (Var Local lf) _ _ Addr Leaf Write) as (_ & Cell & Away).
destruct(evaluate_invariants _ _ _ _ Write)as(Dw & _ & Bw & _).
pose proof Pool' as(_ & _ & _ & _ & _ & _ & Blocks' & _).
assert(KsN:extended_kind kinds hp leaf_block node=branch_block).
{ pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _);pose proof(proj1 Blocks node In)as NF;pose proof(w2n_lt hp).
unfold extended_kind;destruct(decide(node=hp))as[->|_];[rewrite Kn in NF;cbn in NF;lia|exact Kn]. }
change(witness_paths u(w2n(heap_next hp(n2w 64)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block)).
assert(Pe:witness_paths entry(w2n(heap_next hp(n2w 64)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block))by exact Pz.
apply(witness_paths_node_writes entry u(heap_next hp(n2w 64))node lo _ _[32+i*8]Blocks'(or_introl In));[|exact Dw|exact Bw| |exact Pe].
- intros o[<-|[]];rewrite KsN;split;[cbn[trie_block_bytes];lia|intros[E|E];discriminate E].
- intros a Ch;destruct(decide(a=slot_address node i))as[->|Ne];[exists(32+i*8);split;[cbn;tauto|reflexivity]|exfalso;exact(Ch(Away a Ne))].
Qed.
Lemma word_pred_n2w(len:word 64):len<>n2w 0 ->(len-n2w 1)%w=n2w(w2n len-1).
Proof.
intros Nz;assert(P:1<=w2n len).
{ destruct(N.eq_dec(w2n len)0)as[E|E];[exfalso;apply Nz;rewrite <-(n2w_w2n len),E;reflexivity|lia]. }
assert(E:len=(n2w(w2n len-1)+n2w 1)%w)by(rewrite word_add_n2w;replace(w2n len-1+1)with(w2n len)by lia;rewrite n2w_w2n;reflexivity).
rewrite E at 1;word_ring.
Qed.
Definition witness_split_key {F}(s:state 64 F) floor lo live kinds k l:=exists key len,
has_word s k key /\has_word s l len /\witness_key_slice s floor lo live kinds key len.
 
Theorem witness_split_step_paths {F}(start s t:state 64 F)(h kb hp out sec:word 64) live kinds node lf k l v vl lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(split_step lf k l v vl)s ->
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=branch_block ->has_word s(strlit "br")node ->
lf<>strlit "br" ->lf<>k ->witness_split_input s h kb hp live kinds k l v vl ->w2n kb<=w2n hp ->
witness_paths s(w2n hp)lo live kinds ->witness_split_key s(w2n hp)lo live kinds k l ->
evaluate(split_step lf k l v vl,s)=(None,t) ->
exists next more ks,witness_pool_at t h next out sec more ks /\w2n hp<=w2n next /\
(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n /\ks n=kinds n) /\
locals t=locals s /\memaddrs t=memaddrs s /\be t=be s /\(forall a,w2n a<w2n node ->memory t a=memory s a) /\
witness_paths t(w2n next)lo more ks.
Proof.
intros M B At Pool In Kn Br FB FK(key & len & vp & vn & K & L & Vp & Vn & V & Key) KbHp Paths(key' & len' & K' & L' & Ks) Run.
assert(key'=key)as ->by(unfold has_word in K,K';rewrite K in K';injection K' as E;exact(eq_sym E)).
assert(len'=len)as ->by(unfold has_word in L,L';rewrite L in L';injection L' as E;exact(eq_sym E)).
pose proof(QeR.branch_guard s l len(n2w 0)L)as G.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as AtB.
unfold split_step in Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite take_true in Run by exact G.
destruct(witness_terminal_store s t h hp out sec live kinds node v vl vp vn Pool In Kn V Br Vp Vn Run)as(P & Lt & D & Be & Fr).
pose proof(witness_terminal_store_paths s t h hp out sec live kinds node v vl vp vn lo Pool In Kn Br Vp Vn Paths Run)as PT.
exists hp,live,kinds;split;[exact P|split;[lia|split;[intros n I;now left|split;[intros n I;auto|]]]].
exact(conj Lt(conj D(conj Be(conj Fr PT)))).
- rewrite take_false in Run by exact G.
assert(Z1:len<>n2w 0)by(intro E1;apply(proj2(bool_decide_spec _))in E1;congruence).
destruct(Key Z1)as(i & I & Low & Byte).
cbn in AtB.
pose proof(w2n_lt hp)as HpL.
assert(Ks1:witness_key_slice s(w2n hp)lo live kinds(key+n2w 1)%w(len-n2w 1)%w).
{ rewrite(word_pred_n2w len Z1).
apply witness_key_slice_suffix;[exact HpL|exact Ks|].
destruct(N.eq_dec(w2n len)0)as[E|E];[exfalso;apply Z1;rewrite <-(n2w_w2n len),E;reflexivity|lia]. }
destruct(witness_split_attach start s t h hp out sec live kinds node lf k l v vl key len vp vn i M B AtB Pool In Kn V Br K L Vp Vn FB FK(N.lt_le_trans _ _ _ Low KbHp)I Byte Run)
as(P & Lt & D & Be & Fr).
pose proof(witness_split_attach_paths start s t h hp out sec live kinds node lf k l v vl key len vp vn i lo M B AtB Pool In Kn V Br K L Vp Vn FB FK(N.lt_le_trans _ _ _ Low KbHp)I Byte Paths Ks1 Run)as PT.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
exists(heap_next hp(n2w 64)),(fun x=>live x \/x=hp),(extended_kind kinds hp leaf_block).
split;[exact P|split;[pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P))))))) hp(or_intror eq_refl));lia|]].
split;[intros n[I'| ->];[now left|right;lia]|].
split;[intros n I';split;[now left|unfold extended_kind;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I');pose proof(trie_minimum_block(kinds hp));lia|reflexivity]]|].
exact(conj Lt(conj D(conj Be(conj Fr PT)))).
Qed.
Theorem witness_split_body_paths {F}(start s t:state 64 F) h hp out sec live kinds ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->
witness_pool_at s h hp out sec live kinds ->
witness_split_input s h hp hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->
witness_split_input s h hp hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->
witness_paths s(w2n hp)lo live kinds ->
witness_split_key s(w2n hp)lo live kinds(strlit "k1")(strlit "l1") ->witness_split_key s(w2n hp)lo live kinds(strlit "k2")(strlit "l2") ->
evaluate(split_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\exists next more ks,witness_pool_at t h next out sec more ks /\more hp /\ks hp=branch_block /\
w2n hp<=w2n next /\(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n /\ks n=kinds n) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\witness_paths t(w2n next)lo more ks.
Proof.
intros M B At Pool First Second Paths(key1 & len1 & Kk1 & Ll1 & Sk1)(key2 & len2 & Kk2 & Ll2 & Sk2) Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Alloc & _ & Site & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Pe:witness_pool_at en h hp out sec live kinds)by exact Pool.
assert(Pa:witness_paths en(w2n hp)lo live kinds)by exact Paths.
destruct(node_alloc_site_heap start en (function_body guestFn_node_new_branch) M B eq_refl Enter) as(hq & Ptr & _ & _ & HAl0).
pose proof Pool as(Hp0 & _);unfold heap_ptr_at in Hp0;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp))in Hp0;rewrite Ptr in Hp0;injection Hp0 as Eq;subst hq.
pose proof(witness_new_branch_paths start en z h hp out sec live kinds val lo M B Enter Pe Pa Alloc)as PathsZ.
destruct(witness_pool_new_branch start en z h hp out sec live kinds val M B Enter Pe Alloc)as(-> & G0 & Below0 & Slots & Pool0).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz & _ & Bz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Loc:forall name w,name<>strlit "br" ->has_word s name w ->has_word entry name w).
{ intros name w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:has_word entry(strlit "br")hp) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=split_step (strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=split_step (strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u)) in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br"))))) entry) in Site.
destruct(returning_sequence one _ entry u ret eq_refl Tail) as(x & A & T1).
destruct(returning_sequence two _ x u ret eq_refl T1) as(y & B2 & End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _)) as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A)) as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _)) as At2.
set(h0:=heap_next hp(n2w 176))in *;set(live0:=fun n=>live n \/n=hp);set(ks0:=extended_kind kinds hp branch_block).
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof Pool0 as(_ & _ & _ & _ & _ & _ & Blocks0 & _).
assert(Room0:w2n hp+176<=w2n h0)by(pose proof(proj1 Blocks0 hp(or_intror eq_refl))as X;unfold ks0,extended_kind in X;destruct(decide _)as[_|No];[exact X|contradiction]).
assert(R0:live0 hp) by(right;reflexivity).
assert(T0:ks0 hp=branch_block) by(unfold ks0,extended_kind;destruct(decide _);congruence).
assert(Grow0:forall n,live0 n ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
assert(Same0:forall n,live n ->ks0 n=kinds n).
{ intros n I;unfold ks0,extended_kind;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]. }
assert(MemE:forall a,w2n a<w2n hp ->memory entry a=memory s a)by(intros a Lo;exact(Below0 a Lo)).
assert(F1:witness_split_input entry h hp h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ apply(witness_split_input_transport s entry h hp hp h0 live kinds live0 ks0 _ _ _ _ First);
[intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate|exact Dz|exact Bz|exact MemE|lia|exact Grow0|exact Same0]. }
assert(F2:witness_split_input entry h hp h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ apply(witness_split_input_transport s entry h hp hp h0 live kinds live0 ks0 _ _ _ _ Second);
[intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate|exact Dz|exact Bz|exact MemE|lia|exact Grow0|exact Same0]. }
assert(KS1:witness_split_key entry(w2n h0)lo live0 ks0(strlit "k1")(strlit "l1")).
{ exists key1,len1;split;[apply Loc;[discriminate|exact Kk1]|split;[apply Loc;[discriminate|exact Ll1]|]].
apply(witness_key_slice_grow s entry hp h0 lo live kinds live0 ks0 key1 len1 HAl0 ltac:(lia) Dz Bz);[intros a A0;apply MemE;lia|exact Grow0|exact Same0|exact Sk1]. }
assert(PE:witness_paths entry(w2n h0)lo live0 ks0)by exact PathsZ.
destruct(witness_split_step_paths start entry x h hp h0 out sec live0 ks0 hp _ _ _ _ _ lo M B At1 Pool0 R0 T0 Br ltac:(discriminate) ltac:(discriminate) F1 ltac:(lia) PE KS1 A)
as(h1 & live1 & ks1 & P1 & G1 & Grow1 & Old1 & L1 & D1 & Be1 & Fr1 & PX).
assert(Bx:has_word x(strlit "br")hp) by(unfold has_word;rewrite L1;exact Br).
assert(X2:witness_split_input x h hp h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ apply(witness_split_input_transport entry x h hp h0 h1 live0 ks0 live1 ks1 _ _ _ _ F2);
[intros name w _ W;unfold has_word;rewrite L1;exact W|exact D1|exact Be1|exact Fr1|exact G1|exact Grow1|intros n I;exact(proj2(Old1 n I))]. }
destruct(Old1 hp R0)as(R1 & T1').
assert(Grow01:forall n,live1 n ->live n \/w2n hp<=w2n n).
{ intros n I;destruct(Grow1 n I)as[I0|U];[destruct(Grow0 n I0)as[I1|U'];[now left|right;lia]|right;lia]. }
assert(Same01:forall n,live n ->ks1 n=kinds n)by(intros n I;rewrite(proj2(Old1 n(or_introl I)));exact(Same0 n I)).
assert(KS2:witness_split_key x(w2n h1)lo live1 ks1(strlit "k2")(strlit "l2")).
{ exists key2,len2;split;[unfold has_word;rewrite L1;apply Loc;[discriminate|exact Kk2]|split;[unfold has_word;rewrite L1;apply Loc;[discriminate|exact Ll2]|]].
apply(witness_key_slice_grow s x hp h1 lo live kinds live1 ks1 key2 len2 HAl0 ltac:(lia));
[rewrite D1;exact Dz|rewrite Be1;exact Bz|intros a A0;rewrite Fr1 by lia;apply MemE;lia|exact Grow01|exact Same01|exact Sk2]. }
destruct(witness_split_step_paths start x y h hp h1 out sec live1 ks1 hp _ _ _ _ _ lo M B At2 P1 R1 ltac:(rewrite T1';exact T0) Bx ltac:(discriminate) ltac:(discriminate) X2 ltac:(lia) PX KS2 B2)
as(h2 & live2 & ks2 & P2 & G2 & Grow2 & Old2 & L2 & D2 & Be2 & Fr2 & PY).
assert(By:has_word y(strlit "br")hp) by(unfold has_word;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite By in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
split;[reflexivity|exists h2,live2,ks2].
destruct(Old2 hp R1)as(R2 & T2).
split;[exact P2|split;[exact R2|split;[rewrite T2,T1';exact T0|split;[lia|split]]]].
- intros n I;destruct(Grow2 n I)as[I1|U];[destruct(Grow1 n I1)as[I0|U];[destruct I0 as[I0| ->];[now left|right;lia]|right;lia]|right;lia].
- split.
+ intros n I;destruct(Old2 n(proj1(Old1 n(or_introl I))))as(J & K2);split;[exact J|rewrite K2,(proj2(Old1 n(or_introl I)));exact(Same0 n I)].
+ split;[intros a Lo;change(memory y a=memory s a);rewrite Fr2 by exact Lo;rewrite Fr1 by exact Lo;exact(MemE a Lo)|exact PY].
Qed.
End Qbmk.

Module Qbjw.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD Q5I Q3Q Ql0 QAw Qom QaM4 QsH Qme QIk QOK Qanf.
Import Qbmj Qbmk QakJ Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL Qab QaQu Qa6 Qbfk Qbfj QaY6 QacM QaWs Qarb Qats Qa6M Qa4d Qu6 Qad.
Definition witness_grown_paths {F}(t:state 64 F)(h hp out sec:word 64) live kinds r lo:=exists hp' more ks,
witness_pool_at t h hp' out sec more ks /\live_child more r /\w2n hp<=w2n hp' /\
(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n /\ks n=kinds n) /\witness_paths t(w2n hp')lo more ks.
Lemma witness_grown_paths_refl {F}(t:state 64 F) h hp out sec live kinds r lo:
witness_pool_at t h hp out sec live kinds ->live_child live r ->witness_paths t(w2n hp)lo live kinds ->witness_grown_paths t h hp out sec live kinds r lo.
Proof. intros P R W;exists hp,live,kinds;split;[exact P|split;[exact R|split;[lia|split;[intros;now left|split;[intros;auto|exact W]]]]]. Qed.
Lemma witness_grown_paths_trans {F}(t:state 64 F) h hp hp1 out sec live kinds live1 kinds1 r lo:
w2n hp<=w2n hp1 ->(forall n,live1 n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->live1 n /\kinds1 n=kinds n) ->
witness_grown_paths t h hp1 out sec live1 kinds1 r lo ->witness_grown_paths t h hp out sec live kinds r lo.
Proof.
intros G1 Up1 Old1(hp' & more & ks & P & R & G & Up & Old & W);exists hp',more,ks;split;[exact P|split;[exact R|split;[lia|split]]].
- intros n Mn;destruct(Up n Mn)as[I|U];[destruct(Up1 n I)as[J|U'];[now left|right;lia]|right;lia].
- split;[|exact W].
intros n I;destruct(Old1 n I)as(I1 & K1);destruct(Old n I1)as(I2 & K2);split;[exact I2|rewrite K2,K1;reflexivity].
Qed.
Lemma witness_paths_same {F}(s t:state 64 F) floor lo live kinds:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->witness_paths s floor lo live kinds ->witness_paths t floor lo live kinds.
Proof. intros Mem D Be;unfold witness_paths,separated_graph_paths,path_cells_above,nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Mem,D,Be;auto. Qed.
Lemma witness_key_slice_same {F}(s t:state 64 F) floor lo live kinds key len:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->witness_key_slice s floor lo live kinds key len ->witness_key_slice t floor lo live kinds key len.
Proof. intros Mem D Be;unfold witness_key_slice,nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Mem,D,Be;auto. Qed.
Lemma word_sub_n2w(a b:word 64):w2n b<=w2n a ->(a-b)%w=n2w(w2n a-w2n b).
Proof.
intros Le;assert(E:a=(n2w(w2n a-w2n b)+b)%w)by(rewrite <-(n2w_w2n b) at 2;rewrite word_add_n2w;replace(w2n a-w2n b+w2n b)with(w2n a)by lia;rewrite n2w_w2n;reflexivity).
rewrite E at 1;word_ring.
Qed.
Theorem witness_tail_extension_paths {F}(start s t:state 64 F) h hp out sec live kinds x y z nib len child ret lo:
let call:=panLang.Call None(strlit "node_new_ext")[x;y;z] in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->
witness_pool_at s h hp out sec live kinds ->live_child live child ->
eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds nib len ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\w2n hp<=w2n r /\witness_grown_paths t h hp out sec live kinds r lo.
Proof.
intros call M B At Pool Ch X Y Z Paths Ks E.
destruct(evaluate_invariants _ _ _ _ E)as(DE & _ & BeE & _).
destruct(returning_tail_data s t _ _ ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
cbn [extra.OPT_MMAP] in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Cn).
assert(Pe:witness_pool_at entry h hp out sec live kinds)by exact Pool.
assert(Pa:witness_paths entry(w2n hp)lo live kinds)by exact Paths.
assert(Ka:witness_key_slice entry(w2n hp)lo live kinds nib len)by exact Ks.
pose proof(witness_new_ext_paths start entry u h hp out sec live kinds nib len child ret lo M B Site Pe Ch N Len Cn Pa Ka Run)as PU.
destruct(evaluate_invariants _ _ _ _ Run)as(DR & _ & BeR & _).
destruct(witness_pool_new_ext start entry u h hp out sec live kinds nib len child ret M B Site Pe Ch N Len Cn Run)as(-> & _ & _ & Pu).
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
exists hp;split;[reflexivity|split;[lia|]].
exists(heap_next hp(n2w 56)),(fun x=>live x \/x=hp),(extended_kind kinds hp extension_block).
split;[unfold witness_pool_at,heap_ptr_at in *;rewrite(f_equal fst MG:memory t=memory u),(f_equal snd MG:globals t=globals u);exact Pu|].
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pu))))))) hp(or_intror eq_refl))as Fit.
split;[right;right;reflexivity|split;[lia|split;[intros n[I| ->];[now left|right;lia]|]]].
split;[intros n I;split;[now left|unfold extended_kind;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]]|].
apply(witness_paths_same u t _ _ _ _(f_equal fst MG:memory t=memory u));[rewrite DE,DR;reflexivity|rewrite BeE,BeR;reflexivity|exact PU].
Qed.
Theorem witness_leaf_split_end_paths {F}(start s t:state 64 F) h hp out sec live kinds nib pl br ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start leaf_split_end s ->
witness_pool_at s h hp out sec live kinds ->live br ->
has_word s(strlit "ek")nib ->has_word s(strlit "pl")pl ->has_word s(strlit "br")br ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds nib pl ->
evaluate(leaf_split_end,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\(r=br \/w2n hp<=w2n r) /\witness_grown_paths t h hp out sec live kinds r lo.
Proof.
intros M B At Pool In X Y Z Paths Ks E.
let p:=eval hnf in leaf_split_end in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k) end.
change(evaluate(Seq(If guard call panLang.Skip) last,s)=(Some(panSem.Return ret),t)) in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\(r=br \/w2n hp<=w2n r) /\witness_grown_paths t h hp out sec live kinds r lo).
{ intro R;destruct(encoding_return s t (Var Local(strlit "br")) br ret Z R) as(-> & ->);exists br;split;[reflexivity|split;[now left|]].
apply witness_grown_paths_refl;[exact Pool|now right|exact Paths]. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn [evaluate_body] in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Choice;cbn [evaluate_body] in Choice.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run (If guard call panLang.Skip)last s)) as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G)) as Side.
destruct(negb _) eqn:Sel in Choice,Side.
- destruct(tail_or_next s t guard (strlit "node_new_ext") _ last ret E) as[Tail|R];[|now apply Direct].
destruct(witness_tail_extension_paths start s t h hp out sec live kinds _ _ _ nib pl br ret lo M B Side Pool(or_intror In)X Y Z Paths Ks Tail)as(r & Rr & Hr & Gr);exists r;exact(conj Rr(conj(or_intror Hr)Gr)).
- rewrite(evaluate_eqn panLang.Skip) in Choice;exact(Direct Choice).
Qed.
Theorem witness_leaf_split_bind_paths {F}(start s t:state 64 F) h hp out sec live kinds node ek el rk rl pl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start leaf_split_bind s ->
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=leaf_block ->
has_word s(strlit "node")node ->has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->
has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "pl")pl ->
has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->setter_value hp h kinds live vp vn ->
((el-pl)%w<>n2w 0 ->exists i,i<16 /\w2n(byte_align(ek+pl)%w)<w2n hp /\eval s(LoadByte(panLang.Const(ek+pl)%w))=Some(ValWord(n2w i))) ->
((rl-pl)%w<>n2w 0 ->exists i,i<16 /\w2n(byte_align(rk+pl)%w)<w2n hp /\eval s(LoadByte(panLang.Const(rk+pl)%w))=Some(ValWord(n2w i))) ->
aligned 3 hp ->witness_paths s(w2n hp)lo live kinds ->
witness_key_slice s(w2n hp)lo live kinds ek el ->witness_key_slice s(w2n hp)lo live kinds rk rl ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
evaluate(leaf_split_bind,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\w2n hp<=w2n r /\witness_grown_paths t h hp out sec live kinds r lo.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Pl Vp Vn V Key1 Key2 HAl Paths KsE KsR Le1 Le2 E.
pose proof(w2n_lt hp)as HpL.
pose proof(path_mapped _ _ _ _ M At) as Ms.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
pose proof Mem as((_ & Values & _) & _).
destruct(Values node 48 In ltac:(rewrite Kn;reflexivity))as(D48 & D56 & _).
pose proof(pool_value_setter h hp kinds live(memory s)node 48 Mem In ltac:(rewrite Kn;reflexivity))as V1.
let p:=eval hnf in leaf_split_bind in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args) end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es leaf_split_end,s)=(Some(panSem.Return ret),t)) in E.
pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E) as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & u & Args & L & Run & End & ->).
assert(Enter:QJ.entry_call s(strlit "_create_branch_from_two_leaves")es pc ls rt) by(exists vs;split;[exact Args|split;[exact L|lia]]).
assert(AtB:reached QG.entry_call start pc(set_locals ls(dec_clock s))) by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Enter]).
assert(D:FLOOKUP guest_table(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One))) by(vm_compute;reflexivity).
assert(L48:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]))=Some(ValWord(theWord(memory s(node+n2w 48)%w))))
by(apply load_field_word;[exact N|rewrite(proj2 Ms);exact D48]).
assert(L56:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 56)]))=Some(ValWord(theWord(memory s(node+n2w 56)%w))))
by(apply load_field_word;[exact N|rewrite(proj2 Ms);exact D56]).
unfold es in Args;cbn [extra.OPT_MMAP] in Args;rewrite L48,L56 in Args;cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Pc:witness_pool_at callee h hp out sec live kinds)by exact Pool.
assert(I1:witness_split_input callee h hp hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,(theWord(memory s(node+n2w 48)%w)),(theWord(memory s(node+n2w 56)%w)).
unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[change(56)with(48+8);exact V1|exact Key1]. }
assert(I2:witness_split_input callee h hp hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,vp,vn.
unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[exact V|exact Key2]. }
assert(SK1:witness_split_key callee(w2n hp)lo live kinds(strlit "k1")(strlit "l1")).
{ exists(ek+pl)%w,(el-pl)%w;split;[unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(word_sub_n2w el pl Le1);rewrite <-(n2w_w2n pl) at 1;exact(witness_key_slice_suffix s _ lo live kinds ek el(w2n pl)HpL KsE Le1). }
assert(SK2:witness_split_key callee(w2n hp)lo live kinds(strlit "k2")(strlit "l2")).
{ exists(rk+pl)%w,(rl-pl)%w;split;[unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(word_sub_n2w rl pl Le2);rewrite <-(n2w_w2n pl) at 1;exact(witness_key_slice_suffix s _ lo live kinds rk rl(w2n pl)HpL KsR Le2). }
assert(Pac:witness_paths callee(w2n hp)lo live kinds)by exact Paths.
destruct(witness_split_body_paths start callee z h hp out sec live kinds v lo M B AtB Pc I1 I2 Pac SK1 SK2 Run)
as(-> & next & more & ks & P & R & T & G & Up & Old & Frz & PZ).
destruct(evaluate_invariants _ _ _ _ Run)as(DZ & _ & BZ & _).
lazymatch type of End with evaluate(_,?state)=_=>set(en:=state) in * end.
assert(Site:reached QG.entry_call start leaf_split_end en).
{ eapply reached_child;[exact At|eapply continuation_run;[exact Enter|exact Run|reflexivity|reflexivity]]. }
assert(Ls:has_word en(strlit "ek")ek /\has_word en(strlit "pl")pl /\has_word en(strlit "br")hp).
{ unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Ls as(A & Pq & C).
assert(Pen:witness_pool_at en h next out sec more ks)by exact P.
assert(PE:witness_paths en(w2n next)lo more ks)by exact PZ.
assert(KE:witness_key_slice en(w2n next)lo more ks ek pl).
{ change(witness_key_slice z(w2n next)lo more ks ek pl).
apply(witness_key_slice_grow callee z hp next lo live kinds more ks ek pl HAl G DZ BZ);
[intros a A0;apply Frz;lia|exact Up|intros n I;exact(proj2(Old n I))|exact(witness_key_slice_prefix s _ lo live kinds ek el pl KsE Le1)]. }
destruct(witness_leaf_split_end_paths start en u h next out sec more ks ek pl hp ret lo M B Site Pen R A Pq C PE KE End)as(r & -> & Fr & Gr).
exists r;split;[reflexivity|split;[destruct Fr as[->|Fr];lia|]].
exact(witness_grown_paths_trans u h hp next out sec live kinds more ks r lo G Up Old Gr).
Qed.
Theorem witness_leaf_split_prefix_paths {F}(start s t:state 64 F) h hp out sec live kinds node ek el rk rl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start leaf_split_prefix s ->
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=leaf_block ->
has_word s(strlit "node")node ->has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->
has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->setter_value hp h kinds live vp vn ->
aligned 3 hp ->witness_paths s(w2n hp)lo live kinds ->
witness_key_slice s(w2n hp)lo live kinds ek el ->witness_key_slice s(w2n hp)lo live kinds rk rl ->
evaluate(leaf_split_prefix,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\w2n hp<=w2n r /\witness_grown_paths t h hp out sec live kinds r lo.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Vp Vn V HAl Paths KsE KsR E.
pose proof KsE as(Old & _);pose proof KsR as(Incoming & _).
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
pose proof(path_code _ _ (proj1 M) _ _ At) as C;rewrite C in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Run) as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Q3Q.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Al:has_word en(strlit "al")el /\has_word en(strlit "bl")rl) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(common_prefix_length_bound en z el rl val C (proj1 Al)(proj2 Al) Run) as(pl & -> & B1 & B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
pose proof(evaluate_invariants _ _ _ _ Run) as(D & _ & BE & _).
assert(Mem:memory after=memory s)by exact(f_equal fst Obs).
assert(G:globals after=globals s)by exact(f_equal snd Obs).
assert(Pa:witness_pool_at after h hp out sec live kinds)by exact(witness_pool_same s after h hp out sec live kinds Mem G Pool).
pose proof(slice_same s after ek el(w2n hp)Mem D BE Old)as OldA.
pose proof(slice_same s after rk rl(w2n hp)Mem D BE Incoming)as IncA.
pose proof(w2n_lt hp)as HpL.
assert(Lw:forall k w,k<>strlit "pl" ->has_word s k w ->has_word after k w).
{ intros k w Ne W;unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W. }
pose proof(witness_paths_same s after _ _ _ _ Mem D BE Paths)as PA.
pose proof(witness_key_slice_same s after _ _ _ _ _ _ Mem D BE KsE)as KA.
pose proof(witness_key_slice_same s after _ _ _ _ _ _ Mem D BE KsR)as RA.
apply(witness_leaf_split_bind_paths start after u h hp out sec live kinds node ek el rk rl pl vp vn ret lo M B Site Pa In Kn);
try(apply Lw;[discriminate 1|assumption]).
- unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact V.
- intros Nz;exact(slice_suffix_nibble after ek el pl(w2n hp)HpL OldA B1 Nz).
- intros Nz;exact(slice_suffix_nibble after rk rl pl(w2n hp)HpL IncA B2 Nz).
- exact HAl.
- exact PA.
- exact KA.
- exact RA.
- exact B1.
- exact B2.
- exact End.
Qed.
Lemma replace_leaf_payload_writes {F}(s t:state 64 F) n ptr len ret:
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(replace_leaf_payload,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\be t=be s /\forall a,memory t a<>memory s a ->a=(n+n2w 48)%w \/a=(n+n2w 56)%w.
Proof.
intros N P L E;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Be & _);split;[exact D|split;[exact Be|]].
unfold replace_leaf_payload in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q s t ret eq_refl E) as(u & W1 & Rest) end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q u t ret eq_refl Rest) as(v & W2 & End) end.
destruct(header_store s u (strlit "node") n 48 (Var Local(strlit "vptr")) ptr N P W1) as(Loc1 & G1 & S1).
assert(Nu:has_word u(strlit "node")n) by(unfold has_word;rewrite Loc1;exact N).
assert(Lu:has_word u(strlit "vlen")len) by(unfold has_word;rewrite Loc1;exact L).
destruct(header_store u v (strlit "node") n 56 (Var Local(strlit "vlen")) len Nu Lu W2) as(Loc2 & G2 & S2).
assert(Nv:has_word v(strlit "node")n) by(unfold has_word;rewrite Loc2;exact Nu).
destruct(encoding_return v _ (Var Local(strlit "node"))n ret Nv End) as(-> & ->).
intros a Ch;change(memory v a<>memory s a)in Ch;rewrite S2,S1 in Ch.
destruct(decide(a=(n+n2w 56)%w))as[->|_];[now right|];destruct(decide(a=(n+n2w 48)%w))as[->|_];[now left|contradiction].
Qed.
Theorem witness_insert_into_leaf_paths {F}(start s t:state 64 F) h hp out sec live kinds node rk rl ptr len ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn__insert_into_leaf)s ->
witness_setter_at s h ptr len hp out sec live kinds ->live node ->kinds node=leaf_block ->
aligned 3 hp ->witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds rk rl ->
has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\(r=node \/w2n hp<=w2n r) /\witness_grown_paths t h hp out sec live kinds r lo.
Proof.
intros M B At St In Kn HAl WP KsR N Rk Rl P L E.
pose proof(proj1(witness_setter_at_pool s h ptr len hp out sec live kinds)St)as(Pool & V).
destruct(witness_paths_slice s(w2n hp)lo live kinds node WP In ltac:(left;exact Kn))as(ek & el & K & Lk & KsE).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(v & u & A & _ & At1 & E1 & ->).
pose proof(node_field_value s node 32 ek v N K A) as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1) as(v & z & A2 & _ & Site & Run & ->).
pose proof(node_field_value a node 40 el v Na Lk A2) as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x) in * end.
assert(Ls:has_word en(strlit "node")node /\has_word en(strlit "ek")ek /\has_word en(strlit "el")el /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")len).
{ unfold en,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd & Ek & El & X & Y & Pv & Ln).
change(evaluate(Seq leaf_probe leaf_split_prefix,en)=(Some(panSem.Return ret),z)) in Run.
change(reached QG.entry_call start(Seq leaf_probe leaf_split_prefix)en) in Site.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
assert(Sen:witness_setter_at en h ptr len hp out sec live kinds)by exact St.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(leaf_probe,en)) as[[r|]mid] eqn:Probe.
- injection Run as -> <-.
rewrite leaf_probe_shape in Probe;apply returned_if_yes in Probe.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Probe) as(vs & pc & ls & rt & vq & z' & u' & Args & Look & Compare & Tail & ->).
apply returned_if_yes in Tail;rewrite C in Look.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls rt Look (set_locals ls(dec_clock en))z' _ C Compare) as Obs.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in * end.
assert(Wl:forall k w,k<>strlit "eq" ->has_word en k w ->has_word entry k w).
{ intros k w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Se:witness_setter_at entry h ptr len hp out sec live kinds).
{ unfold witness_setter_at,heap_ptr_at in *;rewrite(f_equal fst Obs:memory entry=memory en),(f_equal snd Obs:globals entry=globals en);exact Sen. }
assert(WN:has_word entry(strlit "node")node)by(apply Wl;[discriminate|exact Nd]).
assert(WPv:has_word entry(strlit "vptr")ptr)by(apply Wl;[discriminate|exact Pv]).
assert(WL:has_word entry(strlit "vlen")len)by(apply Wl;[discriminate|exact Ln]).
destruct(replace_leaf_payload_writes entry u' node ptr len ret WN WPv WL Tail)as(Dt & Bt & Wt).
destruct(witness_setter_matched_leaf entry u' h ptr len hp out sec live kinds node ret Se In Kn
WN WPv WL Tail)as(-> & Su & _).
exists node;split;[reflexivity|split;[now left|]].
apply witness_grown_paths_refl;[exact(proj1(proj1(witness_setter_at_pool _ h ptr len hp out sec live kinds)Su))|now right|].
destruct(evaluate_invariants _ _ _ _ Compare)as(Dc & _ & Bc & _).
pose proof St as(_ & _ & _ & _ & _ & _ & Blocks & _).
assert(PEn:witness_paths entry(w2n hp)lo live kinds).
{ apply(witness_paths_same en entry _ _ _ _(f_equal fst Obs:memory entry=memory en));[exact Dc|exact Bc|exact WP]. }
apply(witness_paths_node_writes entry u' hp node lo live kinds[48;56]Blocks In);[|exact Dt|exact Bt| |exact PEn].
+ intros o[<-|[<-|[]]];rewrite Kn;split;cbn[trie_block_bytes];try lia;intros _;split;discriminate.
+ intros a0 Ch;destruct(Wt a0 Ch)as[->| ->];[exists 48|exists 56];split;cbn;tauto.
- destruct(continuing_leaf_probe en mid C Probe) as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe) as(D & _ & BE & _).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe)) as Next.
assert(Pm:witness_pool_at mid h hp out sec live kinds)by(apply(witness_pool_same en mid h hp out sec live kinds Mem G);exact Pool).
refine(match witness_leaf_split_prefix_paths start mid z h hp out sec live kinds node ek el rk rl ptr len ret lo M B Next Pm In Kn _ _ _ _ _ _ _ _ _ _ _ _ _ with ex_intro _ r(conj Rr(conj Hr Gr))=>ex_intro _ r(conj Rr(conj(or_intror Hr)Gr))end);
try(unfold has_word;rewrite Loc;assumption).
+ exact V.
+ exact HAl.
+ exact(witness_paths_same en mid _ _ _ _ Mem D BE WP).
+ exact(witness_key_slice_same en mid _ _ _ _ _ _ Mem D BE KsE).
+ exact(witness_key_slice_same en mid _ _ _ _ _ _ Mem D BE KsR).
+ exact Run.
Qed.
End Qbjw.

Module Qbml.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD Q5I Q3Q Ql0 QAw Qom QaM4 QsH Qme QIk QOK Qanf.
Import Qbmj QakJ Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL Qab QaQu Qa6 Qbfk Qbfj QaY6 QacM QaWs Qarb Qats Qa6M Qa4d Qu6 Qad.
Import Qbjw Q5h QUk Qbho Qa96 Qbmk.
 
Definition slot_expr(brn:mlstring)(ie:exp 64):exp 64:=Op asm.Add[Var Local brn;panLang.Const(n2w 32);Panop Mul[ie;panLang.Const(n2w 8)]].
Lemma slot_expr_address {F}(s:state 64 F) brn ie node i:
has_word s brn node ->eval s ie=Some(ValWord(n2w i)) ->eval s(slot_expr brn ie)=Some(ValWord(slot_address node i)).
Proof.
intros B R;unfold slot_expr;cbn [eval extra.OPT_MMAP];rewrite B,R.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Theorem witness_slot_store {F}(s t:state 64 F) h hp out sec live kinds node brn ie cn c i lo:
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=branch_block ->i<16 ->
has_word s brn node ->eval s ie=Some(ValWord(n2w i)) ->has_word s cn c ->live_child live c ->c<>node ->
witness_paths s(w2n hp)lo live kinds ->
evaluate(panLang.Store(slot_expr brn ie)(Var Local cn),s)=(None,t) ->
witness_pool_at t h hp out sec live kinds /\witness_paths t(w2n hp)lo live kinds /\locals t=locals s /\
memaddrs t=memaddrs s /\be t=be s /\(forall a,a<>slot_address node i ->memory t a=memory s a).
Proof.
intros Pool In Kn I Br Ie Cn Ch Ne Paths Run.
pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
pose proof(slot_expr_address s brn ie node i Br Ie)as Addr.
destruct(stored_word _ _ _ (Var Local cn) _ _ Addr Cn Run) as (_ & Cell & Away).
destruct(store_keeps_bindings _ _ _ _ Run) as (Loc & Gl).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
assert(MemT:forall a,memory t a=if decide(a=slot_address node i) then panSem.Word c else memory s a).
{ intros a;destruct(decide _)as[->|Na];[exact Cell|exact(Away a Na)]. }
split;[|split;[|split;[exact Loc|split;[exact D|split;[exact Be|intros a Na;exact(Away a Na)]]]]].
- apply(witness_pool_transfer s t h hp out sec live kinds Pool Gl).
+ exact(witness_memory_branch_slot h hp kinds live node i c(memory s)(memory t)Blocks In Kn I Ch Ne Mem MemT).
+ apply Away;unfold slot_address;intro E;apply(handle_word_apart h hp node kinds live(32+i*8)Blocks In(Ap node In)Room);
[rewrite Kn;cbn[trie_block_bytes];lia|exact E].
- apply(witness_paths_node_writes s t hp node lo live kinds[32+i*8]Blocks In);[|exact D|exact Be| |exact Paths].
+ intros o[<-|[]];rewrite Kn;split;[cbn[trie_block_bytes];lia|intros[E|E];discriminate E].
+ intros a Chg;rewrite MemT in Chg;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction].
Qed.


Lemma loadbyte_sum {F}(s:state 64 F) a b x y:
has_word s a x ->has_word s b y ->eval s(LoadByte(Op asm.Add[Var Local a;Var Local b]))=eval s(LoadByte(panLang.Const(x+y)%w)).
Proof. intros X Y;cbn[eval extra.OPT_MMAP];rewrite X,Y;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Definition ext_store(ie:exp 64)(cn:string):prog 64:=panLang.Store(slot_expr(strlit "br")ie)(Var Local(strlit cn)).
Definition ext_A:prog 64:=If(Cmp asm.Equal(Var Local(strlit "sal"))(panLang.Const(n2w 1)))
(ext_store(LoadByte(Op asm.Add[Var Local(strlit "seg");Var Local(strlit "pl")]))"child")panLang.Skip.
Definition ext_B:prog 64:=If(Cmp asm.Lower(panLang.Const(n2w 1))(Var Local(strlit "sal")))
(DecCall(strlit "ex")One(strlit "node_new_ext")[Op asm.Add[Var Local(strlit "seg");Var Local(strlit "pl");panLang.Const(n2w 1)];
Op asm.Sub[Var Local(strlit "sal");panLang.Const(n2w 1)];Var Local(strlit "child")]
(ext_store(LoadByte(Op asm.Add[Var Local(strlit "seg");Var Local(strlit "pl")]))"ex"))panLang.Skip.
Definition ext_leaf:prog 64:=DecCall(strlit "lf")One(strlit "node_new_leaf")[Op asm.Add[Var Local(strlit "rk");Var Local(strlit "pl");panLang.Const(n2w 1)];
Op asm.Sub[Var Local(strlit "kal");panLang.Const(n2w 1)];Var Local(strlit "vptr");Var Local(strlit "vlen")](ext_store(Var Local(strlit "idx"))"lf").
Definition ext_guard:prog 64:=If(Cmp asm.NotEqual(panLang.Load One(slot_expr(strlit "br")(Var Local(strlit "idx"))))(panLang.Const(n2w 0)))
(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 11)])panLang.Skip.
Definition ext_C:prog 64:=If(Cmp asm.Equal(Var Local(strlit "kal"))(panLang.Const(n2w 0)))(terminal_stores(strlit "br")(strlit "vptr")(strlit "vlen"))
(Dec(strlit "idx")One(LoadByte(Op asm.Add[Var Local(strlit "rk");Var Local(strlit "pl")]))(Seq ext_guard ext_leaf)).
Definition ext_tail:prog 64:=Dec(strlit "kal")One(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])(Seq ext_C(panLang.Return(Var Local(strlit "br")))).
Definition ext_after_branch:prog 64:=Dec(strlit "sal")One(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])(Seq ext_A(Seq ext_B ext_tail)).
Definition split_ext_body:prog 64:=
Dec(strlit "seg")One(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32)]))
(Dec(strlit "sl")One(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 40)]))
(Dec(strlit "child")One(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]))
(DecCall(strlit "br")One(strlit "node_new_branch")[]ext_after_branch))).
Lemma split_ext_shape:function_body guestFn__split_extension=split_ext_body.
Proof. vm_compute;reflexivity. Qed.
Lemma suffix_words(rk pl rl:word 64):w2n pl<w2n rl ->
(rk+(pl+n2w 1))%w=(rk+n2w(w2n pl+1))%w /\((rl-pl)-n2w 1)%w=n2w(w2n rl-(w2n pl+1)).
Proof.
intros Lt;split;[rewrite <-(n2w_w2n pl) at 1;rewrite word_add_n2w;reflexivity|].
rewrite(word_sub_n2w rl pl ltac:(lia)).
rewrite(word_sub_n2w(n2w(w2n rl-w2n pl))(n2w 1));rewrite !w2n_n2w,!N.mod_small;try(pose proof(w2n_lt rl);change(dimword 64)with 18446744073709551616 in *;lia).
f_equal;lia.
Qed.
 
Theorem witness_ext_C {F}(start s t:state 64 F) h hp out sec live kinds br rk rl pl vp vn lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ext_C s ->
witness_pool_at s h hp out sec live kinds ->live br ->kinds br=branch_block ->setter_value hp h kinds live vp vn ->
has_word s(strlit "br")br ->has_word s(strlit "rk")rk ->has_word s(strlit "pl")pl ->has_word s(strlit "kal")(rl-pl)%w ->
has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->w2n pl<=w2n rl ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds rk rl ->
evaluate(ext_C,s)=(None,t) ->
exists next more ks,witness_pool_at t h next out sec more ks /\w2n hp<=w2n next /\
(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n /\ks n=kinds n) /\witness_paths t(w2n next)lo more ks /\
(forall k w,k<>strlit "idx" ->k<>strlit "lf" ->has_word s k w ->has_word t k w) /\
memaddrs t=memaddrs s /\be t=be s /\(forall a,w2n a<w2n br ->memory t a=memory s a).
Proof.
intros M B At Pool In Kn V Br Rk Pl Kal Vp Vn Le Paths Ks Run.
pose proof(QeR.branch_guard s _ _(n2w 0)Kal)as G.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as AtB.
pose proof(w2n_lt hp)as HpL.
unfold ext_C in Run.
destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Z.
- rewrite take_true in Run by exact G.
destruct(witness_terminal_store s t h hp out sec live kinds br _ _ vp vn Pool In Kn V Br Vp Vn Run)as(P & Lt & D & Be & FrT).
pose proof(witness_terminal_store_paths s t h hp out sec live kinds br _ _ vp vn lo Pool In Kn Br Vp Vn Paths Run)as PT.
exists hp,live,kinds;split;[exact P|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact PT|]]]]].
split;[intros k w _ _ W;unfold has_word;rewrite Lt;exact W|exact(conj D(conj Be FrT))].
- rewrite take_false in Run by exact G.
cbn in AtB.
assert(Z1:(rl-pl)%w<>n2w 0)by(intro E1;apply(proj2(bool_decide_spec _))in E1;congruence).
assert(Lt:w2n pl<w2n rl).
{ destruct(N.eq_dec(w2n pl)(w2n rl))as[E|E];[exfalso;apply Z1;assert(pl=rl)as ->by(rewrite <-(n2w_w2n pl),<-(n2w_w2n rl),E;reflexivity);word_ring|lia]. }
pose proof Ks as(Sl & _).
destruct(slice_suffix_nibble s rk rl pl(w2n hp)HpL Sl Le Z1)as(i & I & Low & Byte).
destruct(normal_decl _ _ _ _ _ _ Run)as(vi & u & Vi & Body & ->).
rewrite(loadbyte_sum s _ _ rk pl Rk Pl),Byte in Vi;injection Vi as <-.
set(s1:=set_var(strlit "idx")(ValWord(n2w i))s)in Body.
pose proof(reached_child _ _ _ _ _ _ AtB(dec_run _ _ _ _ s _ ltac:(rewrite(loadbyte_sum s _ _ rk pl Rk Pl);exact Byte)eq_refl))as At1.
destruct(seq_done _ _ _ _ Body)as(u1 & Guard & Leaf).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(mpt_fail_guard _ _ s1 u1 C Guard)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Guard))as AtL.
assert(W1:forall k w,k<>strlit "idx" ->has_word s k w ->has_word s1 k w)by(intros k w Ne W;unfold s1;apply bind_other;[congruence|exact W]).
pose proof(normal_bind_clock _ _ _ _ _ _ _ Leaf)as Ck.
destruct(normal_bind _ _ _ _ _ _ _ Leaf) as (vs & b & ls & sh & ret & z & u2 & Args & Look & Alloc & Write & ->).
assert(Enter:QJ.entry_call s1(strlit "node_new_leaf")_ b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ AtL(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtLeaf.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
assert(Rk1:has_word s1(strlit "rk")rk)by(apply W1;[discriminate|exact Rk]).
assert(Pl1:has_word s1(strlit "pl")pl)by(apply W1;[discriminate|exact Pl]).
assert(Kal1:has_word s1(strlit "kal")(rl-pl)%w)by(apply W1;[discriminate|exact Kal]).
assert(Vp1:has_word s1(strlit "vptr")vp)by(apply W1;[discriminate|exact Vp]).
assert(Vn1:has_word s1(strlit "vlen")vn)by(apply W1;[discriminate|exact Vn]).
cbn [extra.OPT_MMAP eval] in Args;rewrite Rk1,Pl1,Kal1,Vp1,Vn1 in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
unfold lookup_code in Look;change(code s1)with(code s)in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in * end.
destruct(suffix_words rk pl rl Lt)as(E1 & E2).
assert(Hc:has_word callee(strlit "nib")(rk+(pl+n2w 1))%w /\has_word callee(strlit "nlen")((rl-pl)-n2w 1)%w /\
has_word callee(strlit "vptr")vp /\has_word callee(strlit "vlen")vn).
{ unfold callee,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3 & H4).
assert(Pc:witness_pool_at callee h hp out sec live kinds)by exact Pool.
assert(Pac:witness_paths callee(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:witness_key_slice callee(w2n hp)lo live kinds(rk+(pl+n2w 1))%w((rl-pl)-n2w 1)%w).
{ rewrite E1,E2;change(witness_key_slice s(w2n hp)lo live kinds(rk+n2w(w2n pl+1))%w(n2w(w2n rl-(w2n pl+1)))).
apply witness_key_slice_suffix;[exact HpL|exact Ks|lia]. }
pose proof(witness_new_leaf_paths start callee z h hp out sec live kinds _ _ vp vn ret lo M B AtLeaf Pc V H1 H2 H3 H4 Pac Ksc Alloc)as Pz.
destruct(witness_pool_new_leaf start callee z h hp out sec live kinds _ _ vp vn ret M B AtLeaf Pc V H1 H2 H3 H4 Alloc)as(-> & G0 & Below & Pool').
set(entry:=set_var(strlit "lf")(ValWord hp)(set_locals(locals s1)z))in Write.
assert(Pe:witness_pool_at entry h(heap_next hp(n2w 64))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block))by exact Pool'.
assert(PE:witness_paths entry(w2n(heap_next hp(n2w 64)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block))by exact Pz.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks br In)as BF;rewrite Kn in BF;cbn[trie_block_bytes]in BF.
assert(KsB:extended_kind kinds hp leaf_block br=branch_block)by(unfold extended_kind;destruct(decide(br=hp))as[->|_];[lia|exact Kn]).
assert(Be:has_word entry(strlit "br")br)by(unfold entry;apply bind_other;[discriminate|apply W1;[discriminate|exact Br]]).
assert(Ie:eval entry(Var Local(strlit "idx"))=Some(ValWord(n2w i)))
by(cbn[eval];unfold entry;change(has_word(set_var(strlit "lf")(ValWord hp)(set_locals(locals s1)z))(strlit "idx")(n2w i));apply bind_other;[discriminate|change(has_word s1(strlit "idx")(n2w i));apply bind_same]).
assert(Lf:has_word entry(strlit "lf")hp)by apply bind_same.
destruct(witness_slot_store entry u2 h _ out sec _ _ br _ _ _ hp i lo Pe(or_introl In)KsB I Be Ie Lf(or_intror(or_intror eq_refl))ltac:(intro E;subst br;lia)PE Write)
as(Pu & PathU & Lu & Du & Bu & FrS).
exists(heap_next hp(n2w 64)),(fun x=>live x \/x=hp),(extended_kind kinds hp leaf_block).
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pool'))))))) hp(or_intror eq_refl))as Fit.
split;[exact Pu|split;[lia|split;[intros n[I'| ->];[now left|right;lia]|split]]].
+ intros n I';split;[now left|unfold extended_kind;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I');pose proof(trie_minimum_block(kinds hp));lia|reflexivity]].
+ split;[exact PathU|split].
* intros k w N1 N2 W.
apply leave_word;[congruence|].
apply leave_word;[congruence|].
unfold has_word;rewrite Lu;unfold entry;apply bind_other;[congruence|apply W1;[exact N1|exact W]].
* destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz & _ & Bz & _).
split;[change(memaddrs u2=memaddrs s);rewrite Du;exact Dz|split;[change(be u2=be s);rewrite Bu;exact Bz|]].
intros a A;change(memory u2 a=memory s a);rewrite FrS;[apply Below;lia|].
intro E0;subst a;unfold slot_address in A;rewrite frame_slot_offset in A by lia;lia.
Qed.
Lemma if_eval_word {F}(s:state 64 F) g p q t:
(exists w,eval s g=Some(ValWord w)) ->evaluate(If g p q,s)=(None,t) ->
exists w,eval s g=Some(ValWord w) /\evaluate((if negb(bool_decide(w=n2w 0)) then p else q),s)=(None,t).
Proof.
intros(w & G) E;exists w;split;[exact G|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord]in E;destruct(negb _);exact E.
Qed.
Lemma cmp_var_word {F}(s:state 64 F) c k w e:has_word s k w ->(e=Var Local k) ->
forall x,(x=Cmp c e(panLang.Const(n2w 1)) \/x=Cmp c(panLang.Const(n2w 1))e) ->exists v,eval s x=Some(ValWord v).
Proof. intros H -> x[->| ->];cbn[eval];rewrite H;eexists;reflexivity. Qed.
 
Theorem witness_ext_A {F}(s t:state 64 F) h hp out sec live kinds br seg pl child sal i lo:
witness_pool_at s h hp out sec live kinds ->live br ->kinds br=branch_block ->i<16 ->
has_word s(strlit "br")br ->has_word s(strlit "seg")seg ->has_word s(strlit "pl")pl ->has_word s(strlit "sal")sal ->
has_word s(strlit "child")child ->live_child live child ->child<>br ->
eval s(LoadByte(panLang.Const(seg+pl)%w))=Some(ValWord(n2w i)) ->witness_paths s(w2n hp)lo live kinds ->
evaluate(ext_A,s)=(None,t) ->
witness_pool_at t h hp out sec live kinds /\witness_paths t(w2n hp)lo live kinds /\locals t=locals s /\
memaddrs t=memaddrs s /\be t=be s /\(forall a,w2n a<w2n br ->memory t a=memory s a).
Proof.
intros Pool In Kn I Br Seg Pl Sal Ch Lc Ne Byte Paths Run.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks br In)as BF;rewrite Kn in BF;cbn[trie_block_bytes]in BF;pose proof(w2n_lt hp).
unfold ext_A in Run;destruct(if_eval_word s _ _ _ t(cmp_var_word s _ _ _ _ Sal eq_refl _(or_introl eq_refl))Run)as(w & _ & R).
destruct(negb _).
- destruct(witness_slot_store s t h hp out sec live kinds br _ _ _ child i lo Pool In Kn I Br
ltac:(rewrite(loadbyte_sum s _ _ seg pl Seg Pl);exact Byte) Ch Lc Ne Paths R)as(P & Pt & L & D & Be & Fr).
split;[exact P|split;[exact Pt|split;[exact L|split;[exact D|split;[exact Be|]]]]].
intros a A;apply Fr;intro E;subst a;unfold slot_address in A;rewrite frame_slot_offset in A by lia;lia.
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;injection R as <-.
split;[exact Pool|split;[exact Paths|split;[reflexivity|split;[reflexivity|split;[reflexivity|reflexivity]]]]].
Qed.
 
Theorem witness_ext_B {F}(start s t:state 64 F) h hp out sec live kinds br seg sl pl child i lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ext_B s ->
witness_pool_at s h hp out sec live kinds ->live br ->kinds br=branch_block ->i<16 ->
has_word s(strlit "br")br ->has_word s(strlit "seg")seg ->has_word s(strlit "pl")pl ->has_word s(strlit "sal")(sl-pl)%w ->
has_word s(strlit "child")child ->live_child live child ->w2n pl<w2n sl ->
w2n(byte_align(seg+pl)%w)<w2n hp ->eval s(LoadByte(panLang.Const(seg+pl)%w))=Some(ValWord(n2w i)) ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds seg sl ->
evaluate(ext_B,s)=(None,t) ->
exists next more ks,witness_pool_at t h next out sec more ks /\w2n hp<=w2n next /\
(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n /\ks n=kinds n) /\witness_paths t(w2n next)lo more ks /\
(forall k w,k<>strlit "ex" ->has_word s k w ->has_word t k w) /\memaddrs t=memaddrs s /\be t=be s /\
(forall a,w2n a<w2n br ->memory t a=memory s a).
Proof.
intros M B At Pool In Kn I Br Seg Pl Sal Ch Lc Lt KeyLow Byte Paths Ks Run.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks br In)as BF;rewrite Kn in BF;cbn[trie_block_bytes]in BF;pose proof(w2n_lt hp)as HpL.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
unfold ext_B in Run;destruct(if_eval_word s _ _ _ t(cmp_var_word s _ _ _ _ Sal eq_refl _(or_intror eq_refl))Run)as(w & G & R).
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as AtB.
destruct(negb _).
2:{ rewrite evaluate_eqn in R;cbn[evaluate_body]in R;injection R as <-.
exists hp,live,kinds;split;[exact Pool|split;[lia|split;[intros n I';now left|split;[intros n I';auto|split;[exact Paths|]]]]].
split;[intros;assumption|split;[reflexivity|split;[reflexivity|reflexivity]]]. }
pose proof(normal_bind_clock _ _ _ _ _ _ _ R)as Ck.
destruct(normal_bind _ _ _ _ _ _ _ R) as (vs & b & ls & sh & ret & z & u & Args & Look & Alloc & Write & ->).
assert(Enter:QJ.entry_call s(strlit "node_new_ext")_ b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ AtB(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtExt.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP eval] in Args;rewrite Seg,Pl,Sal,Ch in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in * end.
destruct(suffix_words seg pl sl Lt)as(E1 & E2).
assert(Hc:has_word callee(strlit "nib")(seg+(pl+n2w 1))%w /\has_word callee(strlit "nlen")((sl-pl)-n2w 1)%w /\has_word callee(strlit "child")child).
{ unfold callee,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3).
assert(Pc:witness_pool_at callee h hp out sec live kinds)by exact Pool.
assert(Pac:witness_paths callee(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:witness_key_slice callee(w2n hp)lo live kinds(seg+(pl+n2w 1))%w((sl-pl)-n2w 1)%w).
{ rewrite E1,E2;change(witness_key_slice s(w2n hp)lo live kinds(seg+n2w(w2n pl+1))%w(n2w(w2n sl-(w2n pl+1)))).
apply witness_key_slice_suffix;[exact HpL|exact Ks|lia]. }
pose proof(witness_new_ext_paths start callee z h hp out sec live kinds _ _ child ret lo M B AtExt Pc Lc H1 H2 H3 Pac Ksc Alloc)as Pz.
destruct(witness_pool_new_ext start callee z h hp out sec live kinds _ _ child ret M B AtExt Pc Lc H1 H2 H3 Alloc)as(-> & G0 & Below & Pool').
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz & _ & Bz & _).
set(entry:=set_var(strlit "ex")(ValWord hp)(set_locals(locals s)z))in Write.
assert(Pe:witness_pool_at entry h(heap_next hp(n2w 56))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp extension_block))by exact Pool'.
assert(PE:witness_paths entry(w2n(heap_next hp(n2w 56)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp extension_block))by exact Pz.
assert(KsB:extended_kind kinds hp extension_block br=branch_block)by(unfold extended_kind;destruct(decide(br=hp))as[->|_];[lia|exact Kn]).
assert(We:forall k w0,k<>strlit "ex" ->has_word s k w0 ->has_word entry k w0)by(intros k w0 Nk W;unfold entry;apply bind_other;[congruence|exact W]).
assert(SegE:has_word entry(strlit "seg")seg)by(apply We;[discriminate|exact Seg]).
assert(PlE:has_word entry(strlit "pl")pl)by(apply We;[discriminate|exact Pl]).
assert(BrE:has_word entry(strlit "br")br)by(apply We;[discriminate|exact Br]).
assert(Ie:eval entry(LoadByte(Op asm.Add[Var Local(strlit "seg");Var Local(strlit "pl")]))=Some(ValWord(n2w i))).
{ rewrite(loadbyte_sum entry _ _ seg pl SegE PlE).
rewrite(keep_split_byte s entry _ Dz Bz);[exact Byte|change(memory z(byte_align(seg+pl)%w)=memory s(byte_align(seg+pl)%w));apply Below;exact KeyLow]. }
assert(Ex:has_word entry(strlit "ex")hp)by apply bind_same.
destruct(witness_slot_store entry u h _ out sec _ _ br _ _ _ hp i lo Pe(or_introl In)KsB I BrE Ie Ex(or_intror(or_intror eq_refl))ltac:(intro E;subst br;lia)PE Write)
as(Pu & PathU & Lu & Du & Bu & Fu).
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pool'))))))) hp(or_intror eq_refl))as Fit.
exists(heap_next hp(n2w 56)),(fun x=>live x \/x=hp),(extended_kind kinds hp extension_block).
split;[exact Pu|split;[lia|split;[intros n[I'| ->];[now left|right;lia]|split]]].
- intros n I';split;[now left|unfold extended_kind;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I');pose proof(trie_minimum_block(kinds hp));lia|reflexivity]].
- split;[exact PathU|split;[|split;[change(memaddrs u=memaddrs s);rewrite Du;exact Dz|split;[change(be u=be s);rewrite Bu;exact Bz|]]]].
+ intros k w0 Nk W;apply leave_word;[congruence|];unfold has_word;rewrite Lu;exact(We k w0 Nk W).
+ intros a A;change(memory u a=memory s a);rewrite Fu;[apply Below;lia|].
intro E;subst a;unfold slot_address in A;rewrite frame_slot_offset in A by lia;lia.
Qed.
 
Theorem witness_split_extension {F}(start s t:state 64 F) h hp out sec live kinds node rk rl pl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn__split_extension)s ->
witness_pool_at s h hp out sec live kinds ->aligned 3 hp ->live node ->kinds node=extension_block ->setter_value hp h kinds live vp vn ->
has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "pl")pl ->
has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds rk rl ->w2n pl<=w2n rl ->
(forall key len,memory s(node+n2w 32)%w=panSem.Word key ->memory s(node+n2w 40)%w=panSem.Word len ->w2n pl<w2n len) ->
evaluate(function_body guestFn__split_extension,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\witness_grown_paths t h hp out sec live kinds hp lo /\
memaddrs t=memaddrs s /\be t=be s /\(forall a,w2n a<w2n hp ->memory t a=memory s a).
Proof.
intros M B At Pool HAl In Kn V N Rk Rl Pl Vp Vn Paths KsR LeR LtL E.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
destruct(witness_paths_slice s(w2n hp)lo live kinds node Paths In ltac:(right;exact Kn))as(seg & sl & K32 & K40 & KsS).
pose proof(LtL seg sl K32 K40)as LtS.
destruct(memory s(node+n2w 48)%w)as[child]eqn:K48.
assert(Lc:live_child live child).
{ destruct Mem as((Graph & _) & _);destruct(Graph node In)as(_ & Ed);rewrite Kn in Ed;cbn[stored_edges]in Ed;rewrite K48 in Ed;exact Ed. }
pose proof KsS as(SlS & _).
assert(Z1:(sl-pl)%w<>n2w 0).
{ intro E0;rewrite(word_sub_n2w sl pl ltac:(lia))in E0;apply(f_equal w2n)in E0.
rewrite w2n_n2w,N.mod_small in E0 by(pose proof(w2n_lt sl);lia);change(w2n(n2w 0:word 64))with 0 in E0;lia. }
destruct(slice_suffix_nibble s seg sl pl(w2n hp)HpL SlS ltac:(lia)Z1)as(i & I & KeyLow & Byte).
rewrite split_ext_shape in At,E;unfold split_ext_body in At,E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(v1 & u1 & A1 & _ & At1 & E1 & ->).
pose proof(node_field_value s node 32 seg v1 N K32 A1) as ->.
set(a1:=set_var(strlit "seg")(ValWord seg)s) in *.
assert(N1:has_word a1(strlit "node")node) by(unfold a1;apply bind_other;[discriminate|exact N]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1) as(v2 & u2 & A2 & _ & At2 & E2 & ->).
pose proof(node_field_value a1 node 40 sl v2 N1 K40 A2) as ->.
set(a2:=set_var(strlit "sl")(ValWord sl)a1) in *.
assert(N2:has_word a2(strlit "node")node) by(unfold a2;apply bind_other;[discriminate|exact N1]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 E2) as(v3 & u3 & A3 & _ & At3 & E3 & ->).
pose proof(node_field_value a2 node 48 child v3 N2 K48 A3) as ->.
set(a3:=set_var(strlit "child")(ValWord child)a2) in *.
assert(W3:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "child" ->has_word s k w ->has_word a3 k w).
{ intros k w X Y Z W;unfold a3,a2,a1;apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|exact W]]]. }
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At3 E3) as(vs & pc & ls & rt & val & z & u4 & Args & Look & Enter & Alloc & _ & Site & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
change(lookup_code(code a3)(strlit "node_new_branch")vs=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;change(code a3)with(code s)in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Pe:witness_pool_at en h hp out sec live kinds)by exact Pool.
assert(Pa:witness_paths en(w2n hp)lo live kinds)by exact Paths.
pose proof(witness_new_branch_paths start en z h hp out sec live kinds val lo M B Enter Pe Pa Alloc)as PathsZ.
destruct(witness_pool_new_branch start en z h hp out sec live kinds val M B Enter Pe Alloc)as(-> & G0 & Below0 & Slots & Pool0).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz & _ & Bz & _).
set(h0:=heap_next hp(n2w 176))in *;set(live0:=fun n=>live n \/n=hp);set(ks0:=extended_kind kinds hp branch_block).
pose proof Pool0 as(_ & _ & _ & _ & _ & _ & Blocks0 & _).
assert(Room0:w2n hp+176<=w2n h0)by(pose proof(proj1 Blocks0 hp(or_intror eq_refl))as X;unfold ks0,extended_kind in X;destruct(decide _)as[_|No];[exact X|contradiction]).
assert(T0:ks0 hp=branch_block) by(unfold ks0,extended_kind;destruct(decide _);congruence).
assert(Grow0:forall n,live0 n ->live n \/w2n hp<=w2n n)by(intros n[I0| ->];[now left|right;lia]).
assert(Same0:forall n,live n ->ks0 n=kinds n).
{ intros n I0;unfold ks0,extended_kind;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I0);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(e4:=st) in * end.
assert(W4:forall k w,k<>strlit "br" ->has_word a3 k w ->has_word e4 k w).
{ intros k w X W;unfold e4,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W. }
assert(Br4:has_word e4(strlit "br")hp)by(unfold e4,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Sl4:has_word e4(strlit "sl")sl)by(apply W4;[discriminate|unfold a3;apply bind_other;[discriminate|apply bind_same]]).
assert(Pl4:has_word e4(strlit "pl")pl)by(apply W4;[discriminate|apply W3;[discriminate..|exact Pl]]).
unfold ext_after_branch in Site,Tail.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Tail) as(v5 & u5 & A5 & _ & At5 & E5 & ->).
cbn[eval extra.OPT_MMAP]in A5;rewrite Sl4,Pl4 in A5;cbn in A5;injection A5 as <-.
set(a5:=set_var(strlit "sal")(ValWord(sl-pl)%w)e4)in *.
assert(W5:forall k w,k<>strlit "sal" ->has_word e4 k w ->has_word a5 k w)by(intros k w X W;unfold a5;apply bind_other;[congruence|exact W]).
destruct(returning_sequence ext_A _ a5 u5 ret eq_refl E5) as(u6 & RA & T6).
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ RA)) as Rest6.
destruct(returning_sequence ext_B _ u6 u5 ret eq_refl T6) as(u7 & RB & T7).
pose proof(reached_child _ _ _ _ _ _ Rest6(seq_left_run _ _ _)) as AtB.
pose proof(reached_child _ _ _ _ _ _ Rest6(seq_right_run _ _ _ _ RB)) as AtT.
assert(Seg5:has_word a5(strlit "seg")seg)by(apply W5;[discriminate|apply W4;[discriminate|unfold a3,a2;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]]]).
assert(Pl5:has_word a5(strlit "pl")pl)by(apply W5;[discriminate|exact Pl4]).
assert(Br5:has_word a5(strlit "br")hp)by(apply W5;[discriminate|exact Br4]).
assert(Sal5:has_word a5(strlit "sal")(sl-pl)%w)by apply bind_same.
assert(Ch5:has_word a5(strlit "child")child)by(apply W5;[discriminate|apply W4;[discriminate|apply bind_same]]).
assert(Byte5:eval a5(LoadByte(panLang.Const(seg+pl)%w))=Some(ValWord(n2w i))).
{ rewrite(keep_split_byte s a5 _ Dz Bz);[exact Byte|change(memory z(byte_align(seg+pl)%w)=memory s(byte_align(seg+pl)%w));apply Below0;exact KeyLow]. }
assert(Lc0:live_child live0 child)by(destruct Lc as[Z|I0];[now left|right;left;exact I0]).
assert(ChNe:child<>hp).
{ intro E0;subst child;destruct Lc as[Z|I0];
[pose proof Pool as(_ & _ & Rm & _);rewrite Z in Rm;change(w2n(n2w 0:word 64))with 0 in Rm;lia|
pose proof(proj1 Blocks hp I0);pose proof(trie_minimum_block(kinds hp));lia]. }
assert(P5:witness_pool_at a5 h h0 out sec live0 ks0)by exact Pool0.
assert(Q5:witness_paths a5(w2n h0)lo live0 ks0)by exact PathsZ.
destruct(witness_ext_A a5 u6 h h0 out sec live0 ks0 hp seg pl child(sl-pl)%w i lo P5(or_intror eq_refl)T0 I Br5 Seg5 Pl5 Sal5 Ch5 Lc0 ChNe Byte5 Q5 RA)
as(P6 & Q6 & L6 & D6 & B6 & F6).
assert(W6:forall k w,has_word a5 k w ->has_word u6 k w)by(intros k w W;unfold has_word;rewrite L6;exact W).
assert(Byte6:eval u6(LoadByte(panLang.Const(seg+pl)%w))=Some(ValWord(n2w i))).
{ rewrite(keep_split_byte a5 u6 _ D6 B6);[exact Byte5|apply F6;exact KeyLow]. }
assert(Mem6:forall a,w2n a<w2n hp ->memory u6 a=memory s a).
{ intros a A0;rewrite F6 by exact A0;change(memory z a=memory s a);exact(Below0 a A0). }
assert(Dm6:memaddrs u6=memaddrs s)by(rewrite D6;exact Dz).
assert(Be6:be u6=be s)by(rewrite B6;exact Bz).
assert(KS6:witness_key_slice u6(w2n h0)lo live0 ks0 seg sl).
{ apply(witness_key_slice_grow s u6 hp h0 lo live kinds live0 ks0 seg sl HAl ltac:(lia) Dm6 Be6);[intros a A0;apply Mem6;lia|exact Grow0|exact Same0|exact KsS]. }
destruct(witness_ext_B start u6 u7 h h0 out sec live0 ks0 hp seg sl pl child i lo M B AtB P6(or_intror eq_refl)T0 I
(W6 _ _ Br5)(W6 _ _ Seg5)(W6 _ _ Pl5)(W6 _ _ Sal5)(W6 _ _ Ch5)Lc0 LtS ltac:(lia) Byte6 Q6 KS6 RB)
as(h1 & live1 & ks1 & P7 & G7 & Up7 & Old7 & Q7 & W7 & D7 & B7 & F7).
destruct(Old7 hp(or_intror eq_refl))as(R7 & T7').
unfold ext_tail in AtT,T7.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ AtT T7) as(v8 & u8 & A8 & _ & At8 & E8 & ->).
assert(Rl7:has_word u7(strlit "rl")rl)by(apply W7;[discriminate|apply W6,W5;[discriminate|apply W4;[discriminate|apply W3;[discriminate..|exact Rl]]]]).
assert(Pl7:has_word u7(strlit "pl")pl)by(apply W7;[discriminate|apply W6;exact Pl5]).
cbn[eval extra.OPT_MMAP]in A8;rewrite Rl7,Pl7 in A8;cbn in A8;injection A8 as <-.
set(a8:=set_var(strlit "kal")(ValWord(rl-pl)%w)u7)in *.
assert(W8:forall k w,k<>strlit "kal" ->has_word u7 k w ->has_word a8 k w)by(intros k w X W;unfold a8;apply bind_other;[congruence|exact W]).
destruct(returning_sequence ext_C _ a8 u8 ret eq_refl E8) as(u9 & RC & T9).
pose proof(reached_child _ _ _ _ _ _ At8(seq_left_run _ _ _)) as AtC.
assert(Grow07:forall n,live1 n ->live n \/w2n hp<=w2n n).
{ intros n I0;destruct(Up7 n I0)as[J|U];[destruct(Grow0 n J)as[J'|U'];[now left|right;lia]|right;lia]. }
assert(Same07:forall n,live n ->ks1 n=kinds n)by(intros n I0;rewrite(proj2(Old7 n(or_introl I0)));exact(Same0 n I0)).
assert(Mem8:forall a,w2n a<w2n hp ->memory a8 a=memory s a).
{ intros a A0;change(memory u7 a=memory s a);rewrite F7 by exact A0;exact(Mem6 a A0). }
assert(Dm8:memaddrs a8=memaddrs s)by(change(memaddrs u7=memaddrs s);rewrite D7;exact Dm6).
assert(Be8:be a8=be s)by(change(be u7=be s);rewrite B7;exact Be6).
assert(KR8:witness_key_slice a8(w2n h1)lo live1 ks1 rk rl).
{ apply(witness_key_slice_grow s a8 hp h1 lo live kinds live1 ks1 rk rl HAl ltac:(lia) Dm8 Be8);[intros a A0;apply Mem8;lia|exact Grow07|exact Same07|exact KsR]. }
assert(V8:setter_value h1 h ks1 live1 vp vn)by exact(setter_value_grow hp h1 h kinds ks1 live live1 vp vn V ltac:(lia)Grow07 Same07).
assert(Has8:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "child" ->k<>strlit "br" ->k<>strlit "sal" ->k<>strlit "ex" ->k<>strlit "kal" ->
has_word s k w ->has_word a8 k w).
{ intros k w X1 X2 X3 X4 X5 X6 X7 W;apply W8;[exact X7|apply W7;[exact X6|apply W6,W5;[exact X5|apply W4;[exact X4|apply W3;[exact X1|exact X2|exact X3|exact W]]]]]. }
assert(Br8:has_word a8(strlit "br")hp)by(apply W8;[discriminate|apply W7;[discriminate|apply W6;exact Br5]]).
assert(Rk8:has_word a8(strlit "rk")rk)by(apply Has8;[discriminate..|exact Rk]).
assert(Pl8:has_word a8(strlit "pl")pl)by(apply W8;[discriminate|exact Pl7]).
assert(Kal8:has_word a8(strlit "kal")(rl-pl)%w)by apply bind_same.
assert(Vp8:has_word a8(strlit "vptr")vp)by(apply Has8;[discriminate..|exact Vp]).
assert(Vn8:has_word a8(strlit "vlen")vn)by(apply Has8;[discriminate..|exact Vn]).
destruct(witness_ext_C start a8 u9 h h1 out sec live1 ks1 hp rk rl pl vp vn lo M B AtC P7 R7 ltac:(rewrite T7';exact T0) V8
Br8 Rk8 Pl8 Kal8 Vp8 Vn8 LeR Q7 KR8 RC)as(h2 & live2 & ks2 & P9 & G9 & Up9 & Old9 & Q9 & W9 & D9 & B9 & F9).
assert(Br9:has_word u9(strlit "br")hp)by(apply W9;[discriminate|discriminate|apply W8;[discriminate|apply W7;[discriminate|apply W6;exact Br5]]]).
destruct(encoding_return u9 _ (Var Local(strlit "br"))hp ret Br9 T9) as(-> & ->).
split;[reflexivity|split].
- exists h2,live2,ks2;split;[exact P9|split;[right;apply(proj1(Old9 hp R7))|split;[lia|split]]].
+ intros n I0;destruct(Up9 n I0)as[J|U];[exact(Grow07 n J)|right;lia].
+ split;[|exact Q9].
intros n I0;destruct(Old9 n(proj1(Old7 n(or_introl I0))))as(J & K9);split;[exact J|rewrite K9;exact(Same07 n I0)].
- split;[change(memaddrs u9=memaddrs s);rewrite D9;exact Dm8|split;[change(be u9=be s);rewrite B9;exact Be8|]].
intros a A0;change(memory u9 a=memory s a);rewrite F9 by exact A0;exact(Mem8 a A0).
Qed.
End Qbml.

Module Qbu1.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD Q5I Q3Q Ql0 QAw Qom QaM4 QsH Qme QIk QOK Qanf.
Import Qbmj Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL Qab QaQu Qa6 Qbfk QaWs Qarb Qu6 Qad.
Import Qbjw Q5h QUk Qbho Qa96 Qbmk.
Import Qab2 Qvp Qje Q0W Qer.
Import Qbml QaiD QkM QpJ Qs4 Qatc QeB Qbje QacM Qln Qa4d Qa6M Qats QaY6 Qbfj QakJ QaC QaB QeR.
 
Theorem witness_memory_ext_child h hp kinds live n c(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->kinds n=extension_block ->live_child live c ->c<>n ->
holds(witness_memory h hp kinds live)m ->
(forall a,m' a=if decide(a=(n+n2w 48)%w) then panSem.Word c else m a) ->
holds(witness_memory h hp kinds live)m'.
Proof.
intros Blocks In Kn Child Ne((G & V & C & E & B) & A) Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[48] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide _)as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[48] ->o+8<=trie_block_bytes(kinds n))by(intros o Io;rewrite Kn;cbn[trie_block_bytes];destruct Io as[<-|[]];lia).
pose proof(node_field_keep hp n live kinds[48]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
assert(Out:forall o,o<>48 ->~List.In o[48])by(intros o O[E'|[]];lia).
assert(N48:m'(n+n2w 48)%w=panSem.Word c)by(rewrite Mem;destruct(decide _)as[_|No];[reflexivity|exfalso;apply No;reflexivity]).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- intros k Ik;destruct(G k Ik)as(Tag & Ed).
assert(T0:m' k=m k).
{ pose proof(Field k 0 Ik ltac:(pose proof(trie_minimum_block(kinds k));lia))as X.
rewrite(proj1 WORD_ADD_0 k)in X;apply X;destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left]. }
rewrite T0;split;[exact Tag|].
destruct(kinds k)eqn:K;cbn[stored_edges]in Ed|-*;try exact Ed.
+ destruct(decide(k=n))as[->|Nk];[rewrite N48;exact Child|].
rewrite Field;[exact Ed|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
intros j J;unfold slot_at,slot_address;rewrite Field;[exact(Ed j J)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
- apply(holds_local _ m m');[|exact V].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(k & off & Ik & -> & Fit & O).
apply Field;[exact Ik|exact Fit|destruct(decide(k=n))as[->|Nk];[right;apply Out;destruct O as[(K & _)|(K & _)];rewrite Kn in K;discriminate K|now left]].
- intros k Ik;destruct(C k Ik)as(Al & D & Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(trie_minimum_block(kinds k));lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+ destruct(decide(k=n))as[->|Nk];[rewrite N48;cbn[theWord];exact Ne|].
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
intros j J;unfold slot_at,slot_address;rewrite Field;[exact(Ek j J)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
- intros k off Ik Key;pose proof(value_field_room _ _ Key)as R.
assert(Ok:forall o,o=off \/o=off+8 ->m'(k+n2w o)%w=m(k+n2w o)%w).
{ intros o Oo;apply Field;[exact Ik|destruct Oo as[->| ->];lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;rewrite Kn in Key;discriminate Key|now left]. }
rewrite(Ok off(or_introl eq_refl)),(Ok(off+8)(or_intror eq_refl));exact(A k off Ik Key).
Qed.
 


 
Theorem witness_write_parent {F}(s t:state 64 F) h hp out sec live kinds slot r lo:
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->
has_word s(strlit "slot")slot ->has_word s(strlit "r")r ->live_child live r ->
(slot<>n2w 0 ->exists parent,live parent /\((kinds parent=extension_block /\slot=(parent+n2w 48)%w) \/
(kinds parent=branch_block /\exists i,i<16 /\slot=slot_address parent i)) /\r<>parent) ->
evaluate(write_parent_link,s)=(None,t) ->
witness_pool_at t h hp out sec live kinds /\witness_paths t(w2n hp)lo live kinds /\
memaddrs t=memaddrs s /\be t=be s /\
((slot=n2w 0 /\locals t=locals s |+ (strlit "result",ValWord r)) \/(slot<>n2w 0 /\locals t=locals s /\memory t slot=panSem.Word r)).
Proof.
intros Pool Paths Sl R Lr Parent Run.
pose proof(QeR.branch_guard s _ _(n2w 0)Sl)as G.
unfold write_parent_link in Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
destruct(bool_decide(slot=n2w 0))eqn:Z.
- rewrite take_true in Run by exact G.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite R in Run.
destruct(is_valid_value _ _ _ _)eqn:Vv in Run;[|discriminate Run];injection Run as <-.
split;[exact Pool|split;[exact Paths|split;[reflexivity|split;[reflexivity|left]]]].
split;[apply(proj1(bool_decide_spec _));exact Z|reflexivity].
- rewrite take_false in Run by exact G.
assert(Nz:slot<>n2w 0)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
destruct(Parent Nz)as(p & Ip & Pk & Ne).
pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
pose proof(proj1 Blocks p Ip)as PF;pose proof(w2n_lt hp)as HpL.
destruct(stored_word _ _ (Var Local(strlit "slot"))(Var Local(strlit "r"))slot r Sl R Run)as(_ & Cell & Away).
destruct(store_keeps_bindings _ _ _ _ Run)as(Loc & Gl).
assert(MemT:forall a,memory t a=if decide(a=slot) then panSem.Word r else memory s a).
{ intros a;destruct(decide _)as[->|Na];[exact Cell|exact(Away a Na)]. }
destruct Pk as[(Kp & ->)|(Kp & i & I & ->)].
+ assert(Np:r<>p)by exact Ne.
split;[|split;[|split;[exact D|split;[exact Be|right;split;[exact Nz|split;[exact Loc|exact Cell]]]]]].
* apply(witness_pool_transfer s t h hp out sec live kinds Pool Gl).
-- exact(witness_memory_ext_child h hp kinds live p r(memory s)(memory t)Blocks Ip Kp Lr Np Mem MemT).
-- apply Away;intro E0;apply(handle_word_apart h hp p kinds live 48 Blocks Ip(Ap p Ip)Room);[rewrite Kp;cbn[trie_block_bytes];lia|exact E0].
* apply(witness_paths_node_writes s t hp p lo live kinds[48]Blocks Ip);[|exact D|exact Be| |exact Paths].
-- intros o[<-|[]];rewrite Kp;split;[cbn[trie_block_bytes];lia|intros _;split;discriminate].
-- intros a Chg;rewrite MemT in Chg;destruct(decide _)as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction].
+ assert(Np:r<>p)by exact Ne.
split;[|split;[|split;[exact D|split;[exact Be|right;split;[exact Nz|split;[exact Loc|exact Cell]]]]]].
* apply(witness_pool_transfer s t h hp out sec live kinds Pool Gl).
-- exact(witness_memory_branch_slot h hp kinds live p i r(memory s)(memory t)Blocks Ip Kp I Lr Np Mem MemT).
-- apply Away;unfold slot_address;intro E0;apply(handle_word_apart h hp p kinds live(32+i*8)Blocks Ip(Ap p Ip)Room);[rewrite Kp;cbn[trie_block_bytes];lia|exact E0].
* apply(witness_paths_node_writes s t hp p lo live kinds[32+i*8]Blocks Ip);[|exact D|exact Be| |exact Paths].
-- intros o[<-|[]];rewrite Kp;split;[cbn[trie_block_bytes];lia|intros[E0|E0];discriminate E0].
-- intros a Chg;rewrite MemT in Chg;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction].
Qed.
Definition lv(n:string):exp 64:=Var Local(strlit n).
Definition key_at:exp 64:=Op asm.Add[lv "key";lv "level"].
Definition key_rest:exp 64:=Op asm.Sub[lv "klen";lv "level"].
Definition assign_r(f:string)(args:list(exp 64)):prog 64:=panLang.Call(Some(Some(Local,strlit "r"),None))(strlit f)args.
Definition ins_new_leaf:prog 64:=assign_r "node_new_leaf"[key_at;key_rest;lv "vptr";lv "vlen"].
Definition ins_leaf:prog 64:=assign_r "_insert_into_leaf"[lv "node";key_at;key_rest;lv "vptr";lv "vlen"].
Definition ins_ext_match:prog 64:=Seq(Assign Local(strlit "r")(lv "node"))
(Seq(Assign Local(strlit "next_node")(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 48)])))
(Seq(Assign Local(strlit "next_slot")(Op asm.Add[lv "node";panLang.Const(n2w 48)]))
(Seq(Assign Local(strlit "next_level")(Op asm.Add[lv "level";lv "pl"]))(Assign Local(strlit "go")(panLang.Const(n2w 1)))))).
Definition ins_ext_split:prog 64:=DecCall(strlit "br")One(strlit "_split_extension")[lv "node";key_at;key_rest;lv "vptr";lv "vlen";lv "pl"]
(If(Cmp asm.Lower(panLang.Const(n2w 0))(lv "pl"))(assign_r "node_new_ext"[lv "seg";lv "pl";lv "br"])(Assign Local(strlit "r")(lv "br"))).
Definition ins_ext:prog 64:=Dec(strlit "seg")One(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 32)]))
(Dec(strlit "sl")One(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 40)]))
(DecCall(strlit "pl")One(strlit "common_prefix_length")[lv "seg";lv "sl";key_at;key_rest]
(If(Cmp asm.Equal(lv "pl")(lv "sl"))ins_ext_match ins_ext_split))).
Definition ins_branch_value:prog 64:=Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 160)])(lv "vptr"))
(Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 168)])(lv "vlen"))(Assign Local(strlit "r")(lv "node"))).
Definition ins_branch_down:prog 64:=Dec(strlit "idx")One(LoadByte key_at)
(Seq(Assign Local(strlit "r")(lv "node"))
(Seq(Assign Local(strlit "next_node")(panLang.Load One(slot_expr(strlit "node")(lv "idx"))))
(Seq(Assign Local(strlit "next_slot")(slot_expr(strlit "node")(lv "idx")))
(Seq(Assign Local(strlit "next_level")(Op asm.Add[lv "level";panLang.Const(n2w 1)]))(Assign Local(strlit "go")(panLang.Const(n2w 1))))))).
Definition ins_branch:prog 64:=If(Cmp asm.Equal(lv "level")(lv "klen"))ins_branch_value ins_branch_down.
Definition ins_kind:prog 64:=Dec(strlit "k")One(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 0)]))
(Seq(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip)
(Seq invalidate_site(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))ins_leaf
(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))ins_ext ins_branch)))).
Definition ins_choice:prog 64:=If(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))ins_new_leaf ins_kind.


 
Lemma mpt_fail_taken {F} g args (s t:state 64 F) w:code s=guest_table ->eval s g=Some(ValWord w) ->w<>n2w 0 ->
evaluate(If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip,s)<>(None,t).
Proof.
intros C G Nz E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn[ValWord]in E.
assert(Ne:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide _)eqn:B;[apply(proj1(bool_decide_spec _))in B;contradiction|reflexivity]).
rewrite Ne in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _);[|discriminate E];rewrite C in E;unfold lookup_code in E.
rewrite mpt_fail_lookup in E;destruct (_ && _)%bool;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate _) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
eapply raise_no_return;exact B.
Qed.
End Qbu1.

Module Qbyg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
 
Definition ins_choice_site(p:prog 64):bool:=match p with
|If(Cmp _(Var Local k)_)(panLang.Call(Some(Some(Local,r),None))f _)_=>bool_decide(k=strlit "node") &&bool_decide(f=strlit "node_new_leaf")
|_=>false end.
Example choice_writers_exclusion:forallb(excluded_entry ins_choice_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example choice_init_exclusion:forallb(excluded_entry ins_choice_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem source_choice_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
ins_choice_site p=true ->reached QG.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach ins_choice_site init_only choice_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel ins_choice_site choice_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.
Theorem reached_choice_aligned {F}(start s:state 64 F) p heap:mapped start ->base_addr start=n2w sourceBase ->
ins_choice_site p=true ->reached QG.entry_call start p s ->heap_ptr_at s heap ->aligned 3 heap /\sourceBase<=w2n heap.
Proof.
intros M Base Mark Path Hp;destruct(source_choice_heap start s p M Base Mark Path) as(q & Ptr & Lo & _ & A).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-;exact(conj A Lo).
Qed.
End Qbyg.

Module Qbyh.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD QAw Qom QaM4 QsH QIk QOK Qanf.
Import Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL QaQu Qa6 Qbfk QaWs Qu6 Qad.
Import Q5h QUk Qbho Qa96 Qbmk.
Import Qab2 Qvp Qje Q0W Qer.
Import Qbml QaiD QkM QpJ Qs4 Qatc QeB Qbje QacM Qln Qa4d Qa6M Qats QaY6 Qbfj QakJ QaC QaB QeR.
Import Qbu1 Qbyg Qbjw Qbmj QbQ QhJ Quu QaZ.
Import Q5I Q3Q Ql0 Qme Qab QU Qarb Qau QxY.
Definition choice_pre {F}(s:state 64 F)(h hp out sec:word 64) live kinds lo(key klen level vp vn node:word 64):=
witness_pool_at s h hp out sec live kinds /\witness_paths s(w2n hp)lo live kinds /\setter_value hp h kinds live vp vn /\
witness_key_slice s(w2n hp)lo live kinds key klen /\w2n level<=w2n klen /\
has_word s(strlit "key")key /\has_word s(strlit "klen")klen /\has_word s(strlit "level")level /\
has_word s(strlit "vptr")vp /\has_word s(strlit "vlen")vn /\has_word s(strlit "node")node /\live_child live node.
Definition witness_cursor {F}(t:state 64 F)(more:word 64->Prop) ks(ns nn node:word 64):=
more node /\((ks node=extension_block /\ns=(node+n2w 48)%w) \/(ks node=branch_block /\exists i,i<16 /\ns=slot_address node i)) /\
memory t ns=panSem.Word nn /\live_child more nn /\nn<>node.
Definition choice_post {F}(s t:state 64 F)(h hp out sec:word 64) live kinds lo(key klen level vp vn node:word 64):=
exists hp' more ks r,
witness_pool_at t h hp' out sec more ks /\witness_paths t(w2n hp')lo more ks /\w2n hp<=w2n hp' /\
(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n /\ks n=kinds n) /\
has_word t(strlit "r")r /\live_child more r /\(r=node \/w2n hp<=w2n r) /\
(forall k w,(k=strlit "slot" \/k=strlit "result") ->has_word s k w ->has_word t k w) /\
((has_word t(strlit "go")(n2w 0)) \/
(has_word t(strlit "go")(n2w 1) /\exists nn ns nl,has_word t(strlit "next_node")nn /\has_word t(strlit "next_slot")ns /\
has_word t(strlit "next_level")nl /\r=node /\witness_cursor t more ks ns nn node /\w2n nl<=w2n klen /\
witness_key_slice t(w2n hp')lo more ks key klen /\setter_value hp' h ks more vp vn /\
(forall k w,(k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen") ->has_word s k w ->has_word t k w))).
 
Theorem choice_new_leaf {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ins_new_leaf s ->
choice_pre s h hp out sec live kinds lo key klen level vp vn(n2w 0) ->has_word s(strlit "go")(n2w 0) ->
evaluate(ins_new_leaf,s)=(None,t) ->choice_post s t h hp out sec live kinds lo key klen level vp vn(n2w 0).
Proof.
intros M B At(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & _ & _) Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(assignment_call _ _ _ _ _ Run) as(vs & pc & ls & rt & v & z & Args & Look & Call & ->).
assert(Ck:clock s<>0).
{ intro Z;unfold ins_new_leaf,assign_r in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "node_new_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP eval key_at key_rest lv] in Args;rewrite K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Hc:has_word callee(strlit "nib")(key+level)%w /\has_word callee(strlit "nlen")(klen-level)%w /\
has_word callee(strlit "vptr")vp /\has_word callee(strlit "vlen")vn).
{ unfold callee,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3 & H4).
assert(Pc:witness_pool_at callee h hp out sec live kinds)by exact Pool.
assert(Pac:witness_paths callee(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:witness_key_slice callee(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(word_sub_n2w klen level Le);rewrite <-(n2w_w2n level) at 1.
change(witness_key_slice s(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(witness_key_slice_suffix s _ lo live kinds key klen(w2n level)HpL Ks Le). }
pose proof(witness_new_leaf_paths start callee z h hp out sec live kinds _ _ vp vn v lo M B AtL Pc V H1 H2 H3 H4 Pac Ksc Call)as Pz.
destruct(witness_pool_new_leaf start callee z h hp out sec live kinds _ _ vp vn v M B AtL Pc V H1 H2 H3 H4 Call)as(-> & _ & _ & Pool').
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pool'))))))) hp(or_intror eq_refl))as Fit.
exists(heap_next hp(n2w 64)),(fun x=>live x \/x=hp),(extended_kind kinds hp leaf_block),hp.
split;[exact Pool'|split;[exact Pz|split;[lia|split;[intros n[I| ->];[now left|right;lia]|split]]]].
- intros n I;split;[now left|unfold extended_kind;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]].
- split;[apply bind_same|split;[right;right;reflexivity|split;[right;lia|split]]].
+ intros k w Kk W;apply bind_other;[destruct Kk as[->| ->];discriminate|exact W].
+ left;apply bind_other;[discriminate|exact Go].
Qed.
Ltac hw:=unfold has_word;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;repeat(destruct(decide _);try congruence).
 
Theorem choice_branch_value {F}(s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=branch_block ->
has_word s(strlit "go")(n2w 0) ->evaluate(ins_branch_value,s)=(None,t) ->choice_post s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & _) In Kn Go Run.
pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
unfold ins_branch_value in Run;destruct(seq_done _ _ _ _ Run)as(u & W1 & Rest);destruct(seq_done _ _ _ _ Rest)as(u2 & W2 & A3).
destruct(header_store s u (strlit "node") node 160 (lv "vptr") vp N Vp W1) as(Lu & Gu & S1).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Lu;exact N).
assert(Vu:has_word u(strlit "vlen")vn) by(unfold has_word;rewrite Lu;exact Vn).
destruct(header_store u u2 (strlit "node") node 168 (lv "vlen") vn Nu Vu W2) as(Lu2 & Gu2 & S2).
destruct(assignment_state _ _ _ _ A3)as(rv & Rv & ->).
assert(Nu2:has_word u2(strlit "node")node) by(unfold has_word;rewrite Lu2;exact Nu).
cbn[eval lv]in Rv;rewrite Nu2 in Rv;injection Rv as <-.
destruct(evaluate_invariants _ _ _ _ W1)as(D1 & _ & B1 & _);destruct(evaluate_invariants _ _ _ _ W2)as(D2 & _ & B2 & _).
assert(MemT:forall a,memory u2 a=if decide(a=(node+n2w 168)%w) then panSem.Word vn else if decide(a=(node+n2w 160)%w) then panSem.Word vp else memory s a)
by(intros a;rewrite S2,S1;reflexivity).
exists hp,live,kinds,node.
split.
- change(witness_pool_at u2 h hp out sec live kinds).
apply(witness_pool_transfer s u2 h hp out sec live kinds Pool(eq_trans Gu2 Gu)).
+ exact(witness_memory_branch_payload h hp kinds live node vp vn(memory s)(memory u2)Blocks In Kn Mem V MemT).
+ rewrite MemT;destruct(decide _)as[E|_];[exfalso;exact(handle_word_apart h hp node kinds live 168 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[trie_block_bytes];lia)E)|].
destruct(decide _)as[E|_];[exfalso;exact(handle_word_apart h hp node kinds live 160 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[trie_block_bytes];lia)E)|reflexivity].
- split;[change(witness_paths u2(w2n hp)lo live kinds);apply(witness_paths_node_writes s u2 hp node lo live kinds[160;168]Blocks In);
[intros o[<-|[<-|[]]];rewrite Kn;split;[cbn[trie_block_bytes];lia|intros[E|E];discriminate E|cbn[trie_block_bytes];lia|intros[E|E];discriminate E]
|rewrite D2;exact D1|rewrite B2;exact B1
|intros a Ch;rewrite MemT in Ch;destruct(decide _)as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|];destruct(decide _)as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction]
|exact Paths]|].
split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[apply bind_same|split;[right;exact In|split;[now left|split]]]]]].
+ intros k w Kk W;apply bind_other;[destruct Kk as[->| ->];discriminate|unfold has_word;rewrite Lu2,Lu;exact W].
+ left;apply bind_other;[discriminate|unfold has_word;rewrite Lu2,Lu;exact Go].
Qed.
Ltac hws H:=unfold has_word in *;cbn[set_var set_locals locals]in *;rewrite ?FLOOKUP_UPDATE;repeat(destruct(decide _));try congruence;exact H.
 
Theorem choice_branch_down {F}(s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=branch_block ->level<>klen ->
has_word s(strlit "go")(n2w 0) ->evaluate(ins_branch_down,s)=(None,t) ->choice_post s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & _) In Kn Ne Go Run.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
pose proof(w2n_lt hp)as HpL.
assert(Lt:w2n level<w2n klen).
{ destruct(N.eq_dec(w2n level)(w2n klen))as[E|E];[exfalso;apply Ne;rewrite <-(n2w_w2n level),<-(n2w_w2n klen),E;reflexivity|lia]. }
assert(Z1:(klen-level)%w<>n2w 0).
{ intro E0;rewrite(word_sub_n2w klen level Le)in E0;apply(f_equal w2n)in E0.
rewrite w2n_n2w,N.mod_small in E0 by(pose proof(w2n_lt klen);lia);change(w2n(n2w 0:word 64))with 0 in E0;lia. }
destruct(slice_suffix_nibble s key klen level(w2n hp)HpL(proj1 Ks)Le Z1)as(i & I & _ & Byte).
unfold ins_branch_down,key_at,lv in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(vi & u & Vi & Body & ->).
rewrite(loadbyte_sum s _ _ key level K Lv),Byte in Vi;injection Vi as <-.
set(s1:=set_var(strlit "idx")(ValWord(n2w i))s)in Body.
destruct(seq_done _ _ _ _ Body)as(u1 & A1 & B1);destruct(assignment_state _ _ _ _ A1)as(v1 & E1 & ->).
assert(N1:has_word s1(strlit "node")node)by(unfold s1;apply bind_other;[discriminate|exact N]).
cbn[eval]in E1;rewrite N1 in E1;injection E1 as <-.
set(s2:=set_var(strlit "r")(ValWord node)s1)in B1.
destruct(seq_done _ _ _ _ B1)as(u2 & A2 & B2);destruct(assignment_state _ _ _ _ A2)as(v2 & E2 & ->).
assert(N2:has_word s2(strlit "node")node)by(unfold s2;apply bind_other;[discriminate|exact N1]).
assert(I2:eval s2(Var Local(strlit "idx"))=Some(ValWord(n2w i)))by(cbn[eval];unfold s2,s1;change(has_word(set_var(strlit "r")(ValWord node)(set_var(strlit "idx")(ValWord(n2w i))s))(strlit "idx")(n2w i));apply bind_other;[discriminate|apply bind_same]).
pose proof(slot_expr_address s2 _ _ node i N2 I2)as Ad2.
destruct(load_scalar_word s2 _ _ v2 Ad2 E2)as(nn & -> & Mn).
set(s3:=set_var(strlit "next_node")(ValWord nn)s2)in B2.
destruct(seq_done _ _ _ _ B2)as(u3 & A3 & B3);destruct(assignment_state _ _ _ _ A3)as(v3 & E3 & ->).
assert(N3:has_word s3(strlit "node")node)by(unfold s3;apply bind_other;[discriminate|exact N2]).
assert(I3:eval s3(Var Local(strlit "idx"))=Some(ValWord(n2w i)))by(cbn[eval];unfold s3;change(has_word(set_var(strlit "next_node")(ValWord nn)s2)(strlit "idx")(n2w i));apply bind_other;[discriminate|exact I2]).
rewrite(slot_expr_address s3 _ _ node i N3 I3)in E3;injection E3 as <-.
set(s4:=set_var(strlit "next_slot")(ValWord(slot_address node i))s3)in B3.
destruct(seq_done _ _ _ _ B3)as(u4 & A4 & A5);destruct(assignment_state _ _ _ _ A4)as(v4 & E4 & ->).
assert(L4:has_word s4(strlit "level")level)by(unfold s4,s3,s2,s1;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|exact Lv]]]]).
cbn[eval extra.OPT_MMAP]in E4;rewrite L4 in E4;cbn in E4;rewrite(proj1 WORD_ADD_0)in E4;injection E4 as <-.
destruct(assignment_state _ _ _ _ A5)as(v5 & E5 & ->);cbn[eval]in E5;injection E5 as <-.
assert(Step:w2n(level+n2w 1)%w=w2n level+1)by(rewrite word_add_n2w_w2n_l||(apply frame_slot_offset;pose proof(w2n_lt klen);lia)).
destruct Mem as((Graph & _ & _ & Edges & _) & _).
destruct(Graph node In)as(_ & Ed);rewrite Kn in Ed;cbn[stored_edges]in Ed;specialize(Ed i I).
pose proof(Edges node In)as En;rewrite Kn in En;specialize(En i I).
unfold slot_at in Ed,En;change(memory s2(slot_address node i)=panSem.Word nn)in Mn;change(memory s(slot_address node i)=panSem.Word nn)in Mn;rewrite Mn in Ed,En;cbn[theWord]in Ed,En.
subst s1 s2 s3 s4.
exists hp,live,kinds,node.
split;[exact Pool|split;[exact Paths|split;[lia|split;[intros n I0;now left|split;[intros n I0;auto|]]]]].
split;[apply leave_word;[discriminate|hws N]|split;[right;exact In|split;[now left|split]]].
- intros k w Kk W;apply leave_word;[destruct Kk as[->| ->];discriminate|];destruct Kk as[->| ->];hws W.
- right;split;[apply leave_word;[discriminate|apply bind_same]|].
exists nn,(slot_address node i),(level+n2w 1)%w.
split;[apply leave_word;[discriminate|hws N]|split;[apply leave_word;[discriminate|hws N]|split;[apply leave_word;[discriminate|hws N]|]]].
split;[reflexivity|split;[|split;[lia|split;[exact Ks|split;[exact V|]]]]].
+ split;[exact In|split;[right;split;[exact Kn|exists i;auto]|split;[exact Mn|split;[exact Ed|exact En]]]].
+ intros k w Kk W;apply leave_word;[destruct Kk as[->|[->|[->| ->]]];discriminate|];destruct Kk as[->|[->|[->| ->]]];hws W.
Qed.
 
Theorem choice_ext {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ins_ext s ->aligned 3 hp ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=extension_block ->
has_word s(strlit "go")(n2w 0) ->
evaluate(ins_ext,s)=(None,t) ->choice_post s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros M B At HAl(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & _) In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(witness_paths_slice s(w2n hp)lo live kinds node Paths In ltac:(right;exact Kn))as(seg & sl & K32 & K40 & KsE).
destruct(memory s(node+n2w 48)%w)as[child]eqn:K48.
pose proof Mem as((Graph & _ & _ & Edges & _) & _).
assert(Lc:live_child live child)by(destruct(Graph node In)as(_ & Ed);rewrite Kn in Ed;cbn[stored_edges]in Ed;rewrite K48 in Ed;exact Ed).
assert(Cn:child<>node)by(pose proof(Edges node In)as En;rewrite Kn in En;rewrite K48 in En;exact En).
unfold ins_ext in Run,At.
destruct(normal_decl _ _ _ _ _ _ Run)as(v1 & u1 & A1 & R1 & ->).
pose proof(node_field_value s node 32 seg v1 N K32 A1) as ->.
set(a1:=set_var(strlit "seg")(ValWord seg)s) in *.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ A1 eq_refl))as At1.
assert(N1:has_word a1(strlit "node")node) by(unfold a1;apply bind_other;[discriminate|exact N]).
destruct(normal_decl _ _ _ _ _ _ R1)as(v2 & u2 & A2 & R2 & ->).
pose proof(node_field_value a1 node 40 sl v2 N1 K40 A2) as ->.
set(a2:=set_var(strlit "sl")(ValWord sl)a1) in *.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ a1 _ A2 eq_refl))as At2.
assert(W2:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->has_word s k w ->has_word a2 k w)
by(intros k w X Y W;unfold a2,a1;apply bind_other;[congruence|apply bind_other;[congruence|exact W]]).
pose proof(normal_bind_clock _ _ _ _ _ _ _ R2)as Ck.
destruct(normal_bind _ _ _ _ _ _ _ R2) as (vs & b & ls & sh & pv & z & u3 & Args & Look & Cpl & Rest & ->).
assert(Seg2:has_word a2(strlit "seg")seg)by(unfold a2;apply bind_other;[discriminate|apply bind_same]).
assert(Sl2:has_word a2(strlit "sl")sl)by apply bind_same.
assert(K2:has_word a2(strlit "key")key)by(apply W2;[discriminate..|exact K]).
assert(Lv2:has_word a2(strlit "level")level)by(apply W2;[discriminate..|exact Lv]).
assert(Kl2:has_word a2(strlit "klen")klen)by(apply W2;[discriminate..|exact Kl]).
assert(Lk:lookup_code guest_table(strlit "common_prefix_length")vs=Some(b,(ls,sh)))by(rewrite <-C;exact Look).
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs b ls sh Lk(set_locals ls(dec_clock a2))z _ C Cpl) as Obs.
assert(Enter:QJ.entry_call a2(strlit "common_prefix_length")[lv "seg";lv "sl";key_at;key_rest]b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
cbn [extra.OPT_MMAP eval key_at key_rest lv] in Args;rewrite Seg2,Sl2,K2,Lv2,Kl2 in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;change(code a2)with(code s)in Look;rewrite C,Q3Q.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cpl with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Al:has_word en(strlit "al")sl /\has_word en(strlit "bl")(klen-level)%w) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(common_prefix_length_bound en z sl(klen-level)%w pv C(proj1 Al)(proj2 Al)Cpl) as(pl & -> & B1 & B2).
rewrite(word_sub_n2w klen level Le),w2n_n2w,N.mod_small in B2 by(pose proof(w2n_lt klen);lia).
lazymatch type of Rest with evaluate(_,?st)=_=>set(a3:=st) in * end.
assert(Mem3:memory a3=memory s)by exact(f_equal fst Obs).
assert(G3:globals a3=globals s)by exact(f_equal snd Obs).
destruct(evaluate_invariants _ _ _ _ Cpl)as(D3 & _ & Be3 & _).
assert(W3:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "pl" ->has_word s k w ->has_word a3 k w).
{ intros k w X Y Z W;unfold a3,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact(W2 k w X Y W)]. }
assert(Pl3:has_word a3(strlit "pl")pl)by apply bind_same.
assert(Sl3:has_word a3(strlit "sl")sl)by(unfold a3,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Sl2]).
assert(G:eval a3(Cmp asm.Equal(lv "pl")(lv "sl"))=Some(ValWord(if bool_decide(pl=sl) then n2w 1 else n2w 0)))
by(cbn[eval lv];rewrite Pl3,Sl3;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At2(continuation_run _ _ _ _ _ _ _ _ _ _ _
Enter Cpl eq_refl eq_refl))as At3.
pose proof(reached_child _ _ _ _ _ _ At3(branch_run _ _ _ a3 _ G))as AtB.
assert(Kp:has_word a3(strlit "key")key)by(apply W3;[discriminate..|exact K]).
assert(Klp:has_word a3(strlit "klen")klen)by(apply W3;[discriminate..|exact Kl]).
assert(Lvp:has_word a3(strlit "level")level)by(apply W3;[discriminate..|exact Lv]).
assert(Np:has_word a3(strlit "node")node)by(apply W3;[discriminate..|exact N]).
assert(Vpp:has_word a3(strlit "vptr")vp)by(apply W3;[discriminate..|exact Vp]).
assert(Vnp:has_word a3(strlit "vlen")vn)by(apply W3;[discriminate..|exact Vn]).
assert(Gop:has_word a3(strlit "go")(n2w 0))by(apply W3;[discriminate..|exact Go]).
assert(Segp:has_word a3(strlit "seg")seg)by(unfold a3,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Seg2]).
assert(Pool3:witness_pool_at a3 h hp out sec live kinds)by exact(witness_pool_same s a3 h hp out sec live kinds Mem3 G3 Pool).
assert(Paths3:witness_paths a3(w2n hp)lo live kinds)by exact(witness_paths_same s a3 _ _ _ _ Mem3 D3 Be3 Paths).
assert(Ks3:witness_key_slice a3(w2n hp)lo live kinds key klen)by exact(witness_key_slice_same s a3 _ _ _ _ _ _ Mem3 D3 Be3 Ks).
assert(KeepT:forall u k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen" \/k=strlit "go") ->
has_word u k w ->has_word(leave_local s(leave_local a1(leave_local a2 u(strlit "pl"))(strlit "sl"))(strlit "seg"))k w).
{ intros u k w Kk W;apply leave_word;[destruct Kk as[->|[->|[->|[->|[->|[->| ->]]]]]];discriminate|].
apply leave_word;[destruct Kk as[->|[->|[->|[->|[->|[->| ->]]]]]];discriminate|].
apply leave_word;[destruct Kk as[->|[->|[->|[->|[->|[->| ->]]]]]];discriminate|exact W]. }
assert(KeepS:forall k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen" \/k=strlit "go") ->
has_word s k w ->has_word a3 k w).
{ intros k w Kk W;apply W3;[destruct Kk as[->|[->|[->|[->|[->|[->| ->]]]]]];discriminate..|exact W]. }
destruct(bool_decide(pl=sl))eqn:Eq.
-  
apply(proj1(bool_decide_spec _))in Eq;subst pl.
rewrite take_true in Rest by exact G.
unfold ins_ext_match in Rest.
destruct(seq_done _ _ _ _ Rest)as(b1 & X1 & Y1);destruct(assignment_state _ _ _ _ X1)as(r1 & E1 & ->).
cbn[eval lv]in E1;rewrite Np in E1;injection E1 as <-.
set(b1:=set_var(strlit "r")(ValWord node)a3)in Y1.
destruct(seq_done _ _ _ _ Y1)as(b2 & X2 & Y2);destruct(assignment_state _ _ _ _ X2)as(r2 & E2 & ->).
assert(Nb1:has_word b1(strlit "node")node)by(unfold b1;apply bind_other;[discriminate|exact Np]).
pose proof(increment_eval _ _ _ (n2w 48) Nb1)as A48;unfold increment in A48.
destruct(load_scalar_word b1 _ _ r2 A48 E2)as(cw & -> & Mw).
change(memory a3(node+n2w 48)%w=panSem.Word cw)in Mw;rewrite Mem3,K48 in Mw;injection Mw as <-.
set(b2:=set_var(strlit "next_node")(ValWord child)b1)in Y2.
destruct(seq_done _ _ _ _ Y2)as(b3 & X3 & Y3);destruct(assignment_state _ _ _ _ X3)as(r3 & E3 & ->).
assert(Nb2:has_word b2(strlit "node")node)by(unfold b2;apply bind_other;[discriminate|exact Nb1]).
assert(A3:eval b2(Op asm.Add[lv "node";panLang.Const(n2w 48)])=Some(ValWord(node+n2w 48)%w))
by(unfold has_word in Nb2;cbn[eval extra.OPT_MMAP lv];rewrite Nb2;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite A3 in E3;injection E3 as <-.
set(b3:=set_var(strlit "next_slot")(ValWord(node+n2w 48)%w)b2)in Y3.
destruct(seq_done _ _ _ _ Y3)as(b4 & X4 & X5);destruct(assignment_state _ _ _ _ X4)as(r4 & E4 & ->).
assert(Lb3:has_word b3(strlit "level")level)by(unfold b3,b2,b1;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|exact Lvp]]]).
assert(Pb3:has_word b3(strlit "pl")sl)by(unfold b3,b2,b1;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|exact Pl3]]]).
cbn[eval extra.OPT_MMAP lv]in E4;rewrite Lb3,Pb3 in E4;cbn in E4;rewrite(proj1 WORD_ADD_0)in E4;injection E4 as <-.
destruct(assignment_state _ _ _ _ X5)as(r5 & E5 & ->);cbn[eval]in E5;injection E5 as <-.
assert(Sum:w2n(level+sl)%w=w2n level+w2n sl).
{ rewrite <-(n2w_w2n sl) at 1;apply frame_slot_offset;pose proof(w2n_lt klen);lia. }
subst b1 b2 b3.
exists hp,live,kinds,node.
split;[exact Pool3|split;[exact Paths3|split;[lia|split;[intros n I0;now left|split;[intros n I0;auto|]]]]].
assert(Lv3:forall k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen") ->has_word s k w ->
has_word(set_var(strlit "go")(ValWord(n2w 1))(set_var(strlit "next_level")(ValWord(level+sl)%w)(set_var(strlit "next_slot")(ValWord(node+n2w 48)%w)
(set_var(strlit "next_node")(ValWord child)(set_var(strlit "r")(ValWord node)a3)))))k w).
{ intros k w Kk W;pose proof(KeepS k w ltac:(destruct Kk as[->|[->|[->|[->|[->| ->]]]]];auto 8) W)as X.
apply bind_other;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|].
apply bind_other;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|].
apply bind_other;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|].
apply bind_other;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|].
apply bind_other;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|exact X]. }
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|apply leave_word;[discriminate|hws Np]]]|].
split;[right;exact In|split;[now left|split]].
+ intros k w Kk W;apply KeepT;[destruct Kk as[->| ->];auto 8|apply Lv3;[destruct Kk as[->| ->];auto 8|exact W]].
+ right;split;[apply leave_word;[discriminate|apply leave_word;[discriminate|apply leave_word;[discriminate|apply bind_same]]]|].
exists child,(node+n2w 48)%w,(level+sl)%w.
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|apply leave_word;[discriminate|hws Np]]]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|apply leave_word;[discriminate|hws Np]]]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|apply leave_word;[discriminate|hws Np]]]|].
split;[reflexivity|split].
* split;[exact In|split;[left;split;[exact Kn|reflexivity]|split;[change(memory a3(node+n2w 48)%w=panSem.Word child);rewrite Mem3;exact K48|split;[exact Lc|exact Cn]]]].
* split;[rewrite Sum;lia|split;[exact(witness_key_slice_same a3 _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Ks3)|split;[exact V|]]].
intros k w Kk W;apply KeepT;[destruct Kk as[->|[->|[->| ->]]];auto 8|apply Lv3;[destruct Kk as[->|[->|[->| ->]]];auto 8|exact W]].
-  
assert(Ne:pl<>sl)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
rewrite take_false in Rest by exact G.
unfold ins_ext_split in Rest.
assert(LtS:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[E0|E0];[exfalso;apply Ne;rewrite <-(n2w_w2n pl),<-(n2w_w2n sl),E0;reflexivity|lia]).
pose proof(normal_bind_clock _ _ _ _ _ _ _ Rest)as Ck2.
destruct(normal_bind _ _ _ _ _ _ _ Rest) as (vs2 & b2 & ls2 & sh2 & bv & z5 & u5 & Args2 & Look2 & Split & Cont & ->).
assert(Enter2:QJ.entry_call a3(strlit "_split_extension")[lv "node";key_at;key_rest;lv "vptr";lv "vlen";lv "pl"]b2 ls2 sh2)
by(exists vs2;split;[exact Args2|split;[exact Look2|exact Ck2]]).
pose proof(reached_child _ _ _ _ _ _ AtB(bound_run _ _ _ _ _ _ _ _ _ Enter2))as AtS.
assert(D2:FLOOKUP guest_table(strlit "_split_extension")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One);(strlit "pl",One)],(function_body guestFn__split_extension,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP eval key_at key_rest lv] in Args2;rewrite Np,Kp,Lvp,Klp,Vpp,Vnp,Pl3 in Args2;cbn in Args2;rewrite !(proj1 WORD_ADD_0)in Args2;injection Args2 as <-.
unfold lookup_code in Look2;change(code a3)with(code z)in Look2.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C),D2 in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Split with evaluate(_,?st)=_=>set(c:=st)in * end.
assert(Hc:has_word c(strlit "node")node /\has_word c(strlit "rk")(key+level)%w /\has_word c(strlit "rl")(klen-level)%w /\
has_word c(strlit "vptr")vp /\has_word c(strlit "vlen")vn /\has_word c(strlit "pl")pl).
{ unfold c,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(Hn & Hrk & Hrl & Hvp & Hvn & Hpl).
assert(Pc:witness_pool_at c h hp out sec live kinds)by exact Pool3.
assert(Pac:witness_paths c(w2n hp)lo live kinds)by exact Paths3.
assert(Ksc:witness_key_slice c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(word_sub_n2w klen level Le);rewrite <-(n2w_w2n level) at 1.
change(witness_key_slice a3(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(witness_key_slice_suffix a3 _ lo live kinds key klen(w2n level)HpL Ks3 Le). }
assert(LeR:w2n pl<=w2n(klen-level)%w)by(rewrite(word_sub_n2w klen level Le),w2n_n2w,N.mod_small by(pose proof(w2n_lt klen);lia);lia).
assert(Lsl:forall key' len',memory c(node+n2w 32)%w=panSem.Word key' ->memory c(node+n2w 40)%w=panSem.Word len' ->w2n pl<w2n len').
{ intros key' len' _ L40;change(memory a3(node+n2w 40)%w=panSem.Word len')in L40;rewrite Mem3,K40 in L40;injection L40 as <-;exact LtS. }
destruct(witness_split_extension start c z5 h hp out sec live kinds node(key+level)%w(klen-level)%w pl vp vn bv lo M B AtS Pc HAl In Kn V
Hn Hrk Hrl Hpl Hvp Hvn Pac Ksc LeR Lsl Split)as(-> & (hp1 & more & ks & P1 & Rh1 & G1 & Up1 & Old1 & Q1) & Dz5 & Bz5 & Fz5).
assert(Dm5:memaddrs z5=memaddrs s)by(rewrite Dz5;exact D3).
assert(Be5:be z5=be s)by(rewrite Bz5;exact Be3).
assert(Mm5:forall a,w2n a<w2n hp ->memory z5 a=memory s a)by(intros a A0;rewrite Fz5 by exact A0;change(memory a3 a=memory s a);rewrite Mem3;reflexivity).
set(e:=set_var(strlit "br")(ValWord hp)(set_locals(locals a3)z5))in Cont.
assert(We:forall k w,k<>strlit "br" ->has_word a3 k w ->has_word e k w)by(intros k w X W;unfold e;apply bind_other;[congruence|exact W]).
assert(Br5:has_word e(strlit "br")hp)by apply bind_same.
assert(Pe1:witness_pool_at e h hp1 out sec more ks)by exact P1.
assert(Qe1:witness_paths e(w2n hp1)lo more ks)by exact Q1.
assert(KeepE:forall u k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "go") ->has_word u k w ->
has_word(leave_local s(leave_local a1(leave_local a2(leave_local a3 u(strlit "br"))(strlit "pl"))(strlit "sl"))(strlit "seg"))k w).
{ intros u k w Kk W;apply KeepT;[destruct Kk as[->|[->| ->]];auto 8|apply leave_word;[destruct Kk as[->|[->| ->]];discriminate|exact W]]. }
assert(KeepA:forall k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "go") ->has_word s k w ->has_word e k w).
{ intros k w Kk W;apply We;[destruct Kk as[->|[->| ->]];discriminate|apply KeepS;[destruct Kk as[->|[->| ->]];auto 8|exact W]]. }
assert(PlE:has_word e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
assert(GE:exists w0,eval e(Cmp asm.Lower(panLang.Const(n2w 0))(lv "pl"))=Some(ValWord w0))by(eexists;cbn[eval lv];unfold has_word in PlE;rewrite PlE;reflexivity).
destruct(if_eval_word e _ _ _ u5 GE Cont)as(gw & Gw & Rb).
pose proof(reached_child _ _ _ _ _ _ AtB(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter2 Split eq_refl eq_refl))as AtC.
pose proof(reached_child _ _ _ _ _ _ AtC(branch_run _ _ _ e _ Gw))as AtW.
destruct(negb(bool_decide(gw=n2w 0))).
+ destruct(assignment_call _ _ _ _ _ Rb) as(vs3 & pc3 & ls3 & rt3 & v3 & z6 & Args3 & Look3 & Call3 & ->).
assert(Ck3:clock e<>0).
{ intro Z0;unfold assign_r in Rb;rewrite evaluate_eqn in Rb;cbn[evaluate_body]in Rb;rewrite Args3,Look3,Z0 in Rb;discriminate Rb. }
assert(Enter3:QJ.entry_call e(strlit "node_new_ext")_ pc3 ls3 rt3)by(exists vs3;split;[exact Args3|split;[exact Look3|exact Ck3]]).
pose proof(reached_child _ _ _ _ _ _ AtW(called_run _ _ _ _ _ _ _ Enter3))as AtX.
assert(D3x:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
assert(Se:has_word e(strlit "seg")seg)by(apply We;[discriminate|exact Segp]).
assert(Pe:has_word e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
cbn [extra.OPT_MMAP eval lv] in Args3;rewrite Se,Pe,Br5 in Args3;injection Args3 as <-.
unfold lookup_code in Look3;change(code e)with(code z5)in Look3.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Split)(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C)),D3x in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in * end.
assert(Hx:has_word c3(strlit "nib")seg /\has_word c3(strlit "nlen")pl /\has_word c3(strlit "child")hp).
{ unfold c3,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hx as(X1 & X2 & X3).
assert(Pc3:witness_pool_at c3 h hp1 out sec more ks)by exact P1.
assert(Qc3:witness_paths c3(w2n hp1)lo more ks)by exact Q1.
assert(Kc3:witness_key_slice c3(w2n hp1)lo more ks seg pl).
{ change(witness_key_slice z5(w2n hp1)lo more ks seg pl).
apply(witness_key_slice_grow s z5 hp hp1 lo live kinds more ks seg pl HAl G1 Dm5 Be5);
[intros a A0;apply Mm5;lia|exact Up1|intros n I0;exact(proj2(Old1 n I0))|exact(witness_key_slice_prefix s _ lo live kinds seg sl pl KsE B1)]. }
pose proof(witness_new_ext_paths start c3 z6 h hp1 out sec more ks seg pl hp v3 lo M B AtX Pc3 Rh1 X1 X2 X3 Qc3 Kc3 Call3)as PZ.
destruct(witness_pool_new_ext start c3 z6 h hp1 out sec more ks seg pl hp v3 M B AtX Pc3 Rh1 X1 X2 X3 Call3)as(-> & _ & _ & Pool').
pose proof P1 as(_ & _ & _ & _ & _ & _ & Blocks1 & _).
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 Pool'))))))) hp1(or_intror eq_refl))as Fit.
exists(heap_next hp1(n2w 56)),(fun x=>more x \/x=hp1),(extended_kind ks hp1 extension_block),hp1.
split;[exact Pool'|split;[exact PZ|split;[lia|split]]].
* intros n[I0| ->];[destruct(Up1 n I0)as[J|U];[now left|right;lia]|right;lia].
* split.
-- intros n I0;destruct(Old1 n I0)as(J & K1);split;[now left|].
unfold extended_kind;destruct(decide(n=hp1))as[->|];[pose proof(proj1 Blocks1 hp1 J);pose proof(trie_minimum_block(ks hp1));lia|exact K1].
-- split;[apply leave_word;[discriminate|apply leave_word;[discriminate|apply leave_word;[discriminate|apply leave_word;[discriminate|apply bind_same]]]]|split;[right;right;reflexivity|split;[right;lia|split]]].
++ intros k w Kk W;apply KeepE;[destruct Kk as[->| ->];auto|apply bind_other;[destruct Kk as[->| ->];discriminate|exact(KeepA k w ltac:(destruct Kk as[->| ->];auto) W)]].
++ left;apply KeepE;[auto|apply bind_other;[discriminate|exact(KeepA(strlit "go")_(or_intror(or_intror eq_refl))Go)]].
+ destruct(assignment_state _ _ _ _ Rb)as(rv & Rv & ->).
cbn[eval lv]in Rv;rewrite Br5 in Rv;injection Rv as <-.
exists hp1,more,ks,hp.
split;[exact Pe1|split;[exact Qe1|split;[exact G1|split;[exact Up1|split;[intros n I0;exact(Old1 n I0)|]]]]].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|apply leave_word;[discriminate|apply leave_word;[discriminate|apply bind_same]]]]|split;[exact Rh1|split;[right;lia|split]]].
* intros k w Kk W;apply KeepE;[destruct Kk as[->| ->];auto|apply bind_other;[destruct Kk as[->| ->];discriminate|exact(KeepA k w ltac:(destruct Kk as[->| ->];auto) W)]].
* left;apply KeepE;[auto|apply bind_other;[discriminate|exact(KeepA(strlit "go")_(or_intror(or_intror eq_refl))Go)]].
Qed.
Lemma choice_post_lift {F}(s s2 t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
(forall k w,(k=strlit "slot" \/k=strlit "result" \/k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen") ->has_word s k w ->has_word s2 k w) ->
choice_post s2 t h hp out sec live kinds lo key klen level vp vn node ->choice_post s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros W(hp' & more & ks & r & P & Q & G & U & O & R & L & Fr & Kp & Ch);exists hp',more,ks,r.
do 8(split;[assumption|]).
split;[intros k w Kk X;apply Kp;[exact Kk|apply W;[destruct Kk as[->| ->];auto 8|exact X]]|].
destruct Ch as[Z|(Go & nn & ns & nl & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9)];[now left|right].
split;[exact Go|exists nn,ns,nl;do 8(split;[assumption|])].
intros k w Kk X;apply A9;[exact Kk|apply W;[destruct Kk as[->|[->|[->| ->]]];auto 8|exact X]].
Qed.
 
Theorem choice_leaf {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ins_leaf s ->aligned 3 hp ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=leaf_block ->
has_word s(strlit "go")(n2w 0) ->evaluate(ins_leaf,s)=(None,t) ->choice_post s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros M B At HAl(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & _) In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(assignment_call _ _ _ _ _ Run) as(vs & pc & ls & rt & v & z & Args & Look & Call & ->).
assert(Ck:clock s<>0).
{ intro Z;unfold ins_leaf,assign_r in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "_insert_into_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP guest_table(strlit "_insert_into_leaf")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP eval key_at key_rest lv] in Args;rewrite N,K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
assert(Hc:has_word c(strlit "node")node /\has_word c(strlit "rk")(key+level)%w /\has_word c(strlit "rl")(klen-level)%w /\
has_word c(strlit "vptr")vp /\has_word c(strlit "vlen")vn).
{ unfold c,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3 & H4 & H5).
assert(Sc:witness_setter_at c h vp vn hp out sec live kinds)by(apply(proj2(witness_setter_at_pool c h vp vn hp out sec live kinds));exact(conj Pool V)).
assert(Pac:witness_paths c(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:witness_key_slice c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(word_sub_n2w klen level Le);rewrite <-(n2w_w2n level) at 1.
change(witness_key_slice s(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(witness_key_slice_suffix s _ lo live kinds key klen(w2n level)HpL Ks Le). }
destruct(witness_insert_into_leaf_paths start c z h hp out sec live kinds node(key+level)%w(klen-level)%w vp vn v lo M B AtL Sc In Kn HAl Pac Ksc H1 H2 H3 H4 H5 Call)
as(r & -> & Fr & (hp' & more & ks & P & R & G & Up & Old & Q)).
exists hp',more,ks,r.
split;[exact P|split;[exact Q|split;[exact G|split;[exact Up|split;[exact Old|]]]]].
split;[apply bind_same|split;[exact R|split;[exact Fr|split]]].
- intros k w Kk W;apply bind_other;[destruct Kk as[->| ->];discriminate|exact W].
- left;apply bind_other;[discriminate|exact Go].
Qed.
 
Lemma choice_pre_invalidate {F}(s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
code s=guest_table ->choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->
evaluate(invalidate_site,s)=(None,t) ->choice_pre t h hp out sec live kinds lo key klen level vp vn node /\locals t=locals s.
Proof.
intros C(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & Lc) In Run.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(w2n_lt hp)as HpL;pose proof(proj1 Blocks node In)as NF;pose proof(trie_minimum_block(kinds node)).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
destruct(invalidate_call_words s t node C N Run)as(G & W).
assert(Loc:locals t=locals s).
{ destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & u & _ & _ & _ & _ & ->);reflexivity. }
assert(St:witness_setter_at t h vp vn hp out sec live kinds).
{ apply(witness_setter_invalidate s t h vp vn hp out sec live kinds node C);[apply(proj2(witness_setter_at_pool _ _ _ _ _ _ _ _ _));exact(conj Pool V)|exact In|exact N|exact Run]. }
destruct(proj1(witness_setter_at_pool _ _ _ _ _ _ _ _ _)St)as(Pt & Vt).
assert(Wo:forall a,memory t a<>memory s a ->exists o,List.In o[8;16;24] /\a=(node+n2w o)%w).
{ intros a Ch;rewrite W in Ch;destruct(decide _)as[I|_];[|contradiction].
destruct I as[<-|[<-|[<-|[]]]];[exists 8|exists 16|exists 24];(split;[cbn;tauto|reflexivity]). }
assert(Ex:forall a,memory t a<>memory s a ->live_node_cell live kinds a \/w2n hp<=w2n a).
{ intros a Ch;left;destruct(Wo a Ch)as(o & Io & ->);exists node;split;[exact In|].
destruct Io as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia. }
split;[|exact Loc].
split;[exact Pt|split;[|split;[exact Vt|split;[exact(witness_key_slice_writes s t _ _ _ _ _ _ HpL D Be Ex Ks)|split;[exact Le|]]]]].
- apply(witness_paths_node_writes s t hp node lo live kinds[8;16;24]Blocks In);[|exact D|exact Be|exact Wo|exact Paths].
intros o Io;split;[destruct Io as[<-|[<-|[<-|[]]]];lia|intros _;destruct Io as[<-|[<-|[<-|[]]]];split;discriminate].
- unfold has_word in *;rewrite Loc;tauto.
Qed.
Lemma choice_post_leave {F}(s2 u s0:state 64 F) k h hp out sec live kinds lo key klen level vp vn node:
k<>strlit "r" ->k<>strlit "go" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->
k<>strlit "slot" ->k<>strlit "result" ->k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "vptr" ->k<>strlit "vlen" ->
choice_post s2 u h hp out sec live kinds lo key klen level vp vn node ->choice_post s2(leave_local s0 u k)h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11(hp' & more & ks & r & P & Q & G & U & O & R & L & Fr & Kp & Ch);exists hp',more,ks,r.
split;[exact P|split;[exact Q|split;[exact G|split;[exact U|split;[exact O|]]]]].
split;[apply leave_word;[congruence|exact R]|split;[exact L|split;[exact Fr|split]]].
- intros k0 w Kk W;apply leave_word;[destruct Kk as[->| ->];congruence|exact(Kp k0 w Kk W)].
- destruct Ch as[Z|(Go & nn & ns & nl & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9)];[left;apply leave_word;[congruence|exact Z]|right].
split;[apply leave_word;[congruence|exact Go]|exists nn,ns,nl].
split;[apply leave_word;[congruence|exact A1]|split;[apply leave_word;[congruence|exact A2]|split;[apply leave_word;[congruence|exact A3]|]]].
split;[exact A4|split;[exact A5|split;[exact A6|split;[exact A7|split;[exact A8|]]]]].
intros k0 w Kk W;apply leave_word;[destruct Kk as[->|[->|[->| ->]]];congruence|exact(A9 k0 w Kk W)].
Qed.
 
Theorem choice_kind {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ins_kind s ->aligned 3 hp ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->has_word s(strlit "go")(n2w 0) ->
evaluate(ins_kind,s)=(None,t) ->choice_post s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros M B At HAl Pre In Go Run.
pose proof Pre as(Pool & _ & _ & _ & _ & K & Kl & Lv & Vp & Vn & N & _).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & Mem & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
unfold ins_kind in Run,At.
destruct(normal_decl _ _ _ _ _ _ Run)as(vk & u & Ek & Body & ->).
pose proof(increment_eval _ _ _ (n2w 0) N)as A0;unfold increment in A0.
destruct(load_scalar_word s _ _ vk A0 Ek)as(tag & -> & Mt).
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=trie_block_tag(kinds node)).
{ destruct Mem as((Graph & _) & _);destruct(Graph node In)as(T & _);rewrite Mt in T;exact T. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ek eq_refl))as At1.
set(s1:=set_var(strlit "k")(ValWord tag)s)in Body.
assert(W1:forall k0 w,k0<>strlit "k" ->has_word s k0 w ->has_word s1 k0 w)by(intros k0 w X W;unfold s1;apply bind_other;[congruence|exact W]).
assert(K1:has_word s1(strlit "k")tag)by apply bind_same.
destruct(seq_done _ _ _ _ Body)as(u1 & Gd & Rest1).
assert(G0:eval s1(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(tag=n2w 0) then n2w 1 else n2w 0)))
by(pose proof K1 as K1';unfold has_word in K1';cbn[eval lv];rewrite K1';reflexivity).
assert(NH:kinds node<>hashed_block).
{ intro Hk;rewrite Hk in Tag;cbn in Tag;subst tag.
refine(mpt_fail_taken(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))[panLang.Const(n2w 2)]s1 u1(n2w 1)C _ _ Gd);
[rewrite G0;reflexivity|intro E0;apply(f_equal w2n)in E0;vm_compute in E0;discriminate E0]. }
pose proof(mpt_fail_guard _ _ s1 u1 C Gd)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Gd))as At2.
destruct(seq_done _ _ _ _ Rest1)as(u2 & Inv & Disp).
pose proof(reached_child _ _ _ _ _ _ At2(seq_left_run _ _ _))as AtI.
assert(Pre1:choice_pre s1 h hp out sec live kinds lo key klen level vp vn node).
{ destruct Pre as(P1 & P2 & P3 & P4 & P5 & _ & _ & _ & _ & _ & _ & P12).
split;[exact P1|split;[exact P2|split;[exact P3|split;[exact P4|split;[exact P5|]]]]].
split;[apply W1;[discriminate|exact K]|split;[apply W1;[discriminate|exact Kl]|split;[apply W1;[discriminate|exact Lv]|]]].
split;[apply W1;[discriminate|exact Vp]|split;[apply W1;[discriminate|exact Vn]|split;[apply W1;[discriminate|exact N]|exact P12]]]. }
destruct(choice_pre_invalidate s1 u2 h hp out sec live kinds lo key klen level vp vn node C Pre1 In Inv)as(Pre2 & Loc2).
assert(W2:forall k0 w,has_word s1 k0 w ->has_word u2 k0 w)by(intros k0 w X;unfold has_word;rewrite Loc2;exact X).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Inv))as AtD.
assert(Go2:has_word u2(strlit "go")(n2w 0))by(apply W2,W1;[discriminate|exact Go]).
assert(K2:has_word u2(strlit "k")tag)by(apply W2;exact K1).
apply(choice_post_lift s u2 _ h hp out sec live kinds lo key klen level vp vn node).
{ intros k0 w Kk X;apply W2,W1;[destruct Kk as[->|[->|[->|[->|[->| ->]]]]];discriminate|exact X]. }
apply choice_post_leave;try discriminate 1.
assert(G1:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(if bool_decide(tag=n2w 1) then n2w 1 else n2w 0)))
by(pose proof K2 as K2';unfold has_word in K2';cbn[eval lv];rewrite K2';reflexivity).
assert(G2:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(tag=n2w 2) then n2w 1 else n2w 0)))
by(pose proof K2 as K2';unfold has_word in K2';cbn[eval lv];rewrite K2';reflexivity).
destruct(kinds node)eqn:Kn;[contradiction| | |].
- cbn in Tag;subst tag;rewrite take_true in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtL.
exact(choice_leaf start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtL HAl Pre2 In Kn Go2 Disp).
- cbn in Tag;subst tag;rewrite take_false in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtE1;cbn in AtE1.
rewrite take_true in Disp by exact G2.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ u2 _ G2))as AtE;cbn in AtE.
exact(choice_ext start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtE HAl Pre2 In Kn Go2 Disp).
- cbn in Tag;subst tag;rewrite take_false in Disp by exact G1.
rewrite take_false in Disp by exact G2.
pose proof Pre2 as(_ & _ & _ & _ & _ & _ & Kl2 & Lv2 & _).
assert(GL:eval u2(Cmp asm.Equal(lv "level")(lv "klen"))=Some(ValWord(if bool_decide(level=klen) then n2w 1 else n2w 0)))
by(pose proof Kl2 as A;pose proof Lv2 as Bq;unfold has_word in A,Bq;cbn[eval lv];rewrite A,Bq;reflexivity).
unfold ins_branch in Disp.
destruct(bool_decide(level=klen))eqn:EL.
+ rewrite take_true in Disp by exact GL.
exact(choice_branch_value u2 u h hp out sec live kinds lo key klen level vp vn node Pre2 In Kn Go2 Disp).
+ rewrite take_false in Disp by exact GL.
assert(NeL:level<>klen)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
exact(choice_branch_down u2 u h hp out sec live kinds lo key klen level vp vn node Pre2 In Kn NeL Go2 Disp).
Qed.
 
Theorem choice_row {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ins_choice s ->aligned 3 hp ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->has_word s(strlit "go")(n2w 0) ->
evaluate(ins_choice,s)=(None,t) ->choice_post s t h hp out sec live kinds lo key klen level vp vn node.
Proof.
intros M B At HAl Pre Go Run.
pose proof Pre as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & N & Lc).
assert(G0:eval s(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(node=n2w 0) then n2w 1 else n2w 0)))
by(pose proof N as N';unfold has_word in N';cbn[eval lv];rewrite N';reflexivity).
unfold ins_choice in Run,At.
destruct(bool_decide(node=n2w 0))eqn:E.
- apply(proj1(bool_decide_spec _))in E;subst node.
rewrite take_true in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtL;cbn in AtL.
exact(choice_new_leaf start s t h hp out sec live kinds lo key klen level vp vn M B AtL Pre Go Run).
- rewrite take_false in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtK;cbn in AtK.
assert(In:live node).
{ destruct Lc as[Z|I];[|exact I].
subst node;exfalso;assert(X:n2w 0=@n2w 64 0)by reflexivity;apply(proj2(bool_decide_spec _))in X;congruence. }
exact(choice_kind start s t h hp out sec live kinds lo key klen level vp vn node M B AtK HAl Pre In Go Run).
Qed.
End Qbyh.

Module Qa1E.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD QAw Qom QaM4 QsH QIk QOK Qanf.
Import Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL QaQu Qa6 Qbfk QaWs Qu6 Qad.
Import Q5h QUk Qbho Qa96 Qbmk.
Import Qab2 Qvp Q0W Qer.
Import Qbml QkM QpJ Qs4 Qatc QeB Qbje Qln Qa4d Qa6M Qats QaY6 Qbfj QakJ QaC QeR.
Import Qbu1 Qbyg Qbjw Qbmj QbQ QhJ Quu.
Import Q5I Q3Q Ql0 Qme Qab QU Qarb Qau QxY.
Import Qbyh QaiD Qff Qje QgJ Qaez QaZ QaB Qba QacM QcR.

 
Definition ins_row:prog 64:=Dec(strlit "r")One(panLang.Const(n2w 0))(Dec(strlit "next_node")One(panLang.Const(n2w 0))
(Dec(strlit "next_slot")One(panLang.Const(n2w 0))(Dec(strlit "next_level")One(panLang.Const(n2w 0))
(Seq(Assign Local(strlit "go")(panLang.Const(n2w 0)))(Seq ins_choice(Seq write_parent_link rotate_cursor)))))).
Lemma insert_row_shape:insert_row=ins_row.
Proof. vm_compute;reflexivity. Qed.
Definition child_slot_of(kinds:word 64->trie_block_kind)(parent slot:word 64):=
(kinds parent=extension_block /\slot=(parent+n2w 48)%w) \/(kinds parent=branch_block /\exists i,i<16 /\slot=slot_address parent i).
 
Lemma write_parent_cells {F}(s t:state 64 F) h hp out sec live kinds slot r:
witness_pool_at s h hp out sec live kinds ->has_word s(strlit "slot")slot ->has_word s(strlit "r")r ->
(slot<>n2w 0 ->exists parent,live parent /\child_slot_of kinds parent slot /\r<>parent) ->
evaluate(write_parent_link,s)=(None,t) ->forall a,memory t a<>memory s a ->live_node_cell live kinds a.
Proof.
intros Pool Sl R Parent Run a X.
rewrite(parent_link_write s t slot r Sl R Run a)in X.
destruct(bool_decide(slot<>n2w 0 /\a=slot))eqn:Q;[|exfalso;apply X;reflexivity].
apply(proj1(bool_decide_spec _))in Q as(Nz & ->).
destruct(Parent Nz)as(p & Ip & Pk & _).
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blk & _).
pose proof(proj1 Blk p Ip)as PF;pose proof(w2n_lt hp)as HpL.
change(dimword 64)with 18446744073709551616 in HpL.
exists p;split;[exact Ip|].
destruct Pk as[(Kp & ->)|(Kp & i & I & ->)];rewrite Kp in PF|-*;cbn[trie_block_bytes]in PF|-*.
- rewrite frame_address by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold slot_address;rewrite frame_address by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
 
Definition ins_inv {F}(s:state 64 F) h hp out sec live kinds lo(key klen level vp vn node slot res:word 64):=
choice_pre s h hp out sec live kinds lo key klen level vp vn node /\
has_word s(strlit "slot")slot /\has_word s(strlit "result")res /\live_child live res /\
(slot=n2w 0 \/exists parent,live parent /\child_slot_of kinds parent slot /\node<>parent).
Definition ins_grown(hp:word 64)(live:word 64->Prop)(kinds:word 64->trie_block_kind)(hp':word 64) more ks:=
w2n hp<=w2n hp' /\(forall n,live n ->more n /\ks n=kinds n) /\(forall n,more n ->live n \/w2n hp<=w2n n).
Definition ins_done {F}(t:state 64 F) h hp out sec live kinds lo:=exists hp' more ks res,
witness_pool_at t h hp' out sec more ks /\witness_paths t(w2n hp')lo more ks /\ins_grown hp live kinds hp' more ks /\
has_word t(strlit "result")res /\live_child more res /\has_word t(strlit "go")(n2w 0).
Lemma ins_grown_trans hp live kinds hp1 m1 k1 hp2 m2 k2:
ins_grown hp live kinds hp1 m1 k1 ->ins_grown hp1 m1 k1 hp2 m2 k2 ->ins_grown hp live kinds hp2 m2 k2.
Proof.
intros(A1 & A2 & A3)(B1 & B2 & B3);split;[lia|split].
- intros n I;destruct(A2 n I)as(Mn & Kn);destruct(B2 n Mn)as(Mn2 & Kn2);split;[exact Mn2|congruence].
- intros n I;destruct(B3 n I)as[Mn|Ge];[destruct(A3 n Mn)as[L|Ge2];[now left|right;lia]|right;lia].
Qed.
Lemma ins_done_grow {F}(t:state 64 F) h hp out sec live kinds lo hp1 m1 k1:
ins_grown hp live kinds hp1 m1 k1 ->ins_done t h hp1 out sec m1 k1 lo ->ins_done t h hp out sec live kinds lo.
Proof.
intros Gr(hp2 & m2 & k2 & r2 & P & Q & Gr2 & R & L & Z);exists hp2,m2,k2,r2.
split;[exact P|split;[exact Q|split;[exact(ins_grown_trans _ _ _ _ _ _ _ _ _ Gr Gr2)|split;[exact R|split;[exact L|exact Z]]]]].
Qed.
 
Theorem ins_row_step {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node slot res:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ins_row s ->
ins_inv s h hp out sec live kinds lo key klen level vp vn node slot res ->
evaluate(ins_row,s)=(None,t) ->
ins_done t h hp out sec live kinds lo \/
(exists hp' more ks node' slot' level' res',ins_inv t h hp' out sec more ks lo key klen level' vp vn node' slot' res' /\
ins_grown hp live kinds hp' more ks /\has_word t(strlit "go")(n2w 1)).
Proof.
intros M B At(Pre & Sl & Rs & Lr & Cur) Run.
pose proof Pre as(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & Lc).
unfold ins_row in Run,At.
destruct(normal_decl _ _ _ _ _ _ Run)as(v1 & u1 & E1 & R1 & ->).
assert(v1=ValWord(n2w 0))as ->by(cbn in E1;congruence).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1 eq_refl))as At1.
destruct(normal_decl _ _ _ _ _ _ R1)as(v2 & u2 & E2 & R2 & ->).
assert(v2=ValWord(n2w 0))as ->by(cbn in E2;congruence).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2 eq_refl))as At2.
destruct(normal_decl _ _ _ _ _ _ R2)as(v3 & u3 & E3 & R3 & ->).
assert(v3=ValWord(n2w 0))as ->by(cbn in E3;congruence).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3.
destruct(normal_decl _ _ _ _ _ _ R3)as(v4 & u4 & E4 & R4 & ->).
assert(v4=ValWord(n2w 0))as ->by(cbn in E4;congruence).
pose proof(reached_child _ _ _ _ _ _ At3(dec_run _ _ _ _ _ _ E4 eq_refl))as At4.
destruct(seq_done _ _ _ _ R4)as(s5 & Ga & Rest).
pose proof(reached_child _ _ _ _ _ _ At4(seq_right_run _ _ _ _ Ga))as At5.
destruct(QaF5.assigned_value _ _ _ _ Ga)as(vg & Eg & ->).
assert(vg=ValWord(n2w 0))as ->by(cbn in Eg;congruence).
assert(W5:forall k w,k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->k<>strlit "go" ->
has_word s k w ->has_word(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0))
(set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))k w).
{ intros k w X1 X2 X3 X4 X5 W.
apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|exact W]]]]]. }
assert(Pre5:choice_pre(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0))
(set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))
h hp out sec live kinds lo key klen level vp vn node).
{ split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact K])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Kl])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Lv])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vp])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vn])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact N])|exact Lc]]]]]]. }
lazymatch type of Pre5 with choice_pre ?st _ _ _ _ _ _ _ _ _ _ _ _ _=>set(s5:=st)in * end.
assert(Go5:has_word s5(strlit "go")(n2w 0))by apply bind_same.
destruct(seq_done _ _ _ _ Rest)as(s6 & Ch & Tail).
pose proof(reached_child _ _ _ _ _ _ At5(seq_left_run _ _ _))as AtC.
assert(Site:ins_choice_site ins_choice=true)by(vm_compute;reflexivity).
destruct(reached_choice_aligned start s5 ins_choice hp M B Site AtC(proj1 Pool))as(HAl & _).
destruct(choice_row start s5 s6 h hp out sec live kinds lo key klen level vp vn node M B AtC HAl Pre5 Go5 Ch)
as(hp' & more & ks & r & P6 & Q6 & G6 & U6 & O6 & R6 & L6 & Fr & Kp & Chs).
destruct(seq_done _ _ _ _ Tail)as(s7 & Wp & Rot).
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blk & _).
assert(Par:slot<>n2w 0 ->exists parent,more parent /\child_slot_of ks parent slot /\r<>parent).
{ intros Nz;destruct Cur as[Z|(par & Ip & Cs & Np)];[contradiction|].
destruct(O6 par Ip)as(Mp & Kq);exists par;split;[exact Mp|split;[unfold child_slot_of in *;rewrite Kq;exact Cs|]].
destruct Fr as[->|Fr];[exact Np|].
intro E0;subst r;pose proof(proj1 Blk par Ip);pose proof(trie_minimum_block(kinds par));lia. }
assert(Sl6:has_word s6(strlit "slot")slot)by(apply Kp;[now left|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Sl])]).
assert(Rs6:has_word s6(strlit "result")res)by(apply Kp;[now right|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Rs])]).
pose proof(write_parent_cells s6 s7 h hp' out sec more ks slot r P6 Sl6 R6 Par Wp)as Cells.
destruct(witness_write_parent s6 s7 h hp' out sec more ks slot r lo P6 Q6 Sl6 R6 L6 Par Wp)as(P7 & Q7 & D7 & Be7 & Res7).
assert(W7:forall k w,k<>strlit "result" ->has_word s6 k w ->has_word s7 k w).
{ intros k w X W;unfold has_word in *;destruct Res7 as[(_ & L7)|(_ & L7 & _)];rewrite L7;[|exact W].
rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact W]. }
assert(Res7':exists res',has_word s7(strlit "result")res' /\live_child more res').
{ destruct Res7 as[(Z & L7)|(Nz & L7 & _)].
- exists r;split;[unfold has_word;rewrite L7,FLOOKUP_UPDATE;destruct(decide _);congruence|exact L6].
- exists res;split;[unfold has_word in *;rewrite L7;exact Rs6|destruct Lr as[Z|I];[now left|right;exact(proj1(O6 _ I))]]. }
destruct Res7' as(res' & Rr & Lr').
unfold rotate_cursor,final_level_copy in Rot.
destruct(seq_done _ _ _ _ Rot)as(s8 & A8 & Rot2);destruct(seq_done _ _ _ _ Rot2)as(s9 & A9 & A10).
destruct(QaF5.assigned_value _ _ _ _ A8)as(an & En & ->).
destruct(QaF5.assigned_value _ _ _ _ A9)as(asl & Es & ->).
destruct(QaF5.assigned_value _ _ _ _ A10)as(al & El & ->).
lazymatch goal with|-context[leave_local s ?T(strlit "r")]=>set(tt:=leave_local s T(strlit "r"))end.
assert(Up:forall k w,k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "level" ->
k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->has_word s7 k w ->
has_word tt k w).
{ intros k w X2 X3 X4 X5 X6 X7 X8 W;unfold tt.
apply leave_word;[congruence|apply leave_word;[congruence|apply leave_word;[congruence|apply leave_word;[congruence|]]]].
apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|exact W]]]. }
destruct Chs as[Z6|(Go6 & nn & ns & nl & Nn & Ns & Nl & Er & Cu & Nlb & Ks6 & Sv & A9k)].
- left;exists hp',more,ks,res'.
split;[exact P7|split;[exact Q7|split;[split;[exact G6|split;[exact O6|exact U6]]|split]]].
+ apply Up;try discriminate;exact Rr.
+ split;[exact Lr'|apply Up;try discriminate;apply W7;[discriminate|exact Z6]].
- right.
assert(an=ValWord nn)as ->.
{ pose proof(W7(strlit "next_node")nn ltac:(discriminate) Nn)as X;unfold has_word in X;cbn[eval]in En;rewrite X in En;congruence. }
assert(asl=ValWord ns)as ->.
{ pose proof(bind_other s7(strlit "node")(ValWord nn)(strlit "next_slot")ns ltac:(discriminate)(W7(strlit "next_slot")ns ltac:(discriminate) Ns))as X.
unfold has_word in X;cbn[eval]in Es;rewrite X in Es;congruence. }
assert(al=ValWord nl)as ->.
{ pose proof(bind_other _(strlit "slot")(ValWord ns)(strlit "next_level")nl ltac:(discriminate)
(bind_other s7(strlit "node")(ValWord nn)(strlit "next_level")nl ltac:(discriminate)(W7(strlit "next_level")nl ltac:(discriminate) Nl)))as X.
unfold has_word in X;cbn[eval]in El;rewrite X in El;congruence. }
destruct Cu as(Mn & Cs & _ & Lcn & Nne).
assert(Kt:forall k w,(k=strlit "key" \/k=strlit "klen" \/k=strlit "vptr" \/k=strlit "vlen") ->has_word s k w ->
has_word tt k w).
{ intros k w Kk W.
apply Up;try(destruct Kk as[->|[->|[->| ->]]];discriminate).
apply W7;[destruct Kk as[->|[->|[->| ->]]];discriminate|].
apply A9k;[exact Kk|apply W5;try(destruct Kk as[->|[->|[->| ->]]];discriminate);exact W]. }
assert(Lt:forall k w,k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->
has_word(set_var(strlit "level")(ValWord nl)(set_var(strlit "slot")(ValWord ns)(set_var(strlit "node")(ValWord nn)s7)))k w ->
has_word tt k w).
{ intros k w X1 X2 X3 X4 W;unfold tt.
apply leave_word;[congruence|apply leave_word;[congruence|apply leave_word;[congruence|apply leave_word;[congruence|exact W]]]]. }
exists hp',more,ks,nn,ns,nl,res'.
split;[|split;[split;[exact G6|split;[exact O6|exact U6]]|apply Up;try discriminate;apply W7;[discriminate|exact Go6]]].
split;[|split;[|split;[|split]]].
+ split;[exact P7|split;[exact Q7|split;[exact Sv|split;[|split;[exact Nlb|]]]]].
* exact(witness_key_slice_writes s6 s7(w2n hp')lo more ks key klen(w2n_lt hp')D7 Be7(fun a X=>or_introl(Cells a X))Ks6).
* split;[apply Kt;[now left|exact K]|split;[apply Kt;[now right;left|exact Kl]|split;[apply Lt;try discriminate;apply bind_same|]]].
split;[apply Kt;[now right;right;left|exact Vp]|split;[apply Kt;[now right;right;right|exact Vn]|split;[|exact Lcn]]].
apply Lt;try discriminate;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]].
+ apply Lt;try discriminate;apply bind_other;[discriminate|apply bind_same].
+ apply Up;try discriminate;exact Rr.
+ exact Lr'.
+ right;exists node;split;[exact Mn|split;[exact Cs|exact Nne]].
Qed.
 
Theorem ins_loop {F}(start:state 64 F) h out sec lo key klen vp vn:
mapped start ->base_addr start=n2w sourceBase ->
forall s t hp live kinds level node slot res,reached QG.entry_call start(While descent_guard insert_row)s ->
ins_inv s h hp out sec live kinds lo key klen level vp vn node slot res ->has_word s(strlit "go")(n2w 1) ->
evaluate(While descent_guard insert_row,s)=(None,t) ->ins_done t h hp out sec live kinds lo.
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp live kinds level node slot res At Inv Go E.
assert(G:eval s descent_guard=Some(ValWord(n2w 1)))by(cbn[descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start insert_row(dec_clock s))
by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
pose proof Site as Site';pose proof Row as Row';rewrite insert_row_shape in Site',Row'.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
destruct(ins_row_step start(dec_clock s)u h hp out sec live kinds lo key klen level vp vn node slot res M B Site' Inv Row')
as[Done|(hp' & more & ks & n' & sl' & lv' & rs' & Inv' & Gr & Go')].
+ pose proof Done as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Gz).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Gz;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exact Done.
+ assert(Next:reached QG.entry_call start(While descent_guard insert_row)u)
by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
exact(ins_done_grow t h hp out sec live kinds lo hp' more ks Gr
(IH(clock u)ltac:(lia)u eq_refl t hp' more ks lv' n' sl' rs' Next Inv' Go' E)).
Qed.
Import QaOE QaT Qes.
 
Theorem witness_insert_body {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn__mpt_insert_node)s ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists hp' more ks r,ret=ValWord r /\witness_pool_at t h hp' out sec more ks /\witness_paths t(w2n hp')lo more ks /\
ins_grown hp live kinds hp' more ks /\live_child more r.
Proof.
intros M B At Pre Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
pose proof Pre as(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & Lc).
assert(We:forall k w,k<>strlit "result" ->k<>strlit "slot" ->k<>strlit "go" ->has_word s k w ->has_word entry k w).
{ intros k w X1 X2 X3 W;unfold entry.
apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|exact W]]]. }
assert(Inv:ins_inv entry h hp out sec live kinds lo key klen level vp vn node(n2w 0)(n2w 0)).
{ split;[|split;[|split;[|split]]].
- split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[apply We;[discriminate|discriminate|discriminate|exact K]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Kl]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Lv]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vp]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vn]|].
split;[apply We;[discriminate|discriminate|discriminate|exact N]|exact Lc].
- unfold entry;apply bind_other;[discriminate|apply bind_same].
- unfold entry;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]].
- now left.
- now left. }
assert(Go:has_word entry(strlit "go")(n2w 1))by(unfold entry;apply bind_same).
destruct(ins_loop start h out sec lo key klen vp vn M B entry u hp live kinds level node(n2w 0)(n2w 0) Site Inv Go Loop)
as(hp' & more & ks & r & P & Q & Gr & R & L & _).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->).
exists hp',more,ks,r;split;[reflexivity|split;[exact P|split;[exact Q|split;[exact Gr|exact L]]]].
Qed.
Import Qaii Qats Q2H Qaja QXl QIt QZ.
Lemma nibble_cells_above(key len:word 64) lo a:aligned 3 key ->lo<=w2n key ->w2n key+w2n len<dimword 64 ->
nibble_cells key(w2n len)a ->lo<=w2n a.
Proof.
intros Al Lo Fit(i & I & ->);apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
unfold byte_align;rewrite w2n_align;change(lo<=w2n(key+n2w i)%w/8*8).
rewrite frame_slot_offset by lia.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
assert(w2n key/8<=(w2n key+i)/8)by(apply N.div_le_mono;lia).
nia.
Qed.
 




 
Theorem witness_insert_set_region {F}(start s t:state 64 F) h hp out node sec live kinds key len vp vn region:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->witness_path_graph_at s h hp out node sec live kinds ->
FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) ->
witness_paths s(w2n hp)region live kinds ->path_fresh_floor region<=w2n key ->aligned 3 key ->graph_key_buffer s(w2n hp)live kinds key len ->
has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->setter_value hp h kinds live vp vn ->
evaluate(insert_set_call,s)=(None,t) ->
exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\exists next more ks,
witness_pool_at t h next out sec more ks /\witness_paths t(w2n next)region more ks /\
ins_grown hp live kinds next more ks /\live_child more r.
Proof.
intros M B At H Old G Pair Region KLo KAl Buf P0 L0 Sv E.
destruct G as(Hp & Out & Room & Low & Above & Apart & Blocks & Floor & Mem & Handle & Valid & SP & PA).
destruct Handle as(_ & Sec).
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Hw:has_word entry(strlit "node")node /\has_word entry(strlit "key")key /\has_word entry(strlit "klen")len /\
has_word entry(strlit "level")(n2w 0) /\has_word entry(strlit "vptr")vp /\has_word entry(strlit "vlen")vn).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N & K & Kl & Lv & Vp & Vn).
assert(Fit:w2n key+w2n len<dimword 64).
{ destruct(proj1 Buf)as[->|(F1 & _)];[pose proof(w2n_lt key);change(w2n(@n2w 64 0))with 0;lia|pose proof(w2n_lt hp);lia]. }
assert(Pre:choice_pre entry h hp out sec live kinds region key len(n2w 0)vp vn node).
{ split;[exact(conj Hp(conj Out(conj Room(conj Low(conj Above(conj Apart(conj Blocks(conj Floor(conj Mem Sec)))))))))|].
split;[exact Region|split;[exact Sv|split]].
- split;[exact(proj1 Buf)|split;[exact(proj2 Buf)|intros a Ca;apply path_allowed_fresh;exact(nibble_cells_above key len _ a KAl KLo Fit Ca)]].
- split;[change(w2n(@n2w 64 0))with 0;lia|].
exact(conj K(conj Kl(conj Lv(conj Vp(conj Vn(conj N Valid)))))). }
destruct(witness_insert_body start entry z h hp out sec live kinds region key len(n2w 0)vp vn node v M B Visit Pre Run)
as(hp' & more & ks & r & -> & P & Q & Grow & L).
exists r;split;[apply bind_other;[discriminate|exact H]|split;[apply bind_same|]].
exists hp',more,ks;exact(conj P(conj Q(conj Grow L))).
Qed.
End Qa1E.

Module Qdcz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaii QaIy Qats QaG Qma QQr QOK QHf QIk QaDJ Qat Qs4 QZ Qad Qu6 QtF QaY6 QakJ QJZ QU QN QT Qaf Qae Qln QDV.
Open Scope N_scope.
Theorem publish_updated_paths {F}(s t:state 64 F)h hp out root sec live kinds ret:
has_word s(strlit "m")h ->has_word s(strlit "root")root ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)(key_workspace_end out)live kinds ->
live_child live root ->~witness_path_cells s live kinds h ->
evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->
witness_path_graph_at t h hp out root sec live kinds.
Proof.
intros M R (Hp & Hash & Room & Low & Above & Apart & Blocks & Floor & Mem & Sec)
(Paths & Keys) Child Clear Run.
destruct(setter_store_trace s t h root ret M R Run)as(G & _ & Writes).
assert(Change:writes_within(fun a=>a=h)(memory s)(memory t)).
{ intros a Ne;rewrite Writes;destruct(decide _);congruence. }
assert(Nodes:disjoint_cells(cells(witness_memory h hp kinds live))(fun a=>a=h)).
{ intros a(n & In & L & U) ->;destruct(Apart n In);lia. }
assert(Field:forall n,live n ->path_block(kinds n) ->forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off Off;apply Change;intro Hit;refine(Nodes (n+n2w off)%w _ Hit). exists n;split;[exact In|];pose proof(proj1 Blocks n In)as Fit.
destruct Kind as[K|K];rewrite K in Fit|-*;cbn[trie_block_bytes]in Fit|-*;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[unfold heap_ptr_at in *;now rewrite G|split;[now rewrite G|split;[exact Room|split;[exact Low|split;[exact Above|split;[exact Apart|]]]]]].
split;[exact Blocks|split;[exact Floor|split;[exact(heap_frame _ _ _ _ Change Nodes Mem)|]]].
split;[split;[rewrite Writes;destruct(decide _);congruence|rewrite Change;[exact Sec|intro Bad;rewrite <-(proj1 WORD_ADD_0 h)in Bad at 2;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate]]|].
split;[exact Child|split].
- intros n In Kind;destruct(Paths n In Kind)as(key & len & P & L & Slice & Sep).
exists key,len;rewrite(Field n In Kind 32(or_introl eq_refl)),(Field n In Kind 40(or_intror eq_refl)).
split;[exact P|split;[exact L|split;[|exact Sep]]].
destruct Slice as[Z|Sl];[now left|right].
apply(frame_key_slice s t setter_update_tail _ key len _ _ Run Sl Change).
intros a A ->;apply Clear;exists n,key,len;auto.
- intros n In Kind key len P L;rewrite(Field n In Kind 32(or_introl eq_refl))in P;
rewrite(Field n In Kind 40(or_intror eq_refl))in L;exact(Keys n In Kind key len P L).
Qed.
End Qdcz.

Module Qb87.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaii QaIy Qats QaG Qma QQr QOK QHf QIk QaDJ Qat Qs4 QZ Qad Qu6 QtF QaY6 QakJ QJZ QU QN QT Qaf Qae Qln QDV.
Open Scope N_scope.
Import Qdcz QaHb.
Theorem publish_updated_floor_region {F}(s t:state 64 F)h hp out root sec live kinds ret end_ low:
key_workspace_end out<=low ->
has_word s(strlit "m")h ->has_word s(strlit "root")root ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)(OutsideInterval low (w2n h)end_)live kinds ->
live_child live root ->w2n h<end_ ->
evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->
witness_path_graph_at t h hp out root sec live kinds /\
witness_paths t(w2n hp)(OutsideInterval low (w2n h)end_)live kinds.
Proof.
intros FloorBound M R Pool Region Child Gap Run.
destruct Region as(Paths & Zone).
assert(LowPaths:witness_paths s(w2n hp)(key_workspace_end out)live kinds).
{ split;[exact Paths|];intros n In K k l P L a Cell;exact(N.le_trans _ _ _ FloorBound(proj1(Zone n In K k l P L a Cell))). }
assert(Clear:~witness_path_cells s live kinds h).
{ intros(n & k & l & In & K & P & L & Cell);destruct(Zone n In K k l P L h Cell)as(_ & Cases);lia. }
pose proof(publish_updated_paths s t h hp out root sec live kinds ret M R Pool LowPaths Child Clear Run)as End.
split;[exact End|];split.
- destruct End as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sep & _);exact Sep.
- destruct Pool as(Hp & Hash & Room & Low & Above & Apart & Blocks & Floor & Mem & Sec).
destruct(setter_store_trace s t h root ret M R Run)as(G & _ & Writes).
assert(Change:writes_within(fun a=>a=h)(memory s)(memory t)).
{ intros a Ne;rewrite Writes;destruct(decide _);congruence. }
assert(Nodes:disjoint_cells(cells(witness_memory h hp kinds live))(fun a=>a=h)).
{ intros a(n & In & L & U) ->;destruct(Apart n In);lia. }
assert(Field:forall n,live n ->path_block(kinds n) ->forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off Off;apply Change;intro Hit;refine(Nodes (n+n2w off)%w _ Hit). exists n;split;[exact In|];pose proof(proj1 Blocks n In)as Fit.
destruct Kind as[K|K];rewrite K in Fit|-*;cbn[trie_block_bytes]in Fit|-*;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
intros n In K key len P L;rewrite(Field n In K 32(or_introl eq_refl))in P;
rewrite(Field n In K 40(or_intror eq_refl))in L;exact(Zone n In K key len P L).
Qed.
Theorem publish_updated_region {F}(s t:state 64 F)h hp out root sec live kinds ret end_:
has_word s(strlit "m")h ->has_word s(strlit "root")root ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)end_)live kinds ->
live_child live root ->w2n h<end_ ->
evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->
witness_path_graph_at t h hp out root sec live kinds /\
witness_paths t(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)end_)live kinds.
Proof. exact(publish_updated_floor_region s t h hp out root sec live kinds ret end_ _ (N.le_refl _)). Qed.
End Qb87.

Module QbBT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import Qaii Qb86 QakJ Qa1E Qb87 Qarb QJ Qaf QG QQ QvX Qms Qa0 QU QN QT QtF QOK Q2H QXl Qaja QaL Qat QaA QaT QaB QaY6 Qaez Qan QmP Qbq QeR Qma QaG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem protected_positive_setter_floor {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret low:
key_workspace_end out<=low ->low<=w2n hp ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->
vp<>n2w 0 ->vn<>n2w 0 ->setter_value hp h kinds live vp vn ->
witness_path_graph_at s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths s(w2n hp)(OutsideInterval low (w2n h)end_)live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,witness_path_graph_at t h next out r sec more ks /\
witness_paths t(w2n next)(OutsideInterval low (w2n h)end_)more ks /\
ins_grown hp live kinds next more ks.
Proof.
intros FloorBound Below M B At H P L Pnz Lnz Val Graph Gap Room Paths Run.
set(region:=OutsideInterval low (w2n h)end_)in *.
assert(Fit:path_fresh_floor region<=w2n hp).
{ unfold region;cbn[path_fresh_floor];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(returning_binding_route _ _ _ _ _ _ _ _ Run)as(en & last & Edge & Tail & ->).
destruct(protected_key_binding start s en h hp out root sec live kinds vp vn region M B At H Graph Val Paths Fit Edge)
as(Hm & top & len & Data & Value & Key & Fresh & Al & Buf & Grow & Region).
assert(Locs:has_word en(strlit "vptr")vp /\has_word en(strlit "vlen")vn).
{ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path (path_code _ _ (proj1 M) _ _ At) Edge)as(pc & ls & rt & val & z & _ & _ & ->). unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr & Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & endstate & Read & Rest & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(setter_root_read en v Read)as(handle & old & Handle & Cell & ->).
unfold has_word in Handle;rewrite Hm in Handle;injection Handle as <-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (R & _) & _);exact R. }
rewrite Cell in Stored;injection Stored as <-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in *;destruct(returning_sequence p q caller endstate ret eq_refl Rest)as(before & Step & Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:has_word caller(strlit "m")h /\has_word caller(strlit "root")old /\has_word caller(strlit "vptr")vp /\has_word caller(strlit "vlen")vn /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,has_word;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah & Ar & Ap & An & Ak).
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;cbn[ValWord].
assert(X:bool_decide(vp=n2w 0)=false)by(destruct(bool_decide(vp=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
assert(Y:bool_decide(vn=n2w 0)=false)by(destruct(bool_decide(vn=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(take_false _ _ _ _ G)in Step.
destruct(witness_insert_set_region start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)
as(r & Hret & Rret & next & more & ks & Pool & New & (Rise & Same & Born) & Child).
destruct(publish_updated_floor_region before endstate h next out r sec more ks ret end_ low FloorBound Hret Rret Pool New Child Gap Store)as(Done & Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|]].
split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]].
Qed.
End QbBT.

Module Qbdt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbBT Qaii QakJ Qa1E QjT Qarb QJ Qaf QG QQ Qan Qms Qa0 QU QN QT QtF.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Example setter_decl:FLOOKUP guest_table(strlit "mpt_set")=Some(
[(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(setter_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem returning_positive_setter_call_floor {F}(start caller last:state 64 F) kind m address keylen buf len body ls rt ret
h hp out root sec live kinds vp vn end_ low:
let args:=[Var Local m;address;keylen;Var Local buf;Var Local len] in
key_workspace_end out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
QJ.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
has_word caller m h ->has_word caller buf vp ->has_word caller len vn ->
vp<>n2w 0 ->vn<>n2w 0 ->setter_value hp h kinds live vp vn ->
witness_path_graph_at caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths caller(w2n hp)(OutsideInterval low (w2n h)end_)live kinds ->
exists next r more ks,witness_path_graph_at last h next out r sec more ks /\
witness_paths last(w2n next)(OutsideInterval low (w2n h)end_)more ks /\
ins_grown hp live kinds next more ks.
Proof.
intros args FloorBound Below M B At Enter Run H P L Pnz Lnz Value Graph Gap Fit Paths.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(checked_scalar_call_argument caller _ args body ls rt _ _ _ 0%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(handle & -> & Handle & Hm).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(ptr & _ & Pointer & Vp).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(size & _ & Size & Vn).
change(FLOOKUP(locals caller)m=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as <-.
change(FLOOKUP(locals caller)buf=Some(ValWord ptr))in Pointer;rewrite P in Pointer;injection Pointer as <-.
change(FLOOKUP(locals caller)len=Some(ValWord size))in Size;rewrite L in Size;injection Size as <-.
refine(protected_positive_setter_floor start (set_locals ls(dec_clock caller))last h hp out root sec live kinds vp vn end_ ret low FloorBound Below
M B _ Hm Vp Vn Pnz Lnz Value Graph Gap Fit Paths Run).
exact(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)).
Qed.
Theorem returning_positive_setter_call {F}(start caller last:state 64 F) kind m address keylen buf len body ls rt ret
h hp out root sec live kinds vp vn end_:
let args:=[Var Local m;address;keylen;Var Local buf;Var Local len] in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
QJ.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
has_word caller m h ->has_word caller buf vp ->has_word caller len vn ->
vp<>n2w 0 ->vn<>n2w 0 ->setter_value hp h kinds live vp vn ->
witness_path_graph_at caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths caller(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)end_)live kinds ->
exists next r more ks,witness_path_graph_at last h next out r sec more ks /\
witness_paths last(w2n next)(OutsideInterval(key_workspace_end out)(w2n h)end_)more ks /\
ins_grown hp live kinds next more ks.
Proof.
intros args M B At Enter Run H P L Pnz Lnz Val Graph.
pose proof Graph as(_ & _ & Room & Low & _).
exact(returning_positive_setter_call_floor start caller last kind m address keylen buf len body ls rt ret h hp out root sec live kinds vp vn end_ _ (N.le_refl _) ltac:(lia) M B At Enter Run H P L Pnz Lnz Val Graph).
Qed.
End Qbdt.

Module QboJ.
Import Base.
Import words.
Import lemmas.
Import Qarb Qu6 QtF Qap.
Open Scope N_scope.
Lemma positive_setter_extent top h kinds live ptr bytes:1<=bytes<dimword 64 ->
setter_value top h kinds live ptr(n2w bytes) ->
ptr<>n2w 0 /\(n2w bytes:word 64)<>n2w 0 /\w2n ptr+bytes<=w2n top.
Proof.
intros Range((_ & Valid) & _).
assert(B:w2n(n2w bytes:word 64)=bytes)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Pos:(n2w 0<+ (n2w bytes:word 64))%w=true)by(apply WORD_LO;change(0<w2n(n2w bytes:word 64));lia).
destruct(Valid Pos)as(_ & Base & Fit & _).
split;[intro Z;subst ptr;change(w2n sponge_frontier<=0)in Base;vm_compute in Base;lia|split].
- intro Z;rewrite Z in B;change(0=bytes)in B;lia.
- unfold value_end in Fit;rewrite B in Fit.
pose proof(N.div_mod (w2n ptr+bytes+7)8 ltac:(discriminate));
pose proof(N.mod_lt (w2n ptr+bytes+7)8 ltac:(discriminate));lia.
Qed.
End QboJ.

Module QR1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qa9 QJ QcR QfG Qac QaB QaZ.
Open Scope N_scope.
Local Opaque evaluate.

Lemma normal_lexical_binding {F} k sh f args q (s t:state 64 F):
evaluate(DecCall k sh f args q,s)=(None,t) ->
exists en last,lchild(DecCall k sh f args q)s q en /\evaluate(q,en)=(None,last) /\t=leave_local s last k.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate].
destruct(clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_)) as[[r|] z] eqn:Run;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply l_cont;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.

Fixpoint normal_region_check(leaf:prog 64->bool)(bound:funname->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b|If _ a b=>normal_region_check leaf bound a &&normal_region_check leaf bound b
|While _ b=>ordinary_with_bytes b &&normal_region_check leaf bound b
|Dec _ _ _ b=>normal_region_check leaf bound b
|DecCall _ _ f _ b=>bound f &&normal_region_check leaf bound b
|_=>false end.

Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Definition normal_region_phrase p:=forall s t,lreach root en p s ->P s ->evaluate(p,s)=(None,t) ->P t.
Hypothesis atomic:forall p,leaf p=true ->normal_region_phrase p.
Hypothesis binding:forall key sh f args tail (s u:state 64 F),
bound f=true ->lreach root en(DecCall key sh f args tail)s ->
lchild(DecCall key sh f args tail)s tail u ->P s ->P u.

Local Lemma normal_region_while g b:ordinary_with_bytes b=true ->normal_region_phrase b ->normal_region_phrase(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as <-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(byte_flow_sound b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(same s (dec_clock s) eq_refl Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in *;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.

Theorem normal_region_sound p:normal_region_check leaf bound p=true ->normal_region_phrase p.
Proof.
induction p;cbn[normal_region_check];match goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;
try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Ev & Body & ->).
lazymatch type of At with lreach _ _ (Dec _ ?sh _ _) _=>assert(Shape:sh=shape_of v) end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(same u (leave_local st u _) eq_refl(IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(same st (set_var _ v st) eq_refl Own)Body)).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;destruct(seq_done _ _ _ _ Run)as(u & Left & Right).
exact(IHp2 B _ _ (lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _ (lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O & B);apply normal_region_while;auto.
- rewrite andb_true_iff;intros(C & B)st t At Own Run.
destruct(normal_lexical_binding _ _ _ _ _ _ _ Run)as(u & v & Edge & Body & ->).
exact(same v (leave_local st v _) eq_refl(IHp B _ _ (lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem normal_region_at_site q t:
normal_region_check leaf bound root=true ->P en ->lreach root en q t ->
(normal_region_check leaf bound q=true /\P t) \/
exists mark s,leaf mark=true /\lreach root en mark s /\P s /\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe & Own)|(m & u & Hit & Start & Entry & Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(same s (set_var x val s)eq_refl Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(normal_region_sound p (proj1 Safe) s u(lrs _ _ _ _ _ _ At(l_seql p q s)) Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(same s(dec_clock s)eq_refl Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+ exact(normal_region_sound p Body (dec_clock s) u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(same s(dec_clock s)eq_refl Own)H2).
+ pose proof(byte_flow_sound p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End QR1.

Module QaWt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa6N Qbdt QboJ Qaii QakJ Qa1E QtF Qad Qae QU QJ Qaf Qa9 QQ QG Qaa Qan QN QT QR1 QaB Qf3 Qa1D QbbO Qq4 QgZ Qiu QhL.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition account_encoding_block addr buf len xs:=
DecCall buf One(strlit "alloc")[Const(n2w 128)]
(DecCall len One(strlit "encode_account")xs(account_insert_site addr buf len)).
Definition account_loop_graph {F}(s:state 64 F)h out sec:Prop:=exists hp root live kinds,
witness_path_graph_at s h hp out root sec live kinds /\
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds.
Local Lemma binding_actual {F} k sh f args tail(s t:state 64 F):
evaluate(DecCall k sh f args tail,s)=(None,t) ->
exists body ls rt v z last,QJ.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let u:=set_var k v(set_locals(locals s)z)in
lchild(DecCall k sh f args tail)s tail u /\evaluate(tail,u)=(None,last) /\t=leave_local s last k.
Proof.
intros Run;destruct(normal_lexical_binding _ _ _ _ _ _ _ Run)as(u & last & Edge & Body & ->).
inversion Edge;subst;do 6 eexists;split;[eassumption|split;[eassumption|split;[exact Edge|split;[eassumption|reflexivity]]]].
Qed.
Theorem normal_account_encoding_block {F}(start en s t:state 64 F)addr buf len xs h out sec:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en(account_encoding_block addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->
buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->
has_word s(strlit "state_mpt")h ->account_loop_graph s h out sec ->
evaluate(account_encoding_block addr buf len xs,s)=(None,t) ->account_loop_graph t h out sec.
Proof.
intros M B Outer At Arg Diff Bh Lh H(hp & root & live & kinds & G & Paths)Run.
destruct(binding_actual _ _ _ _ _ _ _ Run)as(a & als & art & ptr & u & last & Alloc & Returns & E1 & EncRun & ->).
destruct(binding_actual _ _ _ _ _ _ _ EncRun)as(b & bls & brt & rv & z & tailend & Encode & Enc & E2 & SetRun & ->).
destruct(call_none _ _ _ _ SetRun)as(body & ls & rt & ret & endstate & Enter & Exec & ->).
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Reach.
destruct account_alloc_checked as(W & I & Init).
destruct(source_selected_heap account_alloc W I Init eq_refl eq_refl start s (account_encoding_block addr buf len xs) M B eq_refl Reach)as(actual & Heap & _ & Limit & Align).
pose proof(proj1 G)as Hp;change(heap_ptr_at s actual)in Heap;unfold heap_ptr_at in Hp,Heap;rewrite Hp in Heap;injection Heap as <-.
set(region:=OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))in *.
destruct(allocated_account_region s u z h hp out root sec live kinds buf a als art ptr xs b bls brt rv region
(path_code _ _ (proj1 M) _ _ Reach) Limit Align G Paths Alloc Returns Arg Encode Enc)
as(Ptr & GraphEnd & Zone & bytes & Width & Ret & Value).
pose proof(lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in * end.
assert(Args:has_word caller(strlit "state_mpt")h /\has_word caller buf hp /\has_word caller len(n2w bytes)).
{ unfold caller,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite Ptr,Ret;
repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah & Ap & An).
destruct(positive_setter_extent (heap_next hp(n2w 128)) h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia) Value)as(Pnz & Lnz & Ext).
pose proof G as(_ & _ & Room & _).
destruct(returning_positive_setter_call start caller endstate (Some(None,None))(strlit "state_mpt")addr(Const(n2w 20))buf len body ls rt ret
h (heap_next hp(n2w 128))out root sec live kinds hp(n2w bytes)(w2n h+16) M B
(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Site))Enter Exec Ah Ap An Pnz Lnz Value GraphEnd ltac:(lia)ltac:(lia)Zone)
as(next & r & more & ks & End & Safe & _).
exists next,r,more,ks;exact(conj End Safe).
Qed.
End QaWt.

Module QaDL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaWt Qa6N Qa1D QR1 QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv Qcj QbQ Qac Qan0 QaZ QdR Q15 Qdb QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition make_account(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Definition account_constructor:=Eval vm_compute in List.hd Skip(List.filter make_account(subs replay)).
Definition account_tail:=match account_constructor with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition account_delete_site:=Call(Some(None,None))(strlit "mpt_set")[loc "state_mpt";loc "addr3";Const(n2w 20);Const(n2w 0);Const(n2w 0)].


Local Definition final_root(p:prog 64):=match p with Seq(Call _ f _)(panLang.Return _)=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Definition plain_writer(p:prog 64):=match p with
|Call _ f [_;_;_;Const _;Const _]=>bool_decide(f=strlit "mpt_set")
|Call _ f _=>bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "cache_get_root")
|_=>false end.
Definition account_leaf(p:prog 64):=match p with Skip|Assign Local _ _=>true|_=>account_alloc p ||plain_writer p ||final_root p end.
Definition account_bound(f:funname):=replay_readers f ||bool_decide(f=strlit "ws_get_account_optional").
Local Example account_checked:
normal_region_check account_leaf account_bound account_tail=true /\
keeps_local(strlit "state_mpt")account_tail && nobind(strlit "state_mpt")account_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition account_plain_frames {F}(en:state 64 F)h out sec:Prop:=forall p,plain_writer p=true ->
normal_region_phrase account_tail en(fun s=>account_loop_graph s h out sec)p.
Definition account_optional_frame {F}(en:state 64 F)h out sec:Prop:=forall key sh args tail (s u:state 64 F),
lreach account_tail en(DecCall key sh(strlit "ws_get_account_optional")args tail)s ->
lchild(DecCall key sh(strlit "ws_get_account_optional")args tail)s tail u ->
account_loop_graph s h out sec ->account_loop_graph u h out sec.

Local Lemma account_frame {F}(s t:state 64 F)h out sec:state_frame t=state_frame s ->
account_loop_graph s h out sec ->account_loop_graph t h out sec.
Proof. intros E;change(account_loop_graph(state_frame s)h out sec ->account_loop_graph(state_frame t)h out sec);now rewrite E. Qed.
Local Lemma compose {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros A B;induction B;[exact A|eapply lrs;eassumption]. Qed.

Theorem account_tail_preservers {F}(start en s:state 64 F)h out sec:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
account_plain_frames s h out sec ->account_optional_frame s h out sec ->
(forall p,account_leaf p=true ->normal_region_phrase account_tail s(fun st=>account_loop_graph st h out sec)p) /\
(forall key sh f args tail (st u:state 64 F),account_bound f=true ->lreach account_tail s(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->account_loop_graph st h out sec ->account_loop_graph u h out sec).
Proof.
intros M B Outer Visit Handle Plain Optional;split.
- intros p Leaf st t At Own Run.
destruct(account_alloc p)eqn:Alloc.
{ assert(H:has_word st(strlit "state_mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 account_checked)At);exact Handle).
assert(Seen:List.In p(List.filter account_alloc(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
pose proof(compose _ _ _ _ _ _ Visit At)as Actual.
let sites:=eval vm_compute in (List.filter account_alloc(subs account_tail))in change(List.In p sites)in Seen.
destruct Seen as[<-|[<-|[]]].
all:eapply(normal_account_encoding_block start en st t);[exact M|exact B|exact Outer|exact Actual|reflexivity|discriminate|discriminate|discriminate|exact H|exact Own|exact Run].
}
destruct(plain_writer p)eqn:W;[exact(Plain p W _ _ At Own Run)|].
destruct(final_root p)eqn:End.
{ destruct p;cbn[final_root]in End;try discriminate;destruct p1,p2;cbn in End;try discriminate;
destruct(seq_done _ _ _ _ Run)as(u & _ & Return);rewrite evaluate_eqn in Return;cbn[evaluate_body]in Return;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
destruct p;cbn[account_leaf]in Leaf;try solve[rewrite Alloc,W,End in Leaf;discriminate];try discriminate.
+ rewrite evaluate_eqn in Run;injection Run as <-;exact Own.
+ destruct v;try discriminate;destruct(assignment_state _ _ _ _ Run)as(x & _ & ->);exact Own.
- intros key sh f args tail st u Check At Edge Own;unfold account_bound in Check;apply orb_true_iff in Check as[Read|Name].
2:{ apply bool_decide_spec in Name;subst;exact(Optional key sh args tail st u At Edge Own). }
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _ |- _=>destruct Enter as(vs & _ & Lookup & _)end.
pose proof(lreach_code _ _ _ _ (lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer)Visit)At)as C;rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _ =>
pose proof(ProofBatch0063.Qan0.replay_readers_sound f Read vs p ls _ Lookup (set_locals ls(dec_clock st)) z _ C R)as Eq end.
apply(account_frame st _ h out sec);[exact Eq|exact Own].
Qed.
End QaDL.

Module Qa8f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaDL QaWt Qa6N Qa1D QR1 QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv Qcj QbQ Qac Qan0 QaZ QdR Q15 Qdb QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition account_mutation p:=account_alloc p ||match p with
|Call _ f (Var Local m::_::_::Const _::Const _::nil)=>bool_decide(m=strlit "state_mpt") &&bool_decide(f=strlit "mpt_set")
|_=>false end.
Definition proper_children_clear (p:prog 64):=match p with While _ _=>false|_=>forallb(fun q=>negb(account_mutation q))(List.tl(subs p))end.
Local Example marked_children_clear:
forallb(fun p=>negb(account_leaf p)||proper_children_clear p)(subs account_tail)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem account_mutation_entry {F}(start en s caller:state 64 F)h out sec p:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
account_plain_frames s h out sec ->account_optional_frame s h out sec ->
account_loop_graph s h out sec ->lreach account_tail s p caller ->account_mutation p=true ->
account_loop_graph caller h out sec.
Proof.
intros M B Outer Visit H Plain Optional Init At Mut.
destruct(account_tail_preservers start en s h out sec M B Outer Visit H Plain Optional)as(Atomic & Bind).
assert(Same:forall a b:state 64 F,state_frame b=state_frame a ->account_loop_graph a h out sec ->account_loop_graph b h out sec).
{ intros a b E;change(account_loop_graph(state_frame a)h out sec ->account_loop_graph(state_frame b)h out sec);now rewrite E. }
assert(Checked:normal_region_check account_leaf account_bound account_tail=true)by(vm_compute;reflexivity).
destruct(normal_region_at_site account_tail s(fun st=>account_loop_graph st h out sec)
account_leaf account_bound Same Atomic Bind p caller Checked Init At)as[(_ & Done)|(q & u & Leaf & Reach & Own & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & v & Edge & Route)];[exact Own|].
pose proof(proj1(forallb_forall _ _)marked_children_clear q(lreach_sub _ _ _ _ Reach))as Clear.
change (negb(account_leaf q)||proper_children_clear q=true) in Clear;rewrite Leaf in Clear;change (proper_children_clear q=true) in Clear.
pose proof(lreach_sub _ _ _ _ Route)as Inside.
exfalso;destruct Edge;cbn[proper_children_clear]in Clear;try discriminate;
match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In p xs)end;
try solve[cbn[subs List.tl];exact Inside|cbn[subs List.tl];apply in_app_iff;auto|
destruct(negb _)in Inside;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear p Incl)as No;change(negb(account_mutation p)=true)in No;now rewrite Mut in No.
Qed.
End Qa8f.

Module Qcvt.
Import Base.
Import words.
Import panSem.
Import Qaii QaIy Qats QaG QakJ Qbmi QaSE QaOP Qa8 Qad.
Open Scope N_scope.

Theorem storage_write_region {F}(s t:state 64 F)h hp out root sec live kinds region base size dst len p r:
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words base size) ->
base<=dst ->dst+len<=base+size ->globals t=globals s ->
unchanged_around_bytes s t dst len ->evaluate(p,s)=(r,t) ->
witness_path_graph_at t h hp out root sec live kinds /\witness_paths t(w2n hp)region live kinds /\
replay_buffer_away t h hp root sec live kinds(replay_buffer_words base size).
Proof.
intros Graph Zone Safe Lo Hi Gl Words Run.
destruct(replay_buffer_write s t h hp out root sec live kinds base size dst len p r Graph Safe Lo Hi Gl Words Run)
as(End & Away).
split;[exact End|split;[|exact Away]].
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
refine(frame_path_region s t h hp hp out root sec live kinds region (replay_buffer_words base size)
Blocks Zone _ (proj1 Safe)End).
intros a Outside;apply Words;unfold replay_buffer_words in Outside;lia.
Qed.
End Qcvt.

Module QcMQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaii Qats QaG Qma QQr QOK QHf QIk QaDJ Qat Qs4 QZ Qad Qu6 QtF.
Open Scope N_scope.

Import alignment.
Import lemmas.
Import panLang.
Import panProps.
Import Qcvp Qb83 QbbO QaSE QaOP Qarb QJ QjT Qnc QcP QlC Qae.
Import Ast.
Import QT QN QU Qaf.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QakJ Qbmi Qcvt.
Theorem allocated_storage_region {F}(s t last:state 64 F)h hp out root sec live kinds a als art val xs body ls rt ret n region:
code s=guest_table ->w2n hp<=w2n heap_limit ->aligned 3 hp ->1<=n<=33 ->
has_word s(strlit "w")(n2w n) ->witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
QJ.entry_call s(strlit "alloc")[Const(n2w 40)]a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var(strlit "enc")val(set_locals(locals s)t) in
List.nth_error xs 0=Some(Var Local(strlit "enc")) ->List.nth_error xs 2=Some(Var Local(strlit "w")) ->
QJ.entry_call bound(strlit "memcpy")xs body ls rt ->
evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->
let stop:=heap_next hp(n2w 40) in val=ValWord hp /\
witness_path_graph_at last h stop out root sec live kinds /\witness_paths last(w2n stop)region live kinds /\setter_value stop h kinds live hp(n2w n).
Proof.
intros C Lim Al Width W Graph Zone Alloc Run bound Arg0 Arg2 Copy Copied stop.
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ C Alloc QbbO.alloc_decl eq_refl eq_refl)
as(size & -> & Eq & Narg).
change(Some(ValWord(n2w 40))=Some(ValWord size))in Eq;injection Eq as <-.
set(en:=set_locals als(dec_clock s))in *.
destruct(returning_replay_buffer en t h hp out root sec live kinds _ val C Lim Narg Graph Run)
as(Return & Fit & New & _).
pose proof(allocated_window_away en t h hp out root sec live kinds _ val C Lim Al Narg Graph Run)as(Nodes & Hdr & Paths).
assert(Cb:code bound=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(checked_scalar_call_argument bound _ xs body ls rt _ _ _ 0%nat _ _ Cb Copy memcpy_table eq_refl Arg0)as(dst & B & Dest & Darg).
destruct(checked_scalar_call_argument bound _ xs body ls rt _ _ _ 2%nat _ _ Cb Copy memcpy_table eq_refl Arg2)as(len & _ & Input & Larg).
assert(L:has_word bound(strlit "w")(n2w n))by(unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
change(FLOOKUP(locals bound)(strlit "w")=Some(ValWord len))in Input;rewrite L in Input;injection Input as <-.
change(FLOOKUP(locals s |+ (strlit "enc",val))(strlit "enc")=Some(ValWord dst))in Dest;rewrite FLOOKUP_UPDATE in Dest;cbn in Dest;rewrite Return in Dest;injection Dest as <-.
subst body;set(z:=set_locals ls(dec_clock bound))in *.
assert(Small:n+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Range:w2n hp+n<=dimword 64)by(change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
pose proof(copied_range z last hp n ret Darg Larg Small Range Copied)as Words.
pose proof(memcpy_globals z last _ Cb Copied)as Gl.
assert(Away:replay_buffer_away z h stop root sec live kinds(replay_buffer_words(w2n hp)40)).
{ split;[intros addr In (Hit & _);exact(Nodes addr In Hit)|split].
- intros addr In (Hit & _);exact(Hdr addr In Hit).
- intros addr In (Hit & _);exact(Paths addr In Hit). }
destruct(heap_alloc_return en t _ val C Narg Run)as(base & _ & _ & _ & _ & Mem & _).
assert(After:witness_paths z(w2n stop)region live kinds).
{ destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
refine(frame_path_region en z h hp stop out root sec live kinds region (fun _=>False) Blocks Zone _ _ New).
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad. }
destruct(storage_write_region z last h stop out root sec live kinds region (w2n hp)40(w2n hp)n _ _
New After Away(N.le_refl _)ltac:(lia)Gl Words Copied)as(End & Safe & _).
split;[exact Return|split;[exact End|split;[exact Safe|]]].
apply(allocated_setter_value en t h hp out root sec live kinds _ val _ C Lim Al Narg Graph Run).
rewrite w2n_n2w,N.mod_small by lia;change(w2n(n2w 40:word 64))with 40;lia.
Qed.
End QcMQ.

Module QcMR.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaii Qats QaG Qma QQr QOK QHf QIk QaDJ Qat Qs4 QZ Qad Qu6 QtF.
Open Scope N_scope.

Import Ast.
Import QN QT QU Qaf.
Import words.
Import QaOP QaIy Qaii Qa8 QGn Qux Qh9 QOK.

Import Qcvt QakJ QaSE.
Theorem scalar_replay_region {F}(s t:state 64 F)h hp out root sec live kinds (buf dst:word 64) ret region:
code s=guest_table ->has_word s(strlit "out")dst ->w2n dst=w2n buf+8 ->w2n buf+96<=dimword 64 ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words(w2n buf)96) ->
evaluate(function_body guestFn_u256_to_be_min,s)=(Some(panSem.Return ret),t) ->
exists len,ret=ValWord len /\w2n len<=32 /\witness_path_graph_at t h hp out root sec live kinds /\witness_paths t(w2n hp)region live kinds /\
replay_buffer_away t h hp root sec live kinds(replay_buffer_words(w2n buf)96).
Proof.
intros C Dst Offset Cap Graph Zone Away Run.
destruct(scalar_bytes_output s t dst ret C Dst ltac:(lia) Run)as(len & R & Size & G & Words).
exists len;split;[exact R|split;[exact Size|]].
exact(storage_write_region s t h hp out root sec live kinds region (w2n buf) 96 (w2n dst) (w2n len) _ _ Graph Zone Away ltac:(lia)ltac:(lia)G Words Run).
Qed.

Theorem rlp_replay_region {F}(s t:state 64 F)h hp out root sec live kinds (buf dst len:word 64) ret region:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
w2n len<=32 ->w2n dst=w2n buf+40 ->w2n buf+96<=dimword 64 ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words(w2n buf)96) ->
evaluate(function_body guestFn_rlp_encode_bytes,s)=(Some(panSem.Return ret),t) ->
exists k,ret=ValWord(n2w k) /\1<=k<=33 /\witness_path_graph_at t h hp out root sec live kinds /\witness_paths t(w2n hp)region live kinds /\
replay_buffer_away t h hp root sec live kinds(replay_buffer_words(w2n buf)96).
Proof.
intros C Dst Narg Scalar Offset Cap Graph Zone Away Run.
destruct(short_bytes_output s t dst len ret C Dst Narg ltac:(lia) ltac:(lia) Run)as(k & Width & R & G & Words).
exists k;split;[exact R|split;[lia|]].
exact(storage_write_region s t h hp out root sec live kinds region (w2n buf) 96 (w2n dst) k _ _ Graph Zone Away ltac:(lia)ltac:(lia)G Words Run).
Qed.
End QcMR.

Module Qcvu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaii Qats QaG Qma QQr QOK QHf QIk QaDJ Qat Qs4 QZ Qad Qu6 QtF.
Open Scope N_scope.

Import Ast.
Import QN QT QU Qaf.
Import lemmas.
Import extra.

Import panLang.
Import panProps.
Import QaSE QjT Qdv Qa9 Qan QJ QY QaIy QaOP.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition local_v k:=Var Local(strlit k):exp 64.
Local Definition buf8:=Op asm.Add[local_v "vbuf";Const(n2w 8)]:exp 64.
Local Definition buf40:=Op asm.Add[local_v "vbuf";Const(n2w 8);Const(n2w 32)]:exp 64.
Local Example actual_encoder_args:
allcalls(strlit "u256_to_be_min")replay=[[local_v "v";buf8]] /\
allcalls(strlit "rlp_encode_bytes")replay=[[buf40;buf8;local_v "n"]].
Proof. vm_compute;split;reflexivity. Qed.

Import QakJ QcMR.
Theorem returned_storage_encoding_region {F}(en s t last:state 64 F)q xs a als art val tail ys b bls brt ret
h hp out root sec live kinds (buf:word 64) region:
code en=guest_table ->lreach replay en q s ->calls_here q(strlit "u256_to_be_min")xs ->
has_word s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words(w2n buf)96) ->
QJ.entry_call s(strlit "u256_to_be_min")xs a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var(strlit "n")val(set_locals(locals s)t) in
lreach replay en tail bound ->calls_here tail(strlit "rlp_encode_bytes")ys ->
QJ.entry_call bound(strlit "rlp_encode_bytes")ys b bls brt ->
evaluate(b,set_locals bls(dec_clock bound))=(Some(panSem.Return ret),last) ->
exists bytes,1<=bytes<=33 /\ret=ValWord(n2w bytes) /\witness_path_graph_at last h hp out root sec live kinds /\witness_paths last(w2n hp)region live kinds /\
replay_buffer_away last h hp root sec live kinds(replay_buffer_words(w2n buf)96).
Proof.
intros C At Here Buf Cap Graph Zone Away Enter Run bound Next Called Rlp Enc.
pose proof(lreach_code _ _ _ _ C At)as Code;pose proof(lreach_code _ _ _ _ C Next)as Cb.
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as X;rewrite(proj1 actual_encoder_args)in X;destruct X as[<-|[]].
pose proof(allcalls_reach _ _ _ _ _ _ Next Called)as Y;rewrite(proj2 actual_encoder_args)in Y;destruct Y as[<-|[]].
assert(Decl:FLOOKUP guest_table(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 1%nat _ _ Code Enter Decl eq_refl eq_refl)
as(dst & -> & E & D).
cbn[buf8 local_v eval OPT_MMAP]in E;rewrite Buf in E.
change(Some(ValWord(buf+(n2w 8+n2w 0))%w)=Some(ValWord dst))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
destruct(scalar_replay_region (set_locals als(dec_clock s)) t h hp out root sec live kinds buf _ val region Code D
(frame_slot_offset buf 8 ltac:(lia)) ltac:(lia) Graph Zone Away Run)as(len & V & Size & New & More & Safe).
assert(BufB:has_word bound(strlit "vbuf")buf)by(unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Nb:has_word bound(strlit "n")len)by(unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(RD:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument bound _ _ b bls brt _ _ _ 0%nat _ _ Cb Rlp RD eq_refl eq_refl)
as(dst & B & Dest & Darg).
destruct(checked_scalar_call_argument bound _ _ b bls brt _ _ _ 2%nat _ _ Cb Rlp RD eq_refl eq_refl)
as(n & _ & Input & Narg).
change(FLOOKUP(locals bound)(strlit "n")=Some(ValWord n))in Input;rewrite Nb in Input;injection Input as <-.
cbn[buf40 local_v eval OPT_MMAP]in Dest;rewrite BufB in Dest.
change(Some(ValWord(buf+(n2w 8+(n2w 32+n2w 0)))%w)=Some(ValWord dst))in Dest.
rewrite(proj1 WORD_ADD_0),word_add_n2w in Dest;injection Dest as <-.
subst b;destruct(rlp_replay_region (set_locals bls(dec_clock bound)) last h hp out root sec live kinds buf _ len ret region Cb
Darg Narg Size (frame_slot_offset buf 40 ltac:(lia))ltac:(lia) New More Safe Enc)as(k & R & W & Result).
exists k;exact(conj W(conj R Result)).
Qed.
End Qcvu.

Module QaEi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcMQ Qcvu QaSE Q15 Qa1D Qdb Qa9 QdR QJ Qf3 QU QQ QG QN QT Qaf Qaa Qaii Qae Qarb QaOP Qad Qan Qq4 QhL QgZ Qiu Qay.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition dst8:=Op asm.Add[loc "vbuf";Const(n2w 8)].
Local Definition dst40:=Op asm.Add[loc "vbuf";Const(n2w 8);Const(n2w 32)].
Local Definition scalar_args:=[loc "v";dst8].
Local Definition string_args:=[dst40;dst8;loc "n"].
Local Definition copy_args:=[loc "enc";Op asm.Add[loc "vbuf";Const(n2w 40)];loc "w"].
Definition storage_insert_site:prog 64:=Call(Some(None,None))(strlit "mpt_set")
[loc "mpt";RField 1(loc "e");Const(n2w 32);loc "enc";loc "w"].
Local Definition copy_site:=Call(Some(None,None))(strlit "memcpy")copy_args.
Local Definition alloc_site:=DecCall(strlit "enc")One(strlit "alloc")[Const(n2w 40)](Seq copy_site storage_insert_site).
Local Definition string_site:=DecCall(strlit "w")One(strlit "rlp_encode_bytes")string_args alloc_site.
Local Definition scalar_site:=DecCall(strlit "n")One(strlit "u256_to_be_min")scalar_args string_site.
Local Definition scalar_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min")|_=>false end.
Local Definition insert_mark(p:prog 64):=match p with
|Call _ f [Var Local key;_;_;Var Local buf;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(key=strlit "mpt") &&bool_decide(buf=strlit "enc")
|_=>false end.
Local Example insert_in_scalar:inside_mark scalar_mark insert_mark replay=true /\
List.filter scalar_mark(subs replay)=[scalar_site].
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma matched_binding {F} root(en s caller:state 64 F) key sh f args tail:
lreach root en(DecCall key sh f args tail)s ->lreach(DecCall key sh f args tail)s storage_insert_site caller ->
exists a ls rt val t,QJ.entry_call s f args a ls rt /\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
let bound:=set_var key val(set_locals(locals s)t)in lreach root en tail bound /\lreach tail bound storage_insert_site caller.
Proof.
intros At Route;destruct(lreach_first _ _ _ _ Route)as[(Bad & _)|(q & u & Edge & Next)];[discriminate Bad|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.

Local Example alloc40_checked:
forallb(excluded_entry (fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)writer_family)(functions guestAst)=true /\
forallb(excluded_entry (fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import QakJ QtF.
Theorem storage_insert_from_scalar {F}(start en s caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en scalar_site s ->lreach scalar_site s storage_insert_site caller ->
forall h hp out root sec live kinds (buf:word 64) region,
has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words(w2n buf)96) ->
exists bytes,1<=bytes<=33 /\has_word caller(strlit "enc")hp /\has_word caller(strlit "w")(n2w bytes) /\
has_word caller(strlit "mpt")h /\witness_path_graph_at caller h(heap_next hp(n2w 40))out root sec live kinds /\
witness_paths caller(w2n(heap_next hp(n2w 40)))region live kinds /\
setter_value(heap_next hp(n2w 40))h kinds live hp(n2w bytes).
Proof.
intros Map Base Visit At Route;intros h hp out root sec live kinds buf region Mpt Buf Cap Graph Zone Away.
destruct(matched_binding _ _ _ _ _ _ _ _ _ At Route)as(a & als & art & val & t & Scalar & Run & Bound & Next).
destruct(matched_binding _ _ _ _ _ _ _ _ _ Bound Next)as(b & bls & brt & rv & z & Rlp & Enc & BufAt & Tail).
destruct(matched_binding _ _ _ _ _ _ _ _ _ BufAt Tail)as(c & cls & crt & ptr & u & Alloc & Returns & Pair & ToSet).
destruct(lreach_seq _ _ _ _ _ ToSet)as[(Bad & _)|[Wrong|(v & Copied & Final)]];[discriminate Bad| |].
{ pose proof(lreach_plain _ _ _ _ _ _ Wrong)as Bad;discriminate Bad. }
destruct(call_none _ _ _ _ Copied)as(cb & cs & ct & cv & last & Copy & CopyRun & ->).
destruct(lreach_plain2 _ _ _ _ _ _ Final)as(_ & ->).
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
destruct(returned_storage_encoding_region en s t z scalar_site scalar_args a als art val string_site string_args b bls brt rv h hp out root sec live kinds buf region
Code At (conj eq_refl eq_refl) Buf Cap Graph Zone Away Scalar Run Bound (conj eq_refl eq_refl) Rlp Enc)as(n & Size & R & New & More & Safe).
set(st:=set_var(strlit "w")rv(set_locals(locals(set_var(strlit "n")val(set_locals(locals s)t)))z))in *.
pose proof(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ BufAt))as Actual.
destruct alloc40_checked as(W & I).
destruct(source_selected_heap _ W I eq_refl eq_refl eq_refl start st alloc_site Map Base eq_refl Actual)
as(real & Ptr & _ & Limit & Align).
pose proof(proj1 New)as Heap;change(heap_ptr_at st hp)in Heap;unfold heap_ptr_at in Heap;rewrite Heap in Ptr;injection Ptr as <-.
assert(Len:has_word st(strlit "w")(n2w n))by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,R;reflexivity).
destruct(allocated_storage_region st u last h hp out root sec live kinds c cls crt ptr copy_args cb cs ct cv n region
(path_code _ _ (proj1 Map) _ _ Actual)Limit Align Size Len New More Alloc Returns eq_refl eq_refl Copy CopyRun)as(Ptr & GraphEnd & RegionEnd & Value).
exists n;split;[exact Size|split;[|split;[|split;[|exact(conj GraphEnd(conj RegionEnd Value))]]]].
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ptr;reflexivity.
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- unfold st,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact Mpt.
Qed.
Theorem replay_storage_insert_region {F}(start en caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en storage_insert_site caller ->
exists s,lreach replay en scalar_site s /\
forall h hp out root sec live kinds (buf:word 64) region,
has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words(w2n buf)96) ->
exists bytes,1<=bytes<=33 /\has_word caller(strlit "enc")hp /\has_word caller(strlit "w")(n2w bytes) /\
has_word caller(strlit "mpt")h /\witness_path_graph_at caller h(heap_next hp(n2w 40))out root sec live kinds /\
witness_paths caller(w2n(heap_next hp(n2w 40)))region live kinds /\
setter_value(heap_next hp(n2w 40))h kinds live hp(n2w bytes).
Proof.
intros Map Base Visit Site.
destruct(lexical_enclosing_site scalar_mark insert_mark replay en caller storage_insert_site (proj1 insert_in_scalar)Site eq_refl)
as(q & s & Mark & At & Route).
assert(Seen:List.In q(List.filter scalar_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj2 insert_in_scalar)in Seen;destruct Seen as[<-|[]].
exists s;split;[exact At|exact(storage_insert_from_scalar start en s caller Map Base Visit At Route)].
Qed.
End QaEi.

Module Qbu2.
Import Base.
Import words.
Import panSem.
Import Qaii QaIy Qats QaG QaOP QaSE Qa1E QaHb QakJ QZ.
Open Scope N_scope.

Theorem updated_storage_buffer_away {F}(s t:state 64 F)h hp top next root sec live kinds more ks r buf size lo:
replay_buffer_away s h hp root sec live kinds(replay_buffer_words buf size) ->
w2n h+16<=buf ->buf+size<=w2n top ->ins_grown top live kinds next more ks ->
witness_paths t(w2n next)(OutsideInterval lo (w2n h)(buf+size))more ks ->
replay_buffer_away t h next r sec more ks(replay_buffer_words buf size).
Proof.
intros(Nodes & Hdr & _) Base Fit(_ & Same & Born) Paths;split;[|split;[exact Hdr|]].
- intros a(n & In & Low & High) W;destruct(Born n In)as[Old|New].
+ apply(Nodes a);[exists n;rewrite <-(proj2(Same n Old));auto|exact W].
+ destruct W as(_ & End);lia.
- intros a In(L & R);destruct(region_path_address _ _ _ _ _ _ _ _ Paths In)as(_ & Cases);lia.
Qed.
End Qbu2.

Module QcMS.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaEi Qbdt Qbu2 Qaii QaIy Qarb QakJ Qu6 QtF QaOP QaSE Qae QU QJ Qaf Qa9 QQ QG Qaa Qan QN QT.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).

Import QboJ Q15 Qdb.
Theorem returned_storage_above {F}(start en s caller last:state 64 F) body ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en QaEi.scalar_site s ->lreach QaEi.scalar_site s storage_insert_site caller ->lreach replay en storage_insert_site caller ->
QJ.entry_call caller(strlit "mpt_set")
[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Var Local(strlit "enc");Var Local(strlit "w")]body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
forall h hp out root sec live kinds (buf:word 64)low,let end_:=w2n buf+96 in
let region:=OutsideInterval low (w2n h)end_ in
key_workspace_end out<=low ->low<=w2n hp ->(forall n,live n ->low<=w2n n) ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->end_<dimword 64 ->
w2n h+16<=w2n buf ->end_<=w2n hp ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words(w2n buf)96) ->
exists next r more ks,end_<=w2n next /\witness_path_graph_at last h next out r sec more ks /\
witness_paths last(w2n next)region more ks /\(forall n,more n ->low<=w2n n) /\replay_buffer_away last h next r sec more ks(replay_buffer_words(w2n buf)96).
Proof.
intros M B Outer Scalar Route At Enter Run h hp out root sec live kinds buf low end_ region Bound Below Nodes H Buf Cap Room Fit Graph Paths Away.
destruct(storage_insert_from_scalar start en s caller M B Outer Scalar Route h hp out root sec live kinds buf region H Buf Cap Graph Paths Away)
as(bytes & Width & Ptr & Len & Handle & New & Zone & Payload).
set(top:=heap_next hp(n2w 40))in *.
destruct(positive_setter_extent top h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Payload)
as(Pnz & Lnz & Ext).
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Site.
destruct(returning_positive_setter_call_floor start caller last (Some(None,None))(strlit "mpt")
(RField 1(Var Local(strlit "e")))(Const(n2w 32))(strlit "enc")(strlit "w")body ls rt ret
h top out root sec live kinds hp (n2w bytes)end_ low Bound ltac:(lia) M B Site Enter Run Handle Ptr Len Pnz Lnz Payload New
ltac:(unfold end_;lia)ltac:(lia)Zone)as(next & r & more & ks & End & Safe & Grown).
exists next,r,more,ks;split;[pose proof(proj1 Grown);lia|split;[exact End|split;[exact Safe|split;[|]]]].
{ intros n In;destruct(proj2(proj2 Grown)n In);[auto|lia]. }
exact(updated_storage_buffer_away s last h hp top next root sec live kinds more ks r (w2n buf) 96 low
Away Room ltac:(change(end_<=w2n top);lia)Grown Safe).
Qed.
End QcMS.

Module Qa0r.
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
Import QcMS QaEi QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qaii QaIy QakJ QtF QaOP QaSE QU QaB QaZ Qf3 Qac.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation scalar:=QaEi.scalar_site.
Import QR1.
Definition storage_loop_graph {F}(s:state 64 F)h out sec (buf:word 64):Prop:=exists hp root live kinds,
w2n buf+96<=w2n hp /\witness_path_graph_at s h hp out root sec live kinds /\
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n buf+96))live kinds /\
replay_buffer_away s h hp root sec live kinds(replay_buffer_words(w2n buf)96).

Definition storage_graph_above {F}(s:state 64 F)h out sec (buf:word 64)(low:N):Prop:=exists hp root live kinds,
w2n buf+96<=w2n hp /\witness_path_graph_at s h hp out root sec live kinds /\(forall n,live n ->low<=w2n n) /\
witness_paths s(w2n hp)(OutsideInterval low (w2n h)(w2n buf+96))live kinds /\
replay_buffer_away s h hp root sec live kinds(replay_buffer_words(w2n buf)96).

Theorem normal_storage_insertion_above {F}(start en s t:state 64 F)h out sec buf low:
key_workspace_end out<=low ->low<=w2n h ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en scalar s ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->
w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
storage_graph_above s h out sec buf low ->evaluate(scalar,s)=(None,t) ->storage_graph_above t h out sec buf low.
Proof.
intros Bound Start M B Outer At H Buf Cap Room(hp & root & live & kinds & Fit & Graph & Nodes & Paths & Away)Run.
destruct(normal_lexical_binding _ _ _ _ _ _ _ Run)as(u & a & E1 & R1 & ->).
destruct(normal_lexical_binding _ _ _ _ _ _ _ R1)as(v & b & E2 & R2 & ->).
destruct(normal_lexical_binding _ _ _ _ _ _ _ R2)as(w & c & E3 & R3 & ->).
destruct(seq_done _ _ _ _ R3)as(caller & Copy & Setter).
destruct(call_none _ _ _ _ Setter)as(body & ls & rt & ret & last & Enter & Exec & ->).
pose proof(l_seqr _ storage_insert_site _ _ Copy)as E4.
assert(Route:lreach scalar s storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|exact E1]|exact E2]|exact E3]|exact E4]).
assert(Site:lreach replay en storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[exact At|exact E1]|exact E2]|exact E3]|exact E4]).
destruct(returned_storage_above start en s caller last body ls rt ret M B Outer At Route Site Enter Exec
h hp out root sec live kinds buf low Bound ltac:(lia) Nodes H Buf Cap Room Fit Graph Paths Away)as(next & r & more & ks & Limit & End & Safe & Still & Clear).
exists next,r,more,ks;exact(conj Limit(conj End(conj Still(conj Safe Clear)))).
Qed.
Theorem normal_storage_insertion_block {F}(start en s t:state 64 F)h out sec buf:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en scalar s ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->
w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
storage_loop_graph s h out sec buf ->evaluate(scalar,s)=(None,t) ->storage_loop_graph t h out sec buf.
Proof.
intros M B Outer At H Buf Cap Room (hp & root & live & kinds & Fit & Graph & Paths & Away) Run.
pose proof Graph as(_ & _ & _ & Low & Nodes & _).
destruct(normal_storage_insertion_above start en s t h out sec buf (key_workspace_end out) (N.le_refl _) Low M B Outer At H Buf Cap Room
(ex_intro _ hp(ex_intro _ root(ex_intro _ live(ex_intro _ kinds(conj Fit(conj Graph(conj Nodes(conj Paths Away)))))))) Run)
as(next & r & more & ks & Limit & End & _ & Safe & Clear).
exists next,r,more,ks;exact(conj Limit(conj End(conj Safe Clear))).
Qed.
End Qa0r.

Module QapZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QR1 Qa0r QaEi QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv QbQ Qcj Qac Qan0 QaM QnC Qmf Qg7 Qdb QdR QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation scalar:=QaEi.scalar_site.
Local Definition var x:=Var Local(strlit x):exp 64.
Definition storage_delete_site:=Call(Some(None,None))(strlit "mpt_set")
[var "mpt";RField 1(var "e");Const(n2w 32);Const(n2w 0);Const(n2w 0)].
Local Definition pass_mark(p:prog 64):=match p with
|While(Cmp asm.Less(Var Local x)_ )_=>bool_decide(x=strlit "pass")|_=>false end.
Definition storage_pass_loop:=Eval vm_compute in List.hd Skip(List.filter pass_mark(subs replay)).
Local Definition mutation_mark(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min")
|Call _ f [_;_;_;Const _;Const _]=>bool_decide(f=strlit "mpt_set")|_=>false end.
Local Definition storage_leaf(p:prog 64):=match p with Skip|Assign Local _ _=>true|_=>mutation_mark p end.
Local Example pass_checked:
normal_region_check storage_leaf replay_readers storage_pass_loop=true /\
(keeps_local(strlit "mpt")storage_pass_loop && nobind(strlit "mpt")storage_pass_loop=true) /\
(keeps_local(strlit "vbuf")storage_pass_loop && nobind(strlit "vbuf")storage_pass_loop=true) /\
List.filter mutation_mark(subs storage_pass_loop)=[scalar;storage_delete_site].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma lreach_compose {F} p(s:state 64 F) q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros Start Tail;induction Tail;[exact Start|eapply lrs;eassumption]. Qed.
Local Lemma storage_frame {F}(s t:state 64 F)h out sec buf:
state_frame t=state_frame s ->storage_loop_graph s h out sec buf ->storage_loop_graph t h out sec buf.
Proof. intros E;change(storage_loop_graph(state_frame s)h out sec buf ->storage_loop_graph(state_frame t)h out sec buf);now rewrite E. Qed.

Theorem storage_pass_preservers {F}(start en s:state 64 F)h out sec buf:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en storage_pass_loop s ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->
w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
normal_region_phrase storage_pass_loop s (fun st=>storage_loop_graph st h out sec buf) storage_delete_site ->
(forall p,storage_leaf p=true ->normal_region_phrase storage_pass_loop s(fun st=>storage_loop_graph st h out sec buf)p) /\
(forall key sh f args tail (st u:state 64 F),replay_readers f=true ->lreach storage_pass_loop s(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->storage_loop_graph st h out sec buf ->storage_loop_graph u h out sec buf).
Proof.
intros M B Outer Visit H Buf Cap Room Delete;destruct pass_checked as(Check & MH & VH & Leaves).
split.
- intros p Leaf st t At Own Run;destruct(mutation_mark p)eqn:Mark.
2:{ destruct p;cbn[storage_leaf]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate.
- rewrite evaluate_eqn in Run;injection Run as <-;exact Own.
- destruct v;try discriminate;destruct(assignment_state _ _ _ _ Run)as(x & _ & ->);exact Own. }
assert(Hit:List.In p(List.filter mutation_mark(subs storage_pass_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite Leaves in Hit;destruct Hit as[<-|[<-|[]]];[|exact(Delete _ _ At Own Run)].
apply(normal_storage_insertion_block start en st t h out sec buf M B Outer(lreach_compose _ _ _ _ _ _ Visit At));[| |exact Cap|exact Room|exact Own|exact Run].
* unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ MH At);exact H.
* unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ VH At);exact Buf.
- intros key sh f args tail st u Reader At Edge Own;inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _ |- _=>destruct Enter as(vs & _ & Lookup & _)end.
pose proof(lreach_code _ _ _ _ (lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer)Visit)At)as C.
rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _ =>
pose proof(ProofBatch0063.Qan0.replay_readers_sound f Reader vs p ls _ Lookup (set_locals ls(dec_clock st)) z _ C R)as Eq end.
apply(storage_frame st _ h out sec buf);[exact Eq|exact Own].
Qed.

Local Example scalar_continuation_clear:
List.filter mutation_mark(subs QaEi.string_site)=[].
Proof. vm_compute;reflexivity. Qed.

Theorem storage_mutation_entry {F}(start en s caller:state 64 F)h out sec buf p:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en storage_pass_loop s ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->
w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
normal_region_phrase storage_pass_loop s (fun st=>storage_loop_graph st h out sec buf) storage_delete_site ->
storage_loop_graph s h out sec buf ->lreach storage_pass_loop s p caller ->mutation_mark p=true ->
storage_loop_graph caller h out sec buf.
Proof.
intros M B Outer Visit H Buf Cap Room Delete Init At Mut.
destruct(storage_pass_preservers start en s h out sec buf M B Outer Visit H Buf Cap Room Delete)as(Atomic & Bind).
destruct(normal_region_at_site storage_pass_loop s(fun st=>storage_loop_graph st h out sec buf)
storage_leaf replay_readers (fun a b=>storage_frame a b h out sec buf) Atomic Bind p caller
(proj1 pass_checked)Init At)as[(_ & Done)|(q & u & Leaf & Reach & Own & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & v & Edge & Route)];[exact Own|].
destruct(mutation_mark q)eqn:Mark.
- assert(Hit:List.In q(List.filter mutation_mark(subs storage_pass_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite(proj2(proj2(proj2 pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];inversion Edge;subst.
assert(Seen:List.In p(List.filter mutation_mark(subs QaEi.string_site)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|exact Mut]).
rewrite scalar_continuation_clear in Seen;contradiction.
- destruct q;cbn[storage_leaf]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate;inversion Edge.
Qed.
End QapZ.

Module QaQF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qb83 QjT QaOP QaSE Qaii Qae Qad QJ Qa9 Qdb QU QG Qaa Qan Qq4 QhL Qiu QgZ QQ QN QT Qaf Qay.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Opaque evaluate guest_table.
Local Definition buf_site tail:=DecCall(strlit "vbuf")One(strlit "alloc")[Const(n2w 96:word 64)]tail.
Local Definition buffer_mark(p:prog 64):=match p with
|DecCall x _ f _ _=>bool_decide(x=strlit "vbuf") &&bool_decide(f=strlit "alloc")|_=>false end.
Local Example buffer_checked:
forallb(excluded_entry buffer_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry buffer_mark init_only)(functions guestAst)=true /\
excludes_site buffer_mark init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example alloc_decl:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Import QakJ Qbmi QtF.
Theorem reached_storage_buffer_region {F}(start en s t:state 64 F)tail a ls rt val:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en(buf_site tail)s ->
QJ.entry_call s(strlit "alloc")[Const(n2w 96)]a ls rt ->
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var(strlit "vbuf")val(set_locals(locals s)t)in
exists hp,heap_ptr_at s hp /\forall h out root sec live kinds,
witness_path_graph_at s h hp out root sec live kinds ->has_word s(strlit "mpt")h ->forall region,witness_paths s(w2n hp)region live kinds ->
has_word bound(strlit "mpt")h /\has_word bound(strlit "vbuf")hp /\w2n hp+96<dimword 64 /\
witness_path_graph_at bound h(heap_next hp(n2w 96))out root sec live kinds /\
w2n hp+96<=w2n(heap_next hp(n2w 96)) /\witness_paths bound(w2n(heap_next hp(n2w 96)))region live kinds /\
replay_buffer_away bound h(heap_next hp(n2w 96))root sec live kinds(replay_buffer_words(w2n hp)96).
Proof.
intros M Base Visit At Enter Run bound.
pose proof(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ At))as Reach.
destruct buffer_checked as(W & I & Init).
destruct(source_selected_heap buffer_mark W I Init eq_refl eq_refl start s(buf_site tail)M Base eq_refl Reach)
as(hp & Heap & _ & Lim & Al).
exists hp;split;[exact Heap|];intros h out root sec live kinds G Handle region Zone.
pose proof(path_code _ _ (proj1 M) _ _ Reach)as C.
destruct(checked_scalar_call_argument s _ _ a ls rt _ _ _ 0%nat _ _ C Enter alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as <-.
set(z:=set_locals ls(dec_clock s))in *.
destruct(returning_replay_buffer z t h hp out root sec live kinds _ val C Lim Narg G Run)
as(Ptr & Fit & New & _).
destruct(allocated_window_away z t h hp out root sec live kinds _ val C Lim Al Narg G Run)
as(Nodes & Hdr & Paths).
split;[unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Handle|].
split;[unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ptr;reflexivity|].
split;[change(w2n hp<=w2n heap_limit)in Lim;assert(w2n heap_limit+96<dimword 64)by(vm_compute;reflexivity);lia|].
split;[exact New|split;[exact Fit|split]].
- destruct G as(_ & _ & _ & _ & _ & _ & Blocks & _).
destruct(heap_alloc_return z t _ val C Narg Run)as(base & _ & _ & _ & _ & Mem & _).
refine(frame_path_region s bound h hp _ out root sec live kinds region (fun _=>False) Blocks Zone _ _ New).
+ intros addr _;exact(f_equal(fun m=>m addr)Mem).
+ intros addr _ Bad;exact Bad.
- split;[intros addr In (Overlap & _);exact(Nodes addr In Overlap)|split].
+ intros addr In (Overlap & _);exact(Hdr addr In Overlap).
+ intros addr In (Overlap & _);exact(Paths addr In Overlap).
Qed.
End QaQF.

Module QaSF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QapZ QaEi QaQF QJ Qa9 Q15 Qdb QdR QN QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition storage_constructor_args:=[loc "nodedb";loc "old_root";Const(n2w 1)].
Definition storage_replay_target(p:prog 64):=match p with
|While _ _=>QapZ.pass_mark p
|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min")
|Call _ f (Var Local m::_)=>bool_decide(f=strlit "mpt_set") &&bool_decide(m=strlit "mpt")
|_=>false end.
Local Definition make_storage(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "mpt")|_=>false end.
Local Definition storage_constructor:=Eval vm_compute in List.hd Skip(List.filter make_storage(subs replay)).
Local Definition after_pass:=match storage_constructor with DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq _ q)))=>q|_=>Skip end.
Local Definition pass_pair:=Seq storage_pass_loop after_pass.
Local Definition pass_decl:=Dec(strlit "pass")One(Const(n2w 0))pass_pair.
Definition storage_buf_binding:=DecCall(strlit "vbuf")One(strlit "alloc")[Const(n2w 96)]pass_decl.
Definition storage_handle_binding:=DecCall(strlit "mpt")One(strlit "mpt_from_witness")storage_constructor_args storage_buf_binding.
Local Example actual_storage_region:inside_mark make_storage storage_replay_target replay=true /\
List.filter make_storage(subs replay)=[storage_handle_binding] /\List.filter storage_replay_target(subs after_pass)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma binding_on_route {F} root(en s caller:state 64 F)target key sh f args tail:
storage_replay_target target=true ->
lreach root en(DecCall key sh f args tail)s ->lreach(DecCall key sh f args tail)s target caller ->storage_replay_target(DecCall key sh f args tail)=false ->
exists body ls rt v z,QJ.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let u:=set_var key v(set_locals(locals s)z)in lreach root en tail u /\lreach tail u target caller.
Proof.
intros M At Path Bad;destruct(lreach_first _ _ _ _ Path)as[(E & _)|(q & u & Edge & Tail)];[congruence|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.

Theorem storage_pass_origin {F}(en caller:state 64 F)p:
lreach replay en p caller ->storage_replay_target p=true ->
exists s body ls rt hval z,
lreach replay en storage_handle_binding s /\QJ.entry_call s(strlit "mpt_from_witness")storage_constructor_args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return hval),z) /\
let u:=set_var(strlit "mpt")hval(set_locals(locals s)z)in
exists a als art val t,lreach replay en storage_buf_binding u /\QJ.entry_call u(strlit "alloc")[Const(n2w 96)]a als art /\
evaluate(a,set_locals als(dec_clock u))=(Some(panSem.Return val),t) /\
let loop_start:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")val(set_locals(locals u)t))in
lreach replay en storage_pass_loop loop_start /\lreach storage_pass_loop loop_start p caller.
Proof.
intros Site Target.
destruct(lexical_enclosing_site make_storage storage_replay_target replay en caller p (proj1 actual_storage_region)Site Target)
as(q & s & Mark & At & Path).
assert(Seen:List.In q(List.filter make_storage(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 actual_storage_region))in Seen;destruct Seen as[<-|[]].
destruct(binding_on_route _ _ _ _ _ _ _ _ _ _ Target At Path eq_refl)as(b & bls & brt & hv & z & Enter & Run & Buf & Next).
exists s,b,bls,brt,hv,z;split;[exact At|split;[exact Enter|split;[exact Run|]]].
destruct(binding_on_route _ _ _ _ _ _ _ _ _ _ Target Buf Next eq_refl)as(a & als & art & val & t & Open & Alloc & Pass & From).
exists a,als,art,val,t;split;[exact Buf|split;[exact Open|split;[exact Alloc|]]].
destruct(lreach_first _ _ _ _ From)as[(-> & _)|(q & st & Edge & Rest)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ Pass Edge)as Pair;inversion Edge;subst.
match goal with Eq:eval _ (Const _) = Some _ |- _=>cbn[eval]in Eq;injection Eq as <- end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Inside|(v & Done & Wrong)]];[discriminate Target| |].
- split;[exact(lrs _ _ _ _ _ _ Pair(l_seql _ _ _))|exact Inside].
- assert(Absent:List.In p(List.filter storage_replay_target(subs after_pass)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Wrong)|exact Target]).
rewrite(proj2(proj2 actual_storage_region))in Absent;contradiction.
Qed.
End QaSF.

Module Qb88.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.

Import Qae9 QaiE QPX QwZ.
Import Qacn QafN QapV QanM.
Import QaWe.

Import QEN.
Import Q7t Q1Q QaT QaA QaL QJZ QaAf Qau Qao.
Import QCt Qaa Qac.




Lemma returned_tail_frame {F}(s t:state 64 F) f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists pc ls rt z,QJ.entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) /\
memory t=memory z /\globals t=globals z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[pc [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[r|] z] eqn:Run;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as -> <-].
exists pc,ls,rt,z;split;[exists vs;exact(conj A(conj L C))|exact(conj Run(conj eq_refl eq_refl))].
Qed.
End Qb88.

Module Qbrz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qb88 Qbdf Qa9Z Qma Qjc QQ QT QN QU QJ Qaf Qao Qax Qae QaN Qad Qat.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem returning_replay_preserves_older_words {F}(s t:state 64 F) hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(function_body guestFn_mpt_from_witness,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hp)(globals t) /\
forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Map Arena Order Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(vs & body & ls & sh & value & mid & last & Args & Lookup & Decode & Tail & ->).
assert(Decoder:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=
Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One)))
by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map)Decoder Lookup)as ->.
set(enter:=set_locals ls(dec_clock s))in Decode.
destruct(public_decoder_heap_floor enter mid hp fp sp value Map Arena Order Decode)
as(next & Next & Grow & Limit).
assert(Decoded:forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory mid a=memory s a).
{ intros a Low High;apply(public_decoder_old_heap enter mid hp fp sp value a Map Arena Order Decode High).
intro Bad;rewrite Bad in Low;change(88<=24)in Low;lia. }
destruct(returned_tail_frame _ _ _ _ _ Tail)as(pc & pars & rt & final & Enter & Make & Memory & Globals).
destruct Enter as(args & _ & Found & _).
assert(C:code mid=guest_table).
{ exact(proj1(mapped_preserved _ _ _ _ Decode Map)). }
change(lookup_code(code mid)(strlit "mpt_new")args=Some(pc,(pars,rt)))in Found.
rewrite C in Found.
assert(Constructor:FLOOKUP guest_table(strlit "mpt_new")=
Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))
by(vm_compute;reflexivity).
destruct(lookup_two_constructor_words guest_table (strlit "mpt_new") (strlit "root_node") (strlit "secured")
(function_body guestFn_mpt_new)One args pc pars rt ltac:(discriminate)Constructor Found)
as(-> & root & secured & Root & Secured).
lazymatch type of Make with evaluate(_,?z)=_=>set(init:=z)in * end.
destruct(mpt_new_publishes_root init final next root secured ret C Next Limit Root Secured Make)
as((_ & Room & Max & Field & Frame) & _).
split.
- change(allocated_through(w2n hp)(globals last)).
rewrite Globals,Field;exists(heap_next next(n2w 16));split;[rewrite FLOOKUP_UPDATE;reflexivity|lia].
- intros a Above Below;change(memory last a=memory s a).
rewrite Memory,Frame;[exact(Decoded a Above Below)|left;lia].
Qed.
End Qbrz.

Module QdcA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa9 QdR Qls Qdv Qan QJ QU QaM Quu Qci QiS QN QT Qcj.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition replay_scope:=function_body guestFn_compute_state_root.
Definition replay_registry_binding:=
match replay_scope with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ q)))=>q
| _=>panLang.Skip
end.
Local Definition replay_registry_tail:=
match replay_registry_binding with Dec _ _ _ q=>q|_=>panLang.Skip end.

Local Example replay_registry_binding_shape:
replay_registry_binding=Dec(strlit "nodedb")One
(panLang.Load One(global_field(strlit "ws")(n2w 0)))replay_registry_tail.
Proof. reflexivity. Qed.

Local Example replay_preserves_nodedb:
keeps_local(strlit "nodedb")replay_registry_tail && nobind(strlit "nodedb")replay_registry_tail=true.
Proof. vm_compute;reflexivity. Qed.

Local Ltac impossible_replay_constructor Call :=
cbn[calls_here]in Call;first[contradiction|destruct Call as[Name _];discriminate Name].

Local Ltac replay_prefix_edge Path Prefix At Rest Call :=
let Eq:=fresh "Head" in let q:=fresh "next" in let u:=fresh "state" in
let Edge:=fresh "Edge" in
destruct(lreach_first _ _ _ _ Path)as[(Eq & _)|(q & u & Edge & Rest)];
[rewrite Eq in Call;impossible_replay_constructor Call|];
pose proof(lrs _ _ _ _ _ _ Prefix Edge)as At;
inversion Edge;subst;clear Path Edge.

Theorem replay_constructor_reads_registry {F}(en site:state 64 F) q args:
lreach replay_scope en q site ->calls_here q(strlit "mpt_from_witness")args ->
exists gate,lreach replay_scope en replay_registry_binding gate /\
forall ws db,eval gate(global_field(strlit "ws")(n2w 0))=Some(ValWord ws) ->
memory gate ws=panSem.Word db ->has_word site(strlit "nodedb")db.
Proof.
intros Path Call.
pose proof(lr0 replay_scope en)as At0.
cbn[replay_scope function_body guestFn_compute_state_root body]in Path.
replay_prefix_edge Path At0 At1 Path1 Call.
replay_prefix_edge Path1 At1 At2 Path2 Call.
replay_prefix_edge Path2 At2 At3 Path3 Call.
replay_prefix_edge Path3 At3 At4 Path4 Call.
lazymatch type of Path4 with lreach _ ?gate _ _ =>
exists gate;split;[exact At4|];
change(lreach replay_registry_binding gate q site)in Path4 end.
rewrite replay_registry_binding_shape in Path4.
destruct(lreach_dec _ _ _ _ _ _ _ Path4)as[(Eq & _)|(value & LoadedValue & Tail)].
{ rewrite Eq in Call;impossible_replay_constructor Call. }
intros ws db Address Registry.
destruct(load_scalar_word _ _ _ _ Address LoadedValue)as(w & -> & Cell).
rewrite Registry in Cell;injection Cell as <-.
unfold has_word.
rewrite(lreach_lkeep _ _ _ _ _ replay_preserves_nodedb Tail).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdcA.

Module QdcB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdcA QcMJ Q6s Qa9 QdR Qls Qdv Qcj QaM QU Qah QaFq QiS Qaj QJ Qaf QN QT Qad Qae QQ Qao Qan.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition registry_decl(p:prog 64):=
match p with Dec k _ _ _=>bool_decide(k=strlit "nodedb")|_=>false end.
Local Definition after_registry:=
match replay_registry_binding with Dec _ _ _ q=>q|_=>panLang.Skip end.

Local Example registry_tail_keeps_key:
keeps_local(strlit "nodedb")after_registry && nobind(strlit "nodedb")after_registry=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma registry_binding_cannot_repeat {F}(s t:state 64 F):
lreach replay_registry_binding s replay_registry_binding t ->t=s.
Proof.
intro Path.
change(lreach(Dec(strlit "nodedb")One
(panLang.Load One(global_field(strlit "ws")(n2w 0)))after_registry)s replay_registry_binding t)in Path.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(_ & ->)|(v & _ & Tail)];[reflexivity|].
lazymatch type of Tail with lreach _ ?entry _ _ =>
assert(All:forall p u,lreach after_registry entry p u ->
keeps_local(strlit "nodedb")p && nobind(strlit "nodedb")p=true)
end.
{ intros p u Trace;induction Trace as[|q x p y Rest IH Edge];[exact registry_tail_keeps_key|].
exact(proj1(lk_child _ _ _ _ _ IH Edge)). }
pose proof(All _ _ Tail)as Q;vm_compute in Q;discriminate Q.
Qed.

Local Ltac not_registry Eq :=
let E:=fresh "NotRegistry" in
pose proof(f_equal registry_decl Eq)as E;
vm_compute in E;discriminate E.

Theorem replay_registry_binding_older_words {F}(en gate:state 64 F) hp:
mapped en ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
lreach (function_body guestFn_compute_state_root)en replay_registry_binding gate ->
FLOOKUP(globals gate)(strlit "ws")=FLOOKUP(globals en)(strlit "ws") /\
forall a,w2n a+8<=w2n hp ->memory gate a=memory en a.
Proof.
intros Map Heap Limit Path.
cbn[function_body guestFn_compute_state_root body]in Path.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)
as[(Eq & _)|(p & ls & rt & val & finish & Entry & Copy & _ & Tail)];[not_registry Eq|].
destruct Entry as(args & _ & Lookup & _).
assert(CopyDecl:FLOOKUP guest_table(strlit "htab_copy")=
Some([(strlit "t",One)],(function_body guestFn_htab_copy,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map)CopyDecl Lookup)as ->.
destruct(returning_table_copy_older_words (set_locals ls(dec_clock en)) finish hp val
Map Heap Limit Copy)as(next & -> & Hp & (Gap & Max) & CopyKey & CopyWords).
set(copied:=set_var(strlit "cache")(ValWord hp)(set_locals(locals en)finish))in *.
change(heap_ptr_at copied next)in Hp.
assert(Mc:mapped copied)by exact(mapped_preserved _ _ _ _ Copy Map).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Tail)
as[(Eq & _)|(q & ls' & rt' & v & last & Allocation & New & _ & Rest)];[not_registry Eq|].
destruct Allocation as(vs & _ & Look & _).
assert(NewDecl:FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mc)NewDecl Look)as ->.
pose proof(constructor_heap_prefix (set_locals ls'(dec_clock copied)) last next v Mc Hp Max New)as NewWords.
pose proof(run_keeps_key _ _ world_state_unchanged_by_tables
(function_body guestFn_htab_new,set_locals ls'(dec_clock copied))(proj1 Mc)
ltac:(vm_compute;reflexivity) _ _ New)as NewKey.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Eq & _)|(sw & _ & AtSw)];[not_registry Eq|].
destruct(lreach_dec _ _ _ _ _ _ _ AtSw)as[(Eq & _)|(aw & _ & AtAw)];[not_registry Eq|].
pose proof(registry_binding_cannot_repeat _ _ AtAw)as ->.
change(FLOOKUP(globals last)(strlit "ws")=FLOOKUP(globals en)(strlit "ws") /\
forall a,w2n a+8<=w2n hp ->memory last a=memory en a).
split.
- rewrite NewKey;exact(CopyKey(strlit "ws")ltac:(discriminate)).
- intros a Above;rewrite NewWords by lia;exact(CopyWords a Above).
Qed.

Theorem state_root_constructor_registry_argument {F}(en site:state 64 F) q args hp ws db:
mapped en ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
memory en ws=panSem.Word db ->w2n ws+8<=w2n hp ->
lreach (function_body guestFn_compute_state_root)en q site ->
calls_here q(strlit "mpt_from_witness")args ->
has_word site(strlit "nodedb")db.
Proof.
intros Map Heap Limit Ws Db Fit At Here.
destruct(replay_constructor_reads_registry en site q args At Here)as(gate & Path & Registry).
destruct(replay_registry_binding_older_words en gate hp Map Heap Limit Path)as(Keys & Words).
apply(Registry ws db).
- change(eval gate(gas_addr(strlit "ws")0)=Some(ValWord ws)).
pose proof(gas_address_eval gate _ ws 0 ltac:(now rewrite Keys))as Address.
rewrite(proj1 WORD_ADD_0)in Address;exact Address.
- rewrite Words by exact Fit;exact Db.
Qed.
End QdcB.

Module Qcvv.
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
Import QdcB QcMI Qa9 Qdv QdR Qan QJ Qaf QU QQ QT QN QBP Qbn Qad Qae.

Local Opaque evaluate guest_table.

Local Definition registered_replay_args(args:list(exp 64)):bool:=
match args with
|[Var Local key;_;Const secured]=>bool_decide(key=strlit "nodedb") && bool_decide(secured=n2w 1)
|_=>false
end.

Local Example replay_args_checked:
forallb registered_replay_args(allcalls(strlit "mpt_from_witness")(function_body guestFn_compute_state_root))=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma registered_args_form args:
registered_replay_args args=true ->exists root,args=[Var Local(strlit "nodedb");root;Const(n2w 1)].
Proof.
intro Check;unfold registered_replay_args in Check.
repeat match type of Check with context[match ?value with _=>_ end] =>
destruct value;try discriminate Check
end.
apply andb_true_iff in Check as(Key & Flag).
apply bool_decide_spec in Key,Flag;subst;eexists;reflexivity.
Qed.

Theorem replay_constructor_entry_parameters {F}(en site:state 64 F) q args body ls sh db:
code site=guest_table ->
lreach (function_body guestFn_compute_state_root)en q site ->
calls_here q(strlit "mpt_from_witness")args ->
has_word site(strlit "nodedb")db ->
entry_call site(strlit "mpt_from_witness")args body ls sh ->
body=function_body guestFn_mpt_from_witness /\
let replay:=set_locals ls(dec_clock site)in
has_word replay(strlit "db")db /\has_word replay(strlit "secured")(n2w 1) /\
exists hash,has_word replay(strlit "root_hash")hash.
Proof.
intros Code Authority Here Db Enter.
pose proof(allcalls_reach _ _ _ _ _ _ Authority Here)as Mentioned.
pose proof(proj1(forallb_forall _ _)replay_args_checked args Mentioned)as Scanned.
destruct(registered_args_form args Scanned)as(root & ->).
destruct Enter as(values & Eval & Lookup & Time).
cbn[OPT_MMAP eval]in Eval;rewrite Db in Eval.
destruct(eval site root)as[key|]eqn:E in Eval;[|discriminate Eval].
injection Eval as <-.
assert(Fn:FLOOKUP guest_table(strlit "mpt_from_witness")=
Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],
(function_body guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Fn in Lookup.
destruct(_ && _)%bool eqn:Shape in Lookup;[|discriminate Lookup].
injection Lookup as <- <- _.
apply andb_true_iff in Shape as(_ & Tests);apply bool_decide_spec in Tests.
cbn[List.map]in Tests.
destruct(rel_cons _ _ _ _ Tests)as(a & t & Eq & First & Rest);injection Eq as <- <-.
destruct(rel_cons _ _ _ _ Rest)as(b & u & Eq' & Middle & End).
injection Eq' as <- <-.
cbn[snd]in Middle.
destruct(shaped_one key(eq_sym Middle))as(hash & ->).
split;[reflexivity|cbn zeta].
unfold has_word;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|exists hash;reflexivity]].
Qed.

Open Scope N_scope.

Theorem state_root_replay_entry_operands {F}(en site:state 64 F) q args body ls sh hp ws db:
mapped en ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
memory en ws=panSem.Word db ->w2n ws+8<=w2n hp ->
reached (function_body guestFn_compute_state_root)en q site ->
calls_here q(strlit "mpt_from_witness")args ->
entry_call site(strlit "mpt_from_witness")args body ls sh ->
let replay:=set_locals ls(dec_clock site)in
body=function_body guestFn_mpt_from_witness /\
reached (function_body guestFn_compute_state_root)en body replay /\
has_word replay(strlit "db")db /\has_word replay(strlit "secured")(n2w 1) /\
exists hash,has_word replay(strlit "root_hash")hash.
Proof.
intros Map Heap Limit Ws Cell Fit Visit Here Enter.
pose proof(replay_constructor_in_local_activation en site q args (proj1 Map)Visit Here)as Local.
pose proof(state_root_constructor_registry_argument en site q args hp ws db
Map Heap Limit Ws Cell Fit Local Here)as Registry.
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
destruct(replay_constructor_entry_parameters en site q args body ls sh db Code Local Here Registry Enter)
as(Name & Db & Secured & Hash).
split;[exact Name|split;[|exact(conj Db(conj Secured Hash))]].
eapply reached_child;[exact Visit|].
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply bound_run|eapply called_run];exact Enter.
Qed.
End Qcvv.

Module Qa1F.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QiC QT QCt Qay Qap QHL Qa4 QcJ QcH QQ QeJ QaFt Qab Qai Qdy QgZ QeL Qbhc QfE Qan QJ Qbt QaN Qbrz QqA Qcvv QajU QbN Qaa QN QtF QG Qiu Qad Qao Qax Qae.

Open Scope N_scope.

Local Abbreviation replay := (function_body guestFn_compute_state_root).
Local Abbreviation make_handle := (function_body guestFn_mpt_from_witness).
Local Definition witness_constructor_call (p:prog 64):=
match p with Call _ f _ | DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_from_witness") |_=>false end.

Local Example witness_constructor_observers:
forallb(excluded_entry witness_constructor_call arena_family)(functions guestAst)=true /\
forallb(excluded_entry witness_constructor_call init_only)(functions guestAst)=true /\
excludes_site witness_constructor_call init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Local Lemma reached_witness_constructor_arenas {F}(start caller:state 64 F)site args lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start site caller ->lower<=clock caller ->
calls_here site(strlit "mpt_from_witness")args ->guest_arenas caller.
Proof.
intros Map Base Standalone Saved Caller Low Here.
assert(Mark:witness_constructor_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct witness_constructor_observers as(A & I & M).
exact(paired_source_arena witness_constructor_call start caller site lower
A I eq_refl eq_refl M ltac:(intros tag;destruct tag;reflexivity) ltac:(intros;reflexivity)
Map Base Standalone Saved Mark Caller Low).
Qed.




Local Example witness_constructor_decl:
FLOOKUP guest_table(strlit "mpt_from_witness")=
Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(make_handle,One)) /\
evm_quiet_fn(strlit "mpt_from_witness")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem replay_constructor_keeps_registry {F}(start en fin:state 64 F)ws hi lower outcome q args:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start replay en ->
evaluate(replay,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
calls_here q(strlit "mpt_from_witness")args ->
preserves_invocation replay en (replay_registry_interval en ws hi) q(strlit "mpt_from_witness")args.
Proof.
intros Map Base Standalone Saved Scope Whole Low Hi Here caller body ls rt r last At Live Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Scope At)as Caller.
pose proof(path_mapped _ _ _ _ Map Caller)as Mc.
pose proof(reached_exit_clock _ _ _ _ At)as Time;rewrite Whole in Time.
destruct(reached_witness_constructor_arenas start caller q args lower Map Base Standalone Saved Caller
(N.le_trans _ _ _ Low Time)Here)as(hp & fp & sp & Pointers & Arena).
destruct(quiet_call_finishes_as_return caller last(strlit "mpt_from_witness")args body ls rt r
(proj1 Mc)(proj2 witness_constructor_decl)Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & _ & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mc)(proj1 witness_constructor_decl)Lookup)as ->.
destruct(Live)as((top & Hp & Room) & Words).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord top))in Hp.
rewrite(proj1 Pointers)in Hp;injection Hp as <-.
destruct(returning_replay_preserves_older_words (set_locals ls(dec_clock caller))last hp fp sp ret Mc Pointers Arena Run)
as((next & Next & Grow & Limit) & Kept).
split;[exists next;split;[exact Next|lia]|].
intros a Above Below;rewrite Kept by lia;exact(Words a Above Below).
Qed.
End Qa1F.

Module QcMT.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QqA Qbhc QaFt QG QJ Qaf QT QN QU QQ QcJ Qap Qax Qae Qad QaN Qab.

Open Scope N_scope.

Import QbUX Qbmh QbUW Qaii QtF QarZ Qln QHf QIk Qa0q Qawe Qs4.
Import Qa9Z Qb85 Qu6.
Theorem registered_decoder_pool_paths {F}(start owner en t:state 64 F) ws lo hi hash ret:
mapped en ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->registered_witness_layout start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->has_word en(strlit "db")db) ->
has_word en(strlit "root_hash")hash ->guest_arenas en ->allocated_through(w2n ws)(globals en) ->
memaddrs en=memaddrs owner ->be en=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory en a=memory owner a) ->
evaluate(function_body guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return ret),t) ->
exists top kinds live root,ret=ValWord root /\dv_pool t top live kinds /\live_child live root /\
separated_graph_paths t(w2n top)live kinds /\
forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->
(forall n,live n ->key_workspace_end out<=w2n n) /\path_cells_above t(key_workspace_end out)live kinds.
Proof.
intros M Low Room (Sponge & _ & _ & _ & HashRoom & db & rows & count & Cell & Extent & Registry) Range Db Hash
(hp & fp & sp & Arena & Order) Alloc Dom Byte Keep Run.
pose proof(proj1 Arena)as H;destruct Alloc as(top & Top & Fit & Cap);rewrite H in Top;injection Top as <-.
assert(Credit:allocated_through(w2n ws)(globals en))by(exists hp;auto).
destruct(decoded_witness_root_paths en t hp fp sp db hash rows count lo hi ret M Arena Order (Registry en Credit Dom Byte Keep)
ltac:(lia) ltac:(lia) (Db db Cell) Hash Run)as(bound & kinds & live & root & Result & Final & Forest & Sep & In & Extras & Paths & CA).
destruct Final as(last & Hlast & Bd & Limit).
destruct(public_decoder_heap_floor en t hp fp sp ret M Arena Order Run)as(other & Ho & Up & _).
unfold heap_ptr_at in Ho;rewrite Hlast in Ho;injection Ho as <-.
exists last,kinds,live,root;split;[exact Result|split;[|split;[exact In|split;[exact(paths_floor_up t _ _ live kinds Bd Paths)|]]]].
- apply(decoded_root_dv_pool t hp bound last lo hi kinds live Forest Sep Extras Hlast Bd Up Limit Low ltac:(lia) ltac:(lia)).
exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
- intros out Bind;assert(Work:key_workspace_end out<=w2n hp)by(unfold key_workspace_end;pose proof(HashRoom out Bind);lia).
split;[|exact(cells_above_lower t _ _ live kinds Work CA)].
intros node Member;destruct(Sep node Member)as[Bad|Above];[destruct(kinds node);cbn[trie_block_bytes]in Bad;lia|lia].
Qed.
End QcMT.

Module QcMU.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QqA Qbhc QaFt QG QJ Qaf QT QN QU QQ QcJ Qap Qax Qae Qad QaN Qab.

Open Scope N_scope.

Import QbUX Qbmh QbUW Qaii QtF QarZ Qln QHf QIk Qa0q Qawe Qs4.
Import alignment.
Import Qu6 Qma Qat Qats QaG QZ Qaf QaDJ.
Import QOK QQr Qh9 QQ4 Qak.
Lemma paths_before_handle {F}(s t:state 64 F)(h:word 64) live kinds:
trie_blocks(w2n h)live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a<w2n h ->memory t a=memory s a) ->
separated_graph_paths s(w2n h)live kinds ->separated_graph_paths t(w2n h)live kinds.
Proof.
intros Blocks D Be Keep Paths n In Pb;destruct(Paths n In Pb)as(key & len & P & L & Slice & Dj).
pose proof(proj1 Blocks n In)as Fit;pose proof(w2n_lt h)as Lim.
assert(Big:48<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
exists key,len;rewrite !Keep by(rewrite frame_slot_offset by lia;lia);split;[exact P|split;[exact L|split;[|exact Dj]]].
destruct Slice as[Z|(Bound & Read)];[now left|right;split;[exact Bound|]].
intros j J;destruct(Read j J)as(w & Byte & Small);exists w;split;[|exact Small].
unfold loaded_byte,mem_load_byte in *;rewrite D,Be,Keep;[exact Byte|].
rewrite byte_align_w2n,frame_slot_offset by lia;pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate));lia.
Qed.
Theorem publish_decoded_paths_before_handle {F}(s t:state 64 F)h out root sec ret live kinds:
mapped s ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=w2n h ->
has_word s(strlit "root_node")root ->has_word s(strlit "secured")sec ->
dv_pool s h live kinds ->live_child live root ->(forall n,live n ->key_workspace_end out<=w2n n) ->
separated_graph_paths s(w2n h)live kinds ->path_cells_above s(key_workspace_end out)live kinds ->
evaluate(function_body guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord h /\witness_path_graph_at t h (heap_next h(n2w 16))out root sec live kinds /\
separated_graph_paths t(w2n h)live kinds.
Proof.
intros M H Cap Hash Work R S Pool Child Above Paths Keys Run.
destruct(mpt_new_publishes_root s t h root sec ret (proj1 M) H Cap R S Run)as((Value & Size & Limit & Globals & Keep) & Handle).
set(next:=heap_next h(n2w 16))in *.
assert(Hp:heap_ptr_at t next)by(unfold heap_ptr_at;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n h ->memory t a=memory s a)by(intros a A;apply Keep;left;lia).
destruct(dv_pool_frame s t h next live kinds Pool ltac:(lia) Hp Old)as(_ & Blocks & Graph & Floor & Vs & Cache & Edges).
destruct Pool as(_ & Prev & G & F0 & V & C & E).
assert(D:holds(dv_memory h kinds live)(memory t)).
{ apply(holds_local _ (memory s)(memory t));[intros a Own;apply Old;exact(proj1(dv_memory_footprint h kinds live out Prev Above)a Own)|].
exact(conj G(conj V(conj C(conj E(proj1 Prev))))). }
assert(Before:separated_graph_paths t(w2n h)live kinds).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(paths_before_handle s t h live kinds Prev Dom Be);[intros a Fit;apply Keep;left;exact Fit|exact Paths]. }
split;[exact Value|split;[|exact Before]].
unfold witness_path_graph_at;split;[exact Hp|split].
- rewrite Globals,FLOOKUP_UPDATE;exact Hash.
- split;[exact Size|split;[exact Work|split;[exact Above|split]]].
+ intros n In;left;exact(proj1 Prev n In).
+ split;[exact Blocks|split;[exact Floor|split]].
* split;[exact(conj Graph(conj Vs(conj Cache(conj Edges(proj1 Blocks)))))|].
destruct D as(_ & Orig & _);intros n off In O Non;destruct(Orig n off In O)as(_ & _ & _ & Range).
left;exact(proj1(proj2(proj2(Range Non)))).
* split;[exact Handle|split;[exact Child|split]].
-- exact(paths_floor_up t (w2n h) (w2n next) live kinds ltac:(lia) Before).
-- exact(old_cells_survive s t h _ live kinds kinds Keys Prev Old (fun _ _=>eq_refl)).
Qed.
End QcMU.

Module QciW.
Import Base.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QqA Qbhc QaFt QG QJ Qaf QT QN QU QQ QcJ Qap Qax Qae Qad QaN Qab.

Open Scope N_scope.

Import QbUX Qbmh QbUW Qaii QtF QarZ Qln QHf QIk Qa0q Qawe Qs4.
Import Qa9Z Qb85 Qu6.
Import extra.
Import QcMT QcMU QEG Qat QaL Qaa Qac Qao.
Local Opaque evaluate guest_table.
Local Lemma tail_result_frame {F}(s t:state 64 F) f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists pc ls rt z,QJ.entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) /\
state_frame t=state_frame z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[pc [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[r|] z] eqn:Run;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as -> <-].
exists pc,ls,rt,z;split;[exists vs;exact(conj A(conj L C))|exact(conj Run eq_refl)].
Qed.
Import QIk.
Theorem registered_witness_handle_separated {F}(start owner s t:state 64 F)ws lo hi hash sec ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_mpt_from_witness)s ->
has_word s(strlit "secured")sec ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->
registered_witness_layout start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->has_word s(strlit "db")db) ->has_word s(strlit "root_hash")hash ->
guest_arenas s ->allocated_through(w2n ws)(globals s) ->memaddrs s=memaddrs owner ->be s=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory owner a) ->
evaluate(function_body guestFn_mpt_from_witness,s)=(Some(panSem.Return ret),t) ->
exists h out root live kinds,ret=ValWord h /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
witness_path_graph_at t h(heap_next h(n2w 16))out root sec live kinds /\separated_graph_paths t(w2n h)live kinds.
Proof.
intros M B At Sec Low Room Registry Range Db Hash Arenas Alloc Dom Byte Keep E.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Run & Tail & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ (reached_root _ s) E) as(vs2 & pc2 & ls2 & rt2 & val2 & z2 & last2 & A2 & L2 & First & R2 & Second & _).
rewrite Args in A2;injection A2 as <-;rewrite Look in L2;injection L2 as <- <- <-;rewrite Run in R2;injection R2 as <- <-.
assert(Fn:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look) as ->.
assert(Operands:forall db hash,has_word s(strlit "db")db ->has_word s(strlit "root_hash")hash ->
has_word (set_locals ls(dec_clock s))(strlit "db")db /\
has_word (set_locals ls(dec_clock s))(strlit "root_hash")hash).
{ intros key row KeyArg HashArg.
cbn[OPT_MMAP eval]in Args;rewrite KeyArg,HashArg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as LocalShape _.
unfold has_word;cbn[set_locals locals];rewrite <-LocalShape,!FLOOKUP_FUPDATE_LIST;auto. }
pose proof Registry as Info;destruct Info as(_ & _ & _ & _ & _ & db & rows & count & Cell & _).
destruct(Operands db hash (Db db Cell) Hash)as(DbEn & HashEn).
assert(Param:forall x,memory owner ws=panSem.Word x ->has_word(set_locals ls(dec_clock s))(strlit "db")x).
{ intros x Hx;rewrite Cell in Hx;injection Hx as <-;exact DbEn. }
destruct(registered_decoder_pool_paths start owner (set_locals ls(dec_clock s)) z ws lo hi hash val
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At First)) Low Room Registry Range Param HashEn Arenas Alloc Dom Byte Keep Run)
as(h & kinds & live & root & -> & Pool & Child & Paths & Keys).
lazymatch type of Tail with evaluate(_,?en)=_=>set(caller:=en) in * end.
pose proof(reached_trans _ _ _ _ _ _ At Second)as CallerAt.
pose proof(path_code _ _ (proj1 M) _ _ CallerAt) as Cc.
destruct(tail_result_frame _ _ _ _ _ Tail) as(body & pars & shape & end_ & Enter & Make & Same).
assert(New:reached QG.entry_call start body(set_locals pars(dec_clock caller))) by(eapply reached_child;[exact CallerAt|apply called_run with(rt:=shape);exact Enter]).
destruct Enter as(us & A & L & _);cbn [OPT_MMAP eval] in A;unfold caller in A;cbn [set_var set_locals locals] in A;rewrite !FLOOKUP_UPDATE,Sec in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cc,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Make with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "root_node")root) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(S:has_word entry(strlit "secured")sec) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(trie_allocation_workspace start entry (function_body guestFn_mpt_new) M B eq_refl New)as(out & Installed & HashOut & base & Hbase & Work & Limit).
assert(H:heap_ptr_at entry h)by(exact(proj1 Pool)).
unfold heap_ptr_at in H;rewrite H in Hbase;injection Hbase as <-.
destruct(Keys out Installed)as(Nodes & Cells).
destruct(publish_decoded_paths_before_handle entry end_ h out root sec ret live kinds (path_mapped _ _ _ _ M New) H Limit HashOut Work
N S Pool Child Nodes Paths Cells Make)as(Value & Graph & PathsBelow).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Installed|]].
change(witness_path_graph_at(state_frame last)h(heap_next h(n2w 16))out root sec live kinds /\separated_graph_paths(state_frame last)(w2n h)live kinds);rewrite Same;exact(conj Graph PathsBelow).
Qed.
End QciW.

Module QbUY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QiC QT QCt Qay Qap QHL Qa4 QcJ QcH QQ QeJ QaFt Qab Qai Qdy QgZ QeL Qbhc QfE Qan QJ Qbt QaN Qbrz QqA Qcvv QajU QbN Qaa QN QtF QG Qiu Qad Qao Qax Qae.

Open Scope N_scope.

Local Abbreviation replay := (function_body guestFn_compute_state_root).
Local Abbreviation make_handle := (function_body guestFn_mpt_from_witness).
Import Qa1F QciW Qaii.
Import QIk.
Theorem returning_replay_constructor_separated {F}(start en caller last:state 64 F)
site args body ls rt ret ws hp lo hi lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->replay_registry_call_frames en ws hi ->
reached replay en site caller ->lower<=clock caller ->
calls_here site(strlit "mpt_from_witness")args ->
QJ.entry_call caller(strlit "mpt_from_witness")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
exists h out root live kinds,ret=ValWord h /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
witness_path_graph_at last h(heap_next h(n2w 16))out root(n2w 1)live kinds /\separated_graph_paths last(w2n h)live kinds.
Proof.
intros Map Base Standalone Saved Visit Floor Room Heap Limit Fit Hi Ws Layout Frames At Low Here Enter Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Men.
pose proof Layout as Info;destruct Info as(Sp & _ & _ & _ & HashRoom & db & arr & count & Cell & Extent & Protected).
destruct(state_root_replay_entry_operands en caller site args body ls rt hp ws db
Men Heap Limit Ws Cell Fit At Here Enter)as(-> & Entered & DB & Sec & hash & Hash).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Caller.
destruct(Qa1F.reached_witness_constructor_arenas start caller site args lower Map Base Standalone Saved Caller Low Here)
as(top & fp & sp & Pointers & Arena).
assert(Alloc:allocated_through(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
destruct(replay_registry_at_constructor en caller ws hi site args(proj1 Men)Alloc Frames At Here)
as(Live & Keep).
destruct Live as(actual & H & Range).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord actual))in H.
rewrite(proj1 Pointers)in H;injection H as <-.
set(z:=set_locals ls(dec_clock caller))in *.
assert(Live:allocated_through(w2n ws)(globals z))by(exists top;exact(conj(proj1 Pointers)Range)).
pose proof(path_mapped _ _ _ _ Men At)as Mc.
assert(Domain:memaddrs z=memaddrs en)by exact(eq_trans(proj2 Mc)(eq_sym(proj2 Men))).
assert(Endian:be z=be en)by exact(reached_byte_order _ _ _ _ At).
refine(registered_witness_handle_separated start en z last ws lo hi hash (n2w 1) ret Map Base
(reached_trans _ _ _ _ _ _ Visit Entered) Sec Floor Room Layout Hi _ Hash (ex_intro _ top(ex_intro _ fp(ex_intro _ sp(conj Pointers Arena)))) Live Domain Endian Keep Run).
intros key Eq;rewrite Cell in Eq;injection Eq as <-;exact DB.
Qed.
End QbUY.

Module QbBU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa8f QaDL QaWt Q15 Qdb QdR QaSF QapZ Qa0r QaQF QaHb QbUY QqA QajU QbN Qai Qap Qad Qae Qaii QakJ QtF QJ Qaf Qa9 QQ QG Qaa Qan QN QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).

Local Definition constructor_mark(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Local Example account_region:inside_mark constructor_mark account_mutation replay=true /\List.filter constructor_mark(subs replay)=[account_constructor].
Proof. vm_compute;split;reflexivity. Qed.

Theorem initialized_account_tail {F}(start en caller:state 64 F) ws entryhp lo hi p:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->replay_registry_call_frames en ws hi ->
lreach replay en p caller ->account_mutation p=true ->
exists s h out,lreach replay en account_tail s /\ lreach account_tail s p caller /\
has_word s(strlit "state_mpt")h /\account_loop_graph s h out(n2w 1).
Proof.
intros M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At Target.
destruct(lexical_enclosing_site constructor_mark account_mutation replay en caller p (proj1 account_region)At Target)
as(q & st & Mark & Make & Path).
assert(Seen:List.In q(List.filter constructor_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Make)|exact Mark]).
rewrite(proj2 account_region)in Seen;destruct Seen as[<-|[]].
destruct(lreach_first _ _ _ _ Path)as[(Eq & _)|(next & u & Edge & Route)];[subst p;discriminate Target|].
pose proof(lrs _ _ _ _ _ _ Make Edge)as Bound.
let args:=eval vm_compute in (match account_constructor with DecCall _ _ _ a _=>a|_=>[]end)in
change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail) st next u)in Edge;
inversion Edge;subst;
match goal with Enter:QJ.entry_call st _ _ ?body ?ls ?rt, Run:evaluate(_,_)=(Some(panSem.Return ?val),?z) |- _=>
destruct(returning_replay_constructor_separated start en st z account_constructor args body ls rt val ws entryhp lo hi 0
M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames (lreach_reached _ _ _ _ Make)(N.le_0_l _)
(conj eq_refl eq_refl)Enter Run)as(h & out & root & live & kinds & -> & _ & Graph & Paths)
end.
do 3 eexists;split;[exact Bound|split;[exact Route|]].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
exists(heap_next h(n2w 16)),root,live,kinds;split;[exact Graph|].
pose proof Graph as(_ & _ & Room & _ & _ & _ & _ & _ & _ & _ & _ & _ & Above).
apply protect_decoded_region;[lia|exact Paths|exact Above].
Qed.
End QbBU.

Module QbF3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaSF QapZ Qa0r QaQF QaHb QbUY QqA QajU QbN Qai Qap Qad Qae Qaii QakJ QtF QJ Qaf Qa9 QQ QG Qaa Qan QN QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).

Theorem initialized_storage_pass {F}(start en caller:state 64 F) ws entryhp lo hi p:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->replay_registry_call_frames en ws hi ->
lreach replay en p caller ->storage_replay_target p=true ->
exists s h out buf,lreach replay en storage_pass_loop s /\lreach storage_pass_loop s p caller /\
has_word s(strlit "mpt")h /\has_word s(strlit "vbuf")buf /\w2n buf+96<dimword 64 /\w2n h+16<=w2n buf /\
storage_loop_graph s h out(n2w 1)buf.
Proof.
intros M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At Target.
destruct(storage_pass_origin en caller p At Target)as(st & body & ls & rt & val & z & Make & Enter & Run & a & als & art & ptr & t & BufAt & Alloc & Returns & Visit & Tail).
destruct(returning_replay_constructor_separated start en st z storage_handle_binding storage_constructor_args body ls rt val ws entryhp lo hi 0
M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames (lreach_reached _ _ _ _ Make)(N.le_0_l _)
(conj eq_refl eq_refl)Enter Run)as(h & out & root & live & kinds & -> & _ & Graph & Paths).
set(u:=set_var(strlit "mpt")(ValWord h)(set_locals(locals st)z))in *.
destruct(reached_storage_buffer_region start en u t _ a als art ptr M B Outer BufAt Alloc Returns)as(hp & Ptr & After).
pose proof(proj1 Graph)as Hp;change(heap_ptr_at u(heap_next h(n2w 16)))in Hp;change(heap_ptr_at u hp)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
set(buf:=heap_next h(n2w 16))in *.
pose proof Graph as(_ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & Above).
assert(Hm:has_word u(strlit "mpt")h)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(protect_decoded_region u buf h (key_workspace_end out)(w2n buf+96)live kinds ltac:(lia) Paths Above)as Zone.
destruct(After h out root(n2w 1)live kinds Graph Hm _ Zone)as(H & V & Cap & New & Grown & End & Clear).
exists (set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")ptr(set_locals(locals u)t))),h,out,buf;split;[exact Visit|split;[exact Tail|]].
split;[unfold has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact H|].
split;[unfold has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact V|].
split;[exact Cap|split;[exact Bound|]];exists (heap_next buf(n2w 96)),root,live,kinds;exact(conj Grown(conj New(conj End Clear))).
Qed.
End QbF3.

Module QcMV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdv QT QU Qcj Qaf Qan QJ QN Qa9.

Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_setter_key key (p:prog 64):bool:=
match p with
| panLang.Call _ f [Var Local name;_;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(name=key)
| _=>false
end.

Local Definition witness_constructor_name f sh:bool:=
match sh with One=>bool_decide(f=strlit "mpt_from_witness")|_=>false end.




Local Fixpoint constructor_binding_check key live(p:prog 64):bool:=
(negb(replay_setter_key key p) ||live) &&
match p with
| Seq a b|If _ a b=>constructor_binding_check key live a &&constructor_binding_check key live b
| While _ b|Dec _ _ _ b=>constructor_binding_check key live b
| DecCall bound sh f _ b=>
if bool_decide(bound=key)
then let owner:=witness_constructor_name f sh in
(negb owner ||(keeps_local key b &&nobind key b)) &&constructor_binding_check key owner b
else constructor_binding_check key live b
| panLang.Call(Some(_,Some(_,(_,handler)))) _ _=>constructor_binding_check key live handler
| _=>true
end.




Local Opaque evaluate guest_table.
End QcMV.

Module QdcC.
Import Base Classical.
Import finite_map alist.
Import extra.
Import panLang.
Import panSem.
Import Ast.
Import Qay QN QT QJ Qaf Qao.

Definition scoped_entry_ok mark allow anchor (d:funname*(list(varname*shape)*(prog 64*shape))) :=
bool_decide(fst d=anchor) || excluded_entry mark allow d.

Section ScopedSites.
Variable mark : prog 64->bool.
Variable allow : funname->bool.
Variable anchor : funname.
Variable params : list(varname*shape).
Variable scope_body : prog 64.
Variable returns : shape.
Hypothesis Decl : FLOOKUP guest_table anchor=Some(params,(scope_body,returns)).
Hypothesis Checked : forallb(scoped_entry_ok mark allow anchor)(functions guestAst)=true.

Local Lemma scoped_table_entry fs f ps b sh:
FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->
forallb(scoped_entry_ok mark allow anchor)fs=true ->
f<>anchor ->allow f=true ->excludes_site mark allow b=true.
Proof.
intros Lookup Table Other Allowed.
rewrite FLOOKUP_FUPDATE_LIST in Lookup.
destruct(ALOOKUP _ _)as[v|]eqn:Find;[|discriminate Lookup].
injection Lookup as ->.
apply ALOOKUP_In in Find;apply List.in_rev in Find.
pose proof(proj1(forallb_forall _ _)Table _ Find)as Pass.
unfold scoped_entry_ok,excluded_entry in Pass;cbn[fst snd]in Pass.
rewrite Allowed in Pass;destruct(bool_decide _)eqn:Same.
- apply bool_decide_spec in Same;contradiction.
- exact Pass.
Qed.

Local Opaque guestAst.
Local Transparent guest_table.

Local Lemma call_enters_scope {F}(s:state 64 F) f args b ls sh:
code s=guest_table ->entry_call s f args b ls sh ->allow f=true ->
excludes_site mark allow b=true \/b=scope_body.
Proof.
intros Code (vs & Args & Lookup & Time) Allowed.
destruct(decide(f=anchor))as[->|Other].
- right;exact(mapped_body _ _ _ _ _ _ _ _ _ Code Decl Lookup).
- left;unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[ps [p rt]]|]eqn:Found;[|discriminate Lookup].
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
unfold guest_table in Found.
exact(scoped_table_entry (functions guestAst) f ps p rt Found Checked Other Allowed).
Qed.

Local Lemma scope_step {F} p(s:state 64 F)q u:
code s=guest_table ->child_run p s q u ->excludes_site mark allow p=true ->
excludes_site mark allow q=true \/q=scope_body.
Proof.
intros Code Next;destruct Next;cbn[excludes_site];intros Pass;
try solve[left;exact Pass];apply andb_true_iff in Pass as[_ Pass];try solve[left;exact Pass].
- apply andb_true_iff in Pass;tauto.
- apply andb_true_iff in Pass;tauto.
- apply andb_true_iff in Pass;destruct(negb _);tauto.
- apply(call_enters_scope _ _ _ _ _ _ Code H).
destruct kind as[[dst [[tag [key handler]]|]]|];try exact Pass;apply andb_true_iff in Pass;tauto.
- apply(call_enters_scope _ _ _ _ _ _ Code H);apply andb_true_iff in Pass;tauto.
- apply andb_true_iff in Pass;tauto.
- apply andb_true_iff in Pass;tauto.
Qed.

Theorem marked_site_in_scope {F} root(start s:state 64 F)p:
code start=guest_table ->excludes_site mark allow root=true ->
mark p=true ->reached root start p s ->
exists en,reached root start scope_body en /\reached scope_body en p s.
Proof.
intros Code Root Mark Visit.
assert(Outside:forall q u,reached root start q u ->
excludes_site mark allow q=true \/exists en,reached root start scope_body en /\reached scope_body en q u).
{ intros q u Trace;induction Trace;[now left|].
destruct IHTrace as[Safe|(en & At & Within)].
- destruct(scope_step _ _ _ _ (path_code _ _ Code _ _ Trace)H Safe)as[Pass| ->].
+ now left.
+ right;exists u;split;[eapply reached_child;eassumption|apply reached_root].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(Outside _ _ Visit)as[Pass|Within];[|exact Within].
destruct p;cbn[excludes_site]in Pass;rewrite Mark in Pass;discriminate Pass.
Qed.
End ScopedSites.
End QdcC.

Module QdcD.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdcC QVl Qay QaV QJ Qaf QN QT QG Qms Qan.

Definition replay_setter_site p:=calls_named(strlit "mpt_set")p && witness_set_call p.
Definition replay_constructor_site (p:prog 64):=
match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_from_witness")
| _=>false
end.
Local Definition replay_site p:=replay_setter_site p || replay_constructor_site p.
Local Definition replay_scope:=function_body guestFn_compute_state_root.
Local Definition allow_all(_:funname):=true.

Local Example replay_setter_origins:
forallb(scoped_entry_ok replay_site allow_all(strlit "compute_state_root"))(functions guestAst)=true /\
excludes_site replay_site allow_all QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example replay_scope_decl:
FLOOKUP guest_table(strlit "compute_state_root")=Some([(strlit "out",One)],(replay_scope,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem witness_setters_in_state_root {F}(start s:state 64 F) kind k a b c d:
code start=guest_table ->k=strlit "state_mpt" \/ k=strlit "mpt" ->
reached QG.entry_call start(panLang.Call kind(strlit "mpt_set")[Var Local k;a;b;c;d])s ->
exists en,reached QG.entry_call start(function_body guestFn_compute_state_root)en /\
reached (function_body guestFn_compute_state_root)en(panLang.Call kind(strlit "mpt_set")[Var Local k;a;b;c;d])s.
Proof.
intros Code [->| ->] Site.
all:eapply(marked_site_in_scope _ _ _ _ _ _ replay_scope_decl (proj1 replay_setter_origins));
[exact Code|exact(proj2 replay_setter_origins)|reflexivity|exact Site].
Qed.
End QdcD.

Module Qa98.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qay Qaf Qan QJ QN QVl Qa9 QG QdcD.

Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Definition no_site(_:prog 64):=false.
Local Definition replay_callee f:=
negb(List.existsb(fun g=>bool_decide(f=g))(List.map strlit
["compute_state_root";"execute_block";"run_attempt";"attempt_l1";"attempt_l2";
"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"verify_stateless_new_payload";"main"])).

Local Example replay_setter_local_calls:
forallb(excluded_entry no_site replay_callee)(functions guestAst)=true /\
forallb(excluded_entry replay_setter_site replay_callee)(functions guestAst)=true /\
excludes_site no_site replay_callee replay_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table replay_callee.

Local Lemma replay_setters_stay_lexical {F}(en site:state 64 F)p:
code en=guest_table ->reached replay_body en p site ->replay_setter_site p=true ->
lreach replay_body en p site.
Proof.
intros Code Visit Mark.
destruct(activation_split _ _ _ _ Visit)
as[Direct|(q & caller & f & args & body & ls & rt & At & Here & Enter & Path)];[exact Direct|].
destruct replay_setter_local_calls as(Closed & NoSetter & Base).
assert(Q:excludes_site no_site replay_callee q=true).
{ clear Here Enter Path Mark NoSetter Visit.
induction At as[|a x b y Prefix IH Edge];[exact Base|].
exact(exclusion_step no_site replay_callee Closed _ _ _ _ (path_code _ _ Code _ _ Prefix) Edge IH). }
assert(Allowed:replay_callee f=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[<- _].
- lazymatch goal with o:option _ |- _=>destruct o as[[dst caught]|] end.
+ destruct caught as[[tag [key handler]]|].
* cbn[excludes_site no_site negb]in Q.
repeat rewrite andb_true_iff in Q.
tauto.
* cbn[excludes_site no_site negb]in Q;exact Q.
+ cbn[excludes_site no_site negb]in Q;exact Q.
- cbn[excludes_site no_site negb]in Q.
apply andb_true_iff in Q as[_ Tail].
exact(proj1(proj1(andb_true_iff _ _)Tail)). }
pose proof(path_code _ _ Code _ _ At)as CallerCode.
pose proof(excluded_body _ _ NoSetter _ _ _ _ _ _ CallerCode Enter Allowed)as Body.
assert(InnerCode:code(set_locals ls(dec_clock caller))=guest_table)by exact CallerCode.
pose proof(excluded_reach _ _ NoSetter _ _ _ _ InnerCode Body(lreach_reached _ _ _ _ Path))as NoMark.
congruence.
Qed.

Theorem reached_witness_setter_activation {F}(start caller:state 64 F)kind key a b c d:
code start=guest_table ->key=strlit "state_mpt" \/key=strlit "mpt" ->
let site:=panLang.Call kind(strlit "mpt_set")[Var Local key;a;b;c;d]in
reached QG.entry_call start site caller ->
exists en,reached QG.entry_call start replay_body en /\lreach replay_body en site caller.
Proof.
intros Code Key site At.
destruct(witness_setters_in_state_root start caller kind key a b c d Code Key At)as(en & Scope & Visit).
exists en;split;[exact Scope|].
apply(replay_setters_stay_lexical en caller site (path_code _ _ Code _ _ Scope) Visit).
destruct Key as[->| ->];reflexivity.
Qed.
End Qa98.

Module QcMW.
Import Base.
Import panLang.
Import panSem panProps.
Import Qmf QeX QJ Qaf Qag QQ Qaa QHL QN Qa9 Qkj Qan Qab.
Section Heap.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis locality:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Variable callee:funname->bool.


End Heap.
End QcMW.

Module Qa8g.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QqA Qbhc QaFt QG QJ Qaf QT QN QU QQ QcJ Qap Qax Qae Qad QaN Qab.

Open Scope N_scope.

Import QbUX Qbmh QbUW Qaii QtF QarZ Qln QHf QIk Qa0q Qawe Qs4.
Import alignment.
Import Qu6 Qma Qat Qats QaG QZ Qaf QaDJ.
Import QOK QQr Qh9 QQ4 Qak.
Import Qud QvE Qag QCt.


Lemma witness_paths_publish_handle {F}(s:state 64 F)h:witness_path_graph s h ->published_handle_at s h.
Proof.
intros(hp & out & root & sec & live & kinds & Hp & Hash & Size & Work & Above & _ & Blocks & _ &
((Graph & _) & _) & Handle & Child & _).
exists hp,root,sec,live,out;exact(conj Hp(conj Hash(conj Size(conj Work(conj Above(conj Handle
(conj(separated_graph_closed _ _ _ _ Blocks Graph)Child))))))).
Qed.
End Qa8g.

Module Qa6O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QCt QQ Qab Qai Qag Qaf Qan QJ QeX Qmf QqA Qa1F QcMV QajU QbN QN QVl Qa9 QG Qad Qae Qa98.

Open Scope N_scope.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Opaque evaluate guest_table.

Import QbUY QcMW Qa8g Qaii Qap.




Definition replay_path_registry {F}(start:state 64 F):Prop:=
forall en,reached QG.entry_call start replay_body en ->
exists ws hp lo hi,
w2n sponge_frontier<=lo /\w2n sponge_frontier+16<=w2n ws /\heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\w2n ws+8<=w2n hp /\hi<=w2n ws /\
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\
registered_witness_layout start en ws lo hi /\replay_registry_call_frames en ws hi.
End Qa6O.

Module QciX.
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
Import QT QU QaI QaT QN QbQ Qa8 QoD Qng QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfi Qat QgO Qax Qae Qcs QaCA Qha QcP QQ Qeh.
Import QiY Qjj QcKB QUC Qh9 QvE QQ4 Qud.
Import QctP QaY6 QakJ Qats Qarb Qs4 QIk Qbmh QHf QOK QQr QaG QacM Qad.
Import alignment.
 
Lemma followed_nibble_frame {F} dst src len tail(s t:state 64 F) v out ptr n:
code s=guest_table ->eval s dst=Some(ValWord out) ->eval s src=Some(ValWord ptr) ->eval s len=Some(ValWord(n2w n)) ->
n+32<dimword 64 ->w2n out+n<=dimword 64 ->w2n ptr+n<=dimword 64 ->(w2n out+n<=w2n ptr \/w2n ptr+n<=w2n out) ->
evaluate(Seq(copy_call dst src len)tail,s)=(Some(panSem.Return v),t) ->
exists u,locals u=locals s /\globals u=globals s /\code u=guest_table /\unchanged_around_bytes s u(w2n out)n /\
copy_prefix s u out ptr n /\memaddrs u=memaddrs s /\be u=be s /\evaluate(tail,u)=(Some(panSem.Return v),t).
Proof.
intros C D S N Fit DR SR Sep E;destruct(seq_return_after _ _ _ _ _ ltac:(intros a b w R;exact(falls_through_sound(copy_call dst src len)eq_refl _ _ _ R)) E)as(u & Copy & Run).
destruct(copy_call_range s u dst src len out n C D N Fit DR Copy)as(L & Keep).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Dm & _ & Be & _).
exists u;split;[exact L|split;[exact(Qha.globals_check_sound _ copy_globals_env(copy_call dst src len)eq_refl s u _ C Copy)|]].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy) C)|split;[exact Keep|split;[|split;[exact Dm|split;[exact Be|exact Run]]]]].
exact(copy_call_contents s u dst src len out ptr n C D S N Fit DR SR Sep Copy).
Qed.
 
Theorem heap_concat {F}(s t:state 64 F) hp a b al bl v:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "al")(n2w al) ->has_word s(strlit "bl")(n2w bl) ->
(al=0 \/w2n a+al<=w2n hp) ->(bl=0 \/w2n b+bl<=w2n hp) ->
nibble_prefix s a al ->nibble_prefix s b bl ->al+bl+32<dimword 64 ->
evaluate(function_body guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->
let next:=heap_next hp(n2w(al+bl)) in
v=ValWord hp /\globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\w2n hp+al+bl<=w2n next /\w2n next<=w2n heap_limit /\
unchanged_around_bytes s t(w2n hp)(al+bl) /\memaddrs t=memaddrs s /\be t=be s /\nibble_slice t hp(n2w(al+bl))(w2n next).
Proof.
intros C P Lim A B Al0 Bl0 Left Right NA NB Fit E next.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & ptr & allocated & last & Args & L & Run & Copies & ->).
change(extra.OPT_MMAP (eval s) [add_locals "al" "bl"]=Some args) in Args.
cbn [extra.OPT_MMAP] in Args;rewrite(add_locals_eval _ _ _ _ _ Al0 Bl0),word_add_n2w in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en allocated(n2w(al+bl))ptr C eq_refl Run)as(p & Ptr & Grow & Top & -> & Mem & G) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite P in Ptr;injection Ptr as <-.
pose proof(Grow Lim)as Room;rewrite w2n_n2w,N.mod_small in Room by lia.
set(entry:=set_var (strlit "out") (ValWord hp) (set_locals (locals s) allocated)) in *.
assert(H:has_word entry (strlit "out") hp /\ has_word entry (strlit "al") (n2w al) /\ has_word entry (strlit "bl") (n2w bl) /\
has_word entry(strlit "a")a /\has_word entry(strlit "b")b)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct H as (HP & Al & Bl & Aptr & Bptr).
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C).
pose proof(w2n_lt (heap_next hp (n2w(al+bl)))) as Max.
assert(SeparatedRanges:forall(ptr:word 64)(n:N)(base:word 64),w2n hp<=w2n base ->(n=0 \/w2n ptr+n<=w2n hp) ->
w2n ptr+n<=dimword 64 /\(w2n base+n<=w2n ptr \/w2n ptr+n<=w2n base)).
{ intros ptr n base OrderBase [->|Earlier];pose proof(w2n_lt ptr);pose proof(w2n_lt hp);split;lia. }
destruct(SeparatedRanges a al hp(N.le_refl _)Left)as(Ra & Sa).
destruct(followed_nibble_frame(named "out")(named "a")(named "al")_ entry last v hp a al Ce HP Aptr Al ltac:(lia) ltac:(lia) Ra Sa Copies)
as(mid & L1 & G1 & C1 & Keep1 & First & D1 & B1 & Tail).
assert(Hm:has_word mid(strlit "out")hp /\has_word mid(strlit "al")(n2w al) /\has_word mid(strlit "bl")(n2w bl) /\has_word mid(strlit "b")b)by(unfold has_word;rewrite L1;auto).
destruct Hm as(Hp1 & Al1 & Bl1 & Bp).
assert(Base:w2n(hp+n2w al)%w=w2n hp+al)by(apply frame_slot_offset;lia).
destruct(SeparatedRanges b bl (hp+n2w al)%w ltac:(lia) Right)as(Rb & Sb).
destruct(followed_nibble_frame(add_locals "out" "al")(named "b")(named "bl")_ mid last v _ b bl C1 (add_locals_eval _ _ _ _ _ Hp1 Al1) Bp Bl1 ltac:(lia) ltac:(lia) Rb Sb Tail)
as(done0 & L2 & G2 & C2 & Keep2 & Second & D2 & B2 & Ret).
assert(Hd:has_word done0(strlit "out")hp)by(unfold has_word;rewrite L2;exact Hp1).
destruct(returned_cached_local done0 last(strlit "out")hp v Hd Ret)as(-> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
assert(Carry:forall ptr n,nibble_prefix s ptr n ->nibble_prefix entry ptr n).
{ unfold entry,nibble_prefix,small_byte_at,loaded_byte;cbn[set_var set_locals memory memaddrs be];rewrite Mem,Dom,End;auto. }
split;[reflexivity|split;[|split;[unfold next;lia|split;[unfold next;exact Top|split]]]].
- change(globals done0=globals s |+ (strlit "heap_ptr",ValWord next));rewrite G2,G1;unfold entry;cbn[set_var set_locals globals];rewrite G;reflexivity.
- intros addr Range;change(memory done0 addr=memory s addr).
rewrite Keep2 by(rewrite Base;destruct Range;[left|right];lia).
rewrite Keep1 by(destruct Range;[left|right];lia).
change(memory allocated addr=memory s addr);rewrite Mem;reflexivity.
- split;[change(memaddrs done0=memaddrs s);rewrite D2,D1;unfold entry;cbn[set_var set_locals memaddrs];rewrite Dom;reflexivity|].
split;[change(be done0=be s);rewrite B2,B1;unfold entry;cbn[set_var set_locals be];rewrite End;reflexivity|].
unfold nibble_slice;rewrite w2n_n2w,N.mod_small by lia;split;[unfold next;lia|].
exact(concatenated_nibble_copies entry mid done0 hp a b al bl ltac:(lia)Right(Carry _ _ NA)(Carry _ _ NB)First Second).
Qed.
Lemma slice_prefix {F}(s:state 64 F) key(al:N) floor:al<dimword 64 ->
(n2w al=@n2w 64 0 \/nibble_slice s key(n2w al)floor) ->(al=0 \/w2n key+al<=floor) /\nibble_prefix s key al.
Proof.
intros Lt[Z|(Fit & Pre)].
- apply(f_equal w2n)in Z;rewrite !w2n_n2w,!N.mod_small in Z by(change(dimword 64)with 18446744073709551616 in *;lia);subst al.
split;[now left|intros j J;lia].
- rewrite w2n_n2w,N.mod_small in Fit,Pre by exact Lt;split;[now right|exact Pre].
Qed.
 
Theorem witness_concat {F}(s t:state 64 F) h hp out sec live kinds lo a b al bl v:
code s=guest_table ->w2n hp<=w2n heap_limit ->aligned 3 hp ->path_fresh_floor lo<=w2n hp ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->
witness_key_slice s(w2n hp)lo live kinds a(n2w al) ->witness_key_slice s(w2n hp)lo live kinds b(n2w bl) ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "al")(n2w al) ->has_word s(strlit "bl")(n2w bl) ->
al+bl+32<dimword 64 ->
evaluate(function_body guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->
let next:=heap_next hp(n2w(al+bl)) in
v=ValWord hp /\witness_pool_at t h next out sec live kinds /\witness_paths t(w2n next)lo live kinds /\
witness_key_slice t(w2n next)lo live kinds hp(n2w(al+bl)) /\w2n hp+al+bl<=w2n next /\
(forall a0,w2n a0+8<=w2n hp ->memory t a0=memory s a0) /\memaddrs t=memaddrs s /\be t=be s /\
(forall k l,witness_key_slice s(w2n hp)lo live kinds k l ->witness_key_slice t(w2n next)lo live kinds k l) /\
(forall a0,w2n next<=w2n a0 ->memory t a0=memory s a0) /\w2n next<=w2n heap_limit.
Proof.
intros C Lim Al Lo Pool Paths Ka Kb A B AL BL Fit E next.
pose proof Pool as(P & O & R & K & Kn & Ap & Blocks & Fl & Mem & Sec).
pose proof(w2n_lt hp)as HpL.
destruct(slice_prefix s a al(w2n hp)ltac:(lia)(proj1 Ka))as(Left & NA).
destruct(slice_prefix s b bl(w2n hp)ltac:(lia)(proj1 Kb))as(Right & NB).
destruct(heap_concat s t hp a b al bl v C P Lim A B AL BL Left Right NA NB Fit E)as(-> & G & Room & Top & Keep & D & Be & Sl).
fold next in G,Room,Top,Sl.
assert(Old:forall a0,w2n a0+8<=w2n hp ->memory t a0=memory s a0)by(intros a0 A0;apply Keep;now left).
assert(Blk:trie_blocks(w2n next)live kinds).
{ destruct Blocks as(Bf & Bd);split;[intros n I;specialize(Bf n I);lia|exact Bd]. }
assert(HA8:w2n hp mod 8=0)by(pose proof Al as X;apply aligned_w2n in X;exact X).
assert(FitH:w2n hp+w2n(@n2w 64(al+bl))<dimword 64)by(rewrite w2n_n2w,N.mod_small by lia;pose proof(w2n_lt next);lia).
assert(NewSlice:witness_key_slice t(w2n next)lo live kinds hp(n2w(al+bl))).
{ split;[right;exact Sl|split].
- intros x Cx(n & In & Lw & Up);pose proof(proj1 Blocks n In).
pose proof(nibble_cells_floor hp(n2w(al+bl))(w2n hp)x HA8(N.le_refl _)FitH Cx);lia.
- intros x Cx;apply path_allowed_fresh;pose proof(nibble_cells_floor hp(n2w(al+bl))(w2n hp)x HA8(N.le_refl _)FitH Cx);lia. }
split;[reflexivity|split;[|split;[|split;[exact NewSlice|split;[exact Room|split;[exact Old|split;[exact D|split;[exact Be|]]]]]]]].
- split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|].
split;[rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact O]|].
split;[lia|split;[exact K|split;[exact Kn|split;[exact Ap|split;[exact Blk|split;[exact Fl|split]]]]]].
+ apply(witness_memory_raise h hp next kinds live(memory t));[lia|].
apply(holds_local _(memory s)(memory t));[|exact Mem].
intros x(n & In & Lw & Up);pose proof(proj1 Blocks n In);apply Old;lia.
+ rewrite Old;[exact Sec|rewrite frame_slot_offset by lia;lia].
- apply(witness_paths_grow s t hp next lo live kinds live kinds Al ltac:(lia)Blocks D Be Old(fun n I=>or_introl I)(fun _ _=>eq_refl));
[intros n M0 NL;contradiction|exact Paths].
- split;[intros k l Sk;exact(witness_key_slice_grow s t hp next lo live kinds live kinds k l Al ltac:(lia)D Be Old(fun n I=>or_introl I)(fun _ _=>eq_refl)Sk)|].
split;[intros a0 A0;apply Keep;right;lia|exact Top].
Qed.
End QciX.

Module Qb89.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import Qab Q81 QaJ QaR Qdl Qb8 Qau.
Import Qms Qx3 Qck QbX Qb7y.
Import QJ3.
 
Definition named_alloc_site(k:string)(p:prog 64):=match p with DecCall x _ f _ _=>bool_decide(x=strlit k) &&bool_decide(f=strlit "alloc")|_=>false end.
Theorem named_alloc_site_heap {F} k (s u:state 64 F) p:
forallb(excluded_entry(named_alloc_site k)writer_family)(functions guestAst)=true ->
forallb(excluded_entry(named_alloc_site k)init_only)(functions guestAst)=true ->
mapped s ->base_addr s=n2w sourceBase ->
named_alloc_site k p=true ->reached QG.entry_call s p u ->heap_in_range u.
Proof.
intros Wx Ix M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach(named_alloc_site k)init_only Ix first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k0 sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel(named_alloc_site k)Wx InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.
Example out_alloc_writers_exclusion:forallb(excluded_entry(named_alloc_site "out")writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example out_alloc_init_exclusion:forallb(excluded_entry(named_alloc_site "out")init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem out_alloc_site_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
named_alloc_site "out" p=true ->reached QG.entry_call s p u ->heap_in_range u.
Proof. exact(named_alloc_site_heap "out" s u p out_alloc_writers_exclusion out_alloc_init_exclusion). Qed.
Example nib_alloc_writers_exclusion:forallb(excluded_entry(named_alloc_site "nib")writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example nib_alloc_init_exclusion:forallb(excluded_entry(named_alloc_site "nib")init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nib_alloc_site_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
named_alloc_site "nib" p=true ->reached QG.entry_call s p u ->heap_in_range u.
Proof. exact(named_alloc_site_heap "nib" s u p nib_alloc_writers_exclusion nib_alloc_init_exclusion). Qed.
End Qb89.

Module QciY.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD QAw Qom QaM4 QsH QIk QOK Qanf.
Import Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qes Q4a Q53 QcL QaQu Qa6 Qbfk QaWs Qu6 Qad.
Import Q5h QUk Qbho Qa96 Qbmk.
Import Qab2 Qvp Q0W Qer.
Import Qbml QkM QpJ Qs4 Qatc QeB Qbje Qln Qa4d Qa6M Qats QaY6 Qbfj QakJ QeR.
Import Qbu1 Qbyg Qbjw Qbmj QbQ QhJ Quu.
Import Q5I Q3Q Ql0 Qme Qab Qarb QxY.
Import Qbyh QaiD Qff Qje Qaez QaZ QaB Qba QacM QcR Qa1E QciX Qb89 Qb88 Qnt QaC QJ3 QcB Qat QZ QaT Qyp Qcs Qau QaI QU.

Lemma guard_skip {F} g p rest(s:state 64 F) out:eval s g=Some(ValWord(n2w 0)) ->evaluate(Seq(If g p panLang.Skip)rest,s)=out ->evaluate(rest,s)=out.
Proof. intros G E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite take_false in E by exact G;rewrite(evaluate_eqn panLang.Skip)in E;exact E. Qed.
Lemma guard_skip_run {F} g p(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(If g p panLang.Skip,s)=(None,s).
Proof. intros G;rewrite take_false by exact G;rewrite evaluate_eqn;reflexivity. Qed.
Lemma guard_taken {F} g p rest(s t:state 64 F) r:eval s g=Some(ValWord(n2w 1)) ->evaluate(Seq(If g p panLang.Skip)rest,s)=(Some r,t) ->
evaluate(p,s)=(Some r,t) \/exists u,evaluate(p,s)=(None,u) /\evaluate(rest,u)=(Some r,t).
Proof.
intros G E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite take_true in E by exact G.
destruct(evaluate(p,s))as[[o|]u]eqn:P;cbv beta iota in E;[left;exact E|right;exists u;split;[reflexivity|exact E]].
Qed.
Lemma guard_return {F} g e rest(s t:state 64 F) w v:eval s g=Some(ValWord(n2w 1)) ->eval s e=Some(ValWord w) ->
evaluate(Seq(If g(panLang.Return e)panLang.Skip)rest,s)=(Some(panSem.Return v),t) ->v=ValWord w /\t=empty_locals s.
Proof.
intros G V E;destruct(guard_taken _ _ _ _ _ _ G E)as[R|(u & R & _)];[exact(encoding_return s t e w v V R)|].
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite V in R;destruct(_ <=? _)in R;discriminate R.
Qed.
Lemma mpt_guard_ret {F} g args tail(s t:state 64 F)out:code s=guest_table ->
evaluate(Seq(If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return out),t) ->
eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|tag fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;exact(conj eq_refl E).
- destruct(evaluate(panLang.Call _ _ _,s))as[[r|]last]eqn:Bad.
+ injection E as -> _;exfalso;exact(mpt_fail_cannot_finish _ _ _ _ C Bad Logic.I).
+ exfalso;exact(mpt_fail_cannot_finish _ _ _ _ C Bad Logic.I).
Qed.
Definition lc(o:N):exp 64:=panLang.Load One(Op asm.Add[lv "nc";panLang.Const(n2w o)]).
Definition ef_tail:prog 64:=Dec(strlit "cl")One(Op asm.Add[lv "sl";lc 40])
(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 2)))(panLang.Call None(strlit "node_new_ext")[lv "cat";lv "cl";lc 48])panLang.Skip)
(panLang.Call None(strlit "node_new_leaf")[lv "cat";lv "cl";lc 48;lc 56])).
Definition ef_cat:prog 64:=DecCall(strlit "cat")One(strlit "nibbles_concat")[lv "seg";lv "sl";lc 32;lc 40]ef_tail.
Definition ef_branch:prog 64:=Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 48)])(lv "nc"))(panLang.Return(lv "node")).
Definition ef_kind:prog 64:=Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))ef_branch panLang.Skip)
(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip)ef_cat).
Definition ef_body:prog 64:=Seq(If(Cmp asm.Equal(lv "nc")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)
(Dec(strlit "ck")One(lc 0)ef_kind).
Lemma ef_shape:function_body guestFn__delete_ext_finish=ef_body.
Proof. vm_compute;reflexivity. Qed.
 
Record deletion_word_frame (initial final:word_heap)(hp next:word 64) live kinds : Prop := {
deletion_above : forall a,w2n next<=w2n a ->final a=initial a;
deletion_older : forall a,w2n a+8<=w2n hp ->~live_node_cell live kinds a ->final a=initial a
}.
Arguments deletion_above {_ _ _ _ _ _} _ _ _.
Arguments deletion_older {_ _ _ _ _ _} _ _ _ _.
Coercion deletion_above : deletion_word_frame >-> Funclass.
Definition del_step {F}(s t:state 64 F)(h hp out sec:word 64) live kinds lo(hp':word 64) more ks:=
witness_pool_at t h hp' out sec more ks /\witness_paths t(w2n hp')lo more ks /\w2n hp<=w2n hp' /\
(forall n,more n ->live n \/w2n hp<=w2n n) /\(forall n,live n ->more n /\ks n=kinds n) /\
(forall k l,witness_key_slice s(w2n hp)lo live kinds k l ->witness_key_slice t(w2n hp')lo more ks k l) /\
deletion_word_frame (memory s)(memory t) hp hp' live kinds /\memaddrs t=memaddrs s /\be t=be s /\w2n hp'<=w2n heap_limit.
Definition del_grown {F}(s t:state 64 F)(h hp out sec:word 64) live kinds lo(r:word 64):=exists hp' more ks,
del_step s t h hp out sec live kinds lo hp' more ks /\live_child more r.
Lemma del_step_trans {F}(s m t:state 64 F) h hp out sec live kinds lo h1 m1 k1 h2 m2 k2:
del_step s m h hp out sec live kinds lo h1 m1 k1 ->del_step m t h h1 out sec m1 k1 lo h2 m2 k2 ->del_step s t h hp out sec live kinds lo h2 m2 k2.
Proof.
intros(_ & _ & G1 & F1 & S1 & K1 & A1 & D1 & B1 & _)(P2 & Q2 & G2 & F2 & S2 & K2 & A2 & D2 & B2 & L2).
split;[exact P2|split;[exact Q2|split;[lia|split;[|split;[|split;[|split;[|split;[congruence|split;[congruence|exact L2]]]]]]]]].
- intros n I;destruct(F2 n I)as[J|J];[destruct(F1 n J)as[X|X];[now left|right;lia]|right;lia].
- intros n I;destruct(S1 n I)as(Mn & Kn);destruct(S2 n Mn)as(Mn2 & Kn2);split;[exact Mn2|congruence].
- intros k l Sk;exact(K2 k l(K1 k l Sk)).
- constructor.
+ intros a A;rewrite (A2 a A);apply A1;lia.
+ intros a Low Clear;rewrite (deletion_older A2 a ltac:(lia));[exact(deletion_older A1 a Low Clear)|].
intros(n & I & Cell);destruct(F1 n I)as[Old|New];[apply Clear;exists n;rewrite <-(proj2(S1 n Old));auto|lia].
Qed.
Lemma pool_same_state {F}(s t:state 64 F) h hp out sec live kinds lo:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->
witness_pool_at t h hp out sec live kinds /\witness_paths t(w2n hp)lo live kinds /\
(forall k l,witness_key_slice s(w2n hp)lo live kinds k l ->witness_key_slice t(w2n hp)lo live kinds k l).
Proof.
intros Mm G D Be P Q;split;[|split].
- pose proof P as(_ & _ & _ & _ & _ & _ & _ & _ & Pm & _).
apply(witness_pool_transfer s t h hp out sec live kinds P G);[rewrite Mm;exact Pm|rewrite Mm;reflexivity].
- apply(witness_paths_writes s t(w2n hp)lo live kinds(w2n_lt hp)D Be);[intros a X;exfalso;apply X;rewrite Mm;reflexivity|intros;rewrite Mm;split;reflexivity|exact Q].
- intros k l K;apply(witness_key_slice_writes s t(w2n hp)lo live kinds k l(w2n_lt hp)D Be);[intros a X;exfalso;apply X;rewrite Mm;reflexivity|exact K].
Qed.
Lemma del_step_same {F}(s t:state 64 F) h hp out sec live kinds lo:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->w2n hp<=w2n heap_limit ->del_step s t h hp out sec live kinds lo hp live kinds.
Proof.
intros Mm G D Be P Q Lim;destruct(pool_same_state s t h hp out sec live kinds lo Mm G D Be P Q)as(P' & Q' & K').
split;[exact P'|split;[exact Q'|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact K'|split;[constructor;intros;rewrite Mm;reflexivity|split;[exact D|split;[exact Be|exact Lim]]]]]]]]].
Qed.
Lemma add_var_eval {F}(s:state 64 F) x a e v:has_word s x a ->eval s(Op asm.Add[Var Local x;e])=Some v ->
exists w,eval s e=Some(ValWord w) /\v=ValWord(a+w)%w.
Proof.
intros X E;cbn[eval extra.OPT_MMAP]in E;unfold has_word in X;rewrite X in E.
destruct(eval s e)as[[[w]| |]|];cbn in E;try discriminate E.
injection E as <-;exists w;split;[reflexivity|rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Lemma load_word_eval {F}(s:state 64 F) x n o v:has_word s x n ->
eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const(n2w o)]))=Some v ->exists w,v=ValWord w /\memory s(n+n2w o)%w=panSem.Word w.
Proof.
intros X E;pose proof(increment_eval _ _ _(n2w o)X)as A0;unfold increment in A0.
destruct(load_scalar_word s _ _ v A0 E)as(w & -> & Mw);exists w;split;[reflexivity|exact Mw].
Qed.
 
Lemma new_ext_frame {F}(start s t:state 64 F) ret:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(function_body guestFn_node_new_ext)s ->
(exists a b c,has_word s(strlit "nib")a /\has_word s(strlit "nlen")b /\has_word s(strlit "child")c) ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
exists hp,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
(forall a,w2n(heap_next hp(n2w 56))<=w2n a ->memory t a=memory s a) /\memaddrs t=memaddrs s /\be t=be s /\w2n(heap_next hp(n2w 56))<=w2n heap_limit.
Proof.
intros M B At(a & b & c & A & Bb & Cc) E;destruct(node_alloc_site_heap start s(function_body guestFn_node_new_ext)M B eq_refl At)as(hp & Ptr & HBase & HLim & HAl).
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s) by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(extension_fresh s t hp ret C Ptr HLim Sc E)as(_ & Room & TopN & _ & Outside).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Be & _).
exists hp;split;[exact Ptr|split;[exact HAl|split;[exact HLim|split;[intros x X;apply Outside;right;lia|split;[exact D|split;[exact Be|exact TopN]]]]]].
Qed.
Lemma new_leaf_frame {F}(start s t:state 64 F) ret:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(function_body guestFn_node_new_leaf)s ->
(exists a b c d,has_word s(strlit "nib")a /\has_word s(strlit "nlen")b /\has_word s(strlit "vptr")c /\has_word s(strlit "vlen")d) ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
exists hp,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
(forall a,w2n(heap_next hp(n2w 64))<=w2n a ->memory t a=memory s a) /\memaddrs t=memaddrs s /\be t=be s /\w2n(heap_next hp(n2w 64))<=w2n heap_limit.
Proof.
intros M B At(a & b & c & d & A & Bb & Cc & Dd) E;destruct(node_alloc_site_heap start s(function_body guestFn_node_new_leaf)M B eq_refl At)as(hp & Ptr & HBase & HLim & HAl).
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s) by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(leaf_fresh s t hp ret C Ptr HLim Sc E)as(_ & Room & TopN & _ & Outside).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Be & _).
exists hp;split;[exact Ptr|split;[exact HAl|split;[exact HLim|split;[intros x X;apply Outside;right;lia|split;[exact D|split;[exact Be|exact TopN]]]]]].
Qed.
 
Theorem witness_ef_tail {F}(start s t:state 64 F) h hp out sec live kinds lo cat sl nc l ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ef_tail s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->
live nc ->path_block(kinds nc) ->witness_key_slice s(w2n hp)lo live kinds cat(sl+l)%w ->memory s(nc+n2w 40)%w=panSem.Word l ->
has_word s(strlit "cat")cat ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")nc ->has_word s(strlit "ck")(trie_block_tag(kinds nc)) ->
evaluate(ef_tail,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\del_grown s t h hp out sec live kinds lo r /\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Inc Pb Ks L40 Ct Sl Nc Ck Run.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
pose proof(w2n_lt hp)as HpL.
unfold ef_tail in Run,At.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vc & u & Ec & Body & ->).
destruct(add_var_eval s _ _ _ vc Sl Ec)as(w40 & E40 & ->).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ec eq_refl))as At1.
destruct(load_word_eval s(strlit "nc")nc 40(ValWord w40)Nc E40)as(w & Ew & M40);injection Ew as <-;rewrite L40 in M40;injection M40 as <-.
set(s1:=set_var(strlit "cl")(ValWord(sl+l)%w)s)in *.
assert(W1:forall k0 w0,k0<>strlit "cl" ->has_word s k0 w0 ->has_word s1 k0 w0)by(intros k0 w0 X W;unfold s1;apply bind_other;[congruence|exact W]).
assert(Cl1:has_word s1(strlit "cl")(sl+l)%w)by apply bind_same.
assert(Ct1:has_word s1(strlit "cat")cat)by(apply W1;[discriminate|exact Ct]).
assert(Nc1:has_word s1(strlit "nc")nc)by(apply W1;[discriminate|exact Nc]).
assert(Ck1:has_word s1(strlit "ck")(trie_block_tag(kinds nc)))by(apply W1;[discriminate|exact Ck]).
assert(G2:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(trie_block_tag(kinds nc)=n2w 2) then n2w 1 else n2w 0)))
by(pose proof Ck1 as X;unfold has_word in X;cbn[eval lv];rewrite X;reflexivity).
destruct Mem as((Graph & _) & _).
destruct(Graph nc Inc)as(_ & Ed).
destruct(evaluate_invariants _ _ _ _ Body)as(Du & _ & Bu & _).
 
assert(Finish:forall(z:state 64 F) size k,w2n hp+size<=w2n(heap_next hp(n2w size)) ->
memory u=memory z ->globals u=globals z ->memaddrs z=memaddrs s ->be z=be s ->
(forall a,w2n a<w2n hp ->memory z a=memory s a) ->(forall a,w2n(heap_next hp(n2w size))<=w2n a ->memory z a=memory s a) ->
aligned 3 hp ->trie_block_bytes k<=size ->w2n(heap_next hp(n2w size))<=w2n heap_limit ->
witness_pool_at z h(heap_next hp(n2w size))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp k) ->
witness_paths z(w2n(heap_next hp(n2w size)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp k) ->
del_grown s(set_locals(res_var(locals u)(strlit "cl",FLOOKUP(locals s)(strlit "cl")))u)h hp out sec live kinds lo hp).
{ intros z size k Room Mu Gu Dz Bz Below Above Al Kb TopN P2 Q2.
assert(Same:forall n,live n ->(live n \/n=hp) /\extended_kind kinds hp k n=kinds n).
{ intros n I;split;[now left|unfold extended_kind;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]]. }
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
destruct(pool_same_state z u h _ out sec _ _ lo Mu Gu ltac:(rewrite Du,Dz;reflexivity)ltac:(rewrite Bu,Bz;reflexivity)P2 Q2)as(P3 & Q3 & K3).
exists(heap_next hp(n2w size)),(fun x=>live x \/x=hp),(extended_kind kinds hp k).
split;[|right;right;reflexivity].
split;[exact P3|split;[exact Q3|split;[lia|split;[exact Fresh|split;[exact Same|split;[|split;[|split;[exact Du|split;[exact Bu|exact TopN]]]]]]]]].
- intros k0 l0 S0;apply K3.
exact(witness_key_slice_grow s z hp(heap_next hp(n2w size))lo live kinds _ _ k0 l0 Al ltac:(lia)Dz Bz
ltac:(intros a A;apply Below;lia)Fresh(fun n I=>proj2(Same n I))S0).
- constructor.
+ intros a A;change(memory u a=memory s a);rewrite Mu;exact(Above a A).
+ intros a A _;change(memory u a=memory s a);rewrite Mu;apply Below;lia. }
destruct Pb as[Kl|Ke].
-  
assert(G0:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))by(rewrite G2,Kl;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ s1 _ G0 Body)as Tc.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _(guard_skip_run _ _ s1 G0)))as At2.
destruct(returned_tail_frame _ _ _ _ _ Tc)as(pc & ls & rt & z & Enter & Make & Mu & Gu).
pose proof(reached_child _ _ _ _ _ _ At2(called_run _ _ _ _ _ _ rt Enter))as AtC.
destruct Enter as(vs & Args & Look & _).
change(extra.OPT_MMAP(eval s1)[lv "cat";lv "cl";lc 48;lc 56]=Some vs)in Args.
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Ct1,Cl1 in Args.
destruct(eval s1(lc 48))as[v48|]eqn:E48;[|discriminate Args].
destruct(eval s1(lc 56))as[v56|]eqn:E56;[|discriminate Args].
cbv beta iota in Args;injection Args as <-.
destruct(load_word_eval s1(strlit "nc")nc 48 v48 Nc1 E48)as(vp & -> & M48).
destruct(load_word_eval s1(strlit "nc")nc 56 v56 Nc1 E56)as(vl & -> & M56).
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(C:code s1=guest_table),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Make with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Hw:has_word callee(strlit "nib")cat /\has_word callee(strlit "nlen")(sl+l)%w /\has_word callee(strlit "vptr")vp /\has_word callee(strlit "vlen")vl).
{ unfold callee,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1 & H2 & H3 & H4).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & MemS & _).
pose proof(pool_value_setter h hp kinds live(memory s)nc 48 MemS Inc ltac:(rewrite Kl;reflexivity))as V0.
change(48+8)with 56 in V0;change(memory s1)with(memory s)in M48,M56;rewrite M48,M56 in V0;cbn[theWord]in V0.
destruct(witness_pool_new_leaf start callee z h hp out sec live kinds cat(sl+l)%w vp vl ret M B AtC Pool V0 H1 H2 H3 H4 Make)as(-> & _ & Below & P2).
pose proof(witness_new_leaf_paths start callee z h hp out sec live kinds cat(sl+l)%w vp vl _ lo M B AtC Pool V0 H1 H2 H3 H4 Paths Ks Make)as Q2.
destruct(new_leaf_frame start callee z(ValWord hp)M B AtC(ex_intro _ cat(ex_intro _ _(ex_intro _ vp(ex_intro _ vl(conj H1(conj H2(conj H3 H4))))))) Make)
as(hp0 & Ptr0 & Al0 & _ & Above & Dz & Bz & TopN).
unfold heap_ptr_at in Hp,Ptr0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr0;rewrite Hp in Ptr0;injection Ptr0 as <-.
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P2)))))))hp(or_intror eq_refl))as Fit.
unfold extended_kind in Fit;destruct(decide(hp=hp))as[_|Nh];[|contradiction];cbn[trie_block_bytes]in Fit.
exists hp;split;[reflexivity|split;[|lia]].
apply(Finish z 64 leaf_block Fit Mu Gu Dz Bz Below Above Al0 ltac:(cbn;lia)TopN P2 Q2).
-  
assert(G1:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 2)))=Some(ValWord(n2w 1)))by(rewrite G2,Ke;vm_compute;reflexivity).
destruct(guard_taken _ _ _ s1 u _ G1 Body)as[Tc|(u0 & Tn & _)];[|exfalso;exact(tail_never_normal _ _ _ _ Tn)].
pose proof(reached_child _ _ _ _ _ _ At1(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ s1 _ G1))as At2;cbn in At2.
destruct(returned_tail_frame _ _ _ _ _ Tc)as(pc & ls & rt & z & Enter & Make & Mu & Gu).
pose proof(reached_child _ _ _ _ _ _ At2(called_run _ _ _ _ _ _ rt Enter))as AtC.
destruct Enter as(vs & Args & Look & _).
change(extra.OPT_MMAP(eval s1)[lv "cat";lv "cl";lc 48]=Some vs)in Args.
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Ct1,Cl1 in Args.
destruct(eval s1(lc 48))as[v48|]eqn:E48;[|discriminate Args].
cbv beta iota in Args;injection Args as <-.
destruct(load_word_eval s1(strlit "nc")nc 48 v48 Nc1 E48)as(child & -> & M48).
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(C:code s1=guest_table),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Make with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Hw:has_word callee(strlit "nib")cat /\has_word callee(strlit "nlen")(sl+l)%w /\has_word callee(strlit "child")child).
{ unfold callee,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1 & H2 & H3).
assert(Ch:live_child live child).
{ rewrite Ke in Ed;cbn[stored_edges]in Ed;change(memory s1)with(memory s)in M48;rewrite M48 in Ed;exact Ed. }
destruct(witness_pool_new_ext start callee z h hp out sec live kinds cat(sl+l)%w child ret M B AtC Pool Ch H1 H2 H3 Make)as(-> & _ & Below & P2).
pose proof(witness_new_ext_paths start callee z h hp out sec live kinds cat(sl+l)%w child _ lo M B AtC Pool Ch H1 H2 H3 Paths Ks Make)as Q2.
destruct(new_ext_frame start callee z(ValWord hp)M B AtC(ex_intro _ cat(ex_intro _ _(ex_intro _ child(conj H1(conj H2 H3))))) Make)
as(hp0 & Ptr0 & Al0 & _ & Above & Dz & Bz & TopN).
unfold heap_ptr_at in Hp,Ptr0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr0;rewrite Hp in Ptr0;injection Ptr0 as <-.
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P2)))))))hp(or_intror eq_refl))as Fit.
unfold extended_kind in Fit;destruct(decide(hp=hp))as[_|Nh];[|contradiction];cbn[trie_block_bytes]in Fit.
exists hp;split;[reflexivity|split;[|lia]].
apply(Finish z 56 extension_block Fit Mu Gu Dz Bz Below Above Al0 ltac:(cbn;lia)TopN P2 Q2).
Qed.
 
Theorem witness_ef_cat {F}(start s t:state 64 F) h hp out sec live kinds lo seg sl nc ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ef_cat s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->path_fresh_floor lo<=w2n hp ->
live nc ->path_block(kinds nc) ->witness_key_slice s(w2n hp)lo live kinds seg sl ->
has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")nc ->has_word s(strlit "ck")(trie_block_tag(kinds nc)) ->
evaluate(ef_cat,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\del_grown s t h hp out sec live kinds lo r /\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Lo Inc Pb Ks Sg Sl Nc Ck Run.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(Hp & _).
destruct(witness_paths_slice s(w2n hp)lo live kinds nc Paths Inc Pb)as(k & l & K32 & K40 & Kn).
unfold ef_cat in Run,At.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Site & Cat & _ & Next & Tail & ->).
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Sg,Sl in Args.
destruct(eval s(lc 32))as[v32|]eqn:E32;[|discriminate Args].
destruct(eval s(lc 40))as[v40|]eqn:E40;[|discriminate Args].
cbv beta iota in Args;injection Args as <-.
destruct(load_word_eval s(strlit "nc")nc 32 v32 Nc E32)as(w32 & -> & M32);rewrite K32 in M32;injection M32 as <-.
destruct(load_word_eval s(strlit "nc")nc 40 v40 Nc E40)as(w40 & -> & M40);rewrite K40 in M40;injection M40 as <-.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Hw:has_word callee(strlit "a")seg /\has_word callee(strlit "al")(n2w(w2n sl)) /\has_word callee(strlit "b")k /\has_word callee(strlit "bl")(n2w(w2n l))).
{ rewrite !n2w_w2n;unfold callee,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(Ha & Hal & Hb & Hbl).
destruct(out_alloc_site_heap start callee(function_body guestFn_nibbles_concat)M B ltac:(vm_compute;reflexivity)Site)as(hp0 & Ptr & HBase & HLim & HAl).
unfold heap_ptr_at in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
assert(SlB:w2n sl<=w2n hp)by(destruct(proj1 Ks)as[->|(F1 & _)];[change(w2n(@n2w 64 0))with 0;lia|lia]).
assert(LB:w2n l<=w2n hp)by(destruct(proj1 Kn)as[->|(F1 & _)];[change(w2n(@n2w 64 0))with 0;lia|lia]).
assert(HLv:w2n heap_limit<=68719476736)by(vm_compute;intro X;discriminate X).
assert(Fit:w2n sl+w2n l+32<dimword 64)by(pose proof HLim as HL2;change scratchStart with 2952790016 in HL2;change(dimword 64)with 18446744073709551616;lia).
assert(Ks':witness_key_slice callee(w2n hp)lo live kinds seg(n2w(w2n sl)))by(rewrite n2w_w2n;exact Ks).
assert(Kn':witness_key_slice callee(w2n hp)lo live kinds k(n2w(w2n l)))by(rewrite n2w_w2n;exact Kn).
pose proof(witness_concat callee z h hp out sec live kinds lo seg k(w2n sl)(w2n l)v C HLim HAl Lo Pool Paths Ks' Kn' Ha Hb Hal Hbl Fit Cat)as Cc.
cbv zeta in Cc;destruct Cc as(-> & PoolZ & PathsZ & NewSl & RoomZ & OldZ & DZ & BZ & KeepSl & AboveZ & TopZ).
set(next:=heap_next hp(n2w(w2n sl+w2n l)))in *.
lazymatch type of Tail with evaluate(_,?st)=_=>set(e1:=st)in * end.
assert(We:forall k0 w0,k0<>strlit "cat" ->has_word s k0 w0 ->has_word e1 k0 w0)by(intros k0 w0 X W;unfold e1;apply bind_other;[congruence|exact W]).
assert(SumEq:(sl+l)%w=n2w(w2n sl+w2n l))by(rewrite <-word_add_n2w,!n2w_w2n;reflexivity).
assert(N40:memory e1(nc+n2w 40)%w=panSem.Word l).
{ change(memory z(nc+n2w 40)%w=panSem.Word l);rewrite OldZ;[exact K40|].
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks nc Inc);assert(R:56<=trie_block_bytes(kinds nc))by(destruct Pb as[E|E];rewrite E;cbn;lia).
rewrite frame_slot_offset by lia;lia. }
destruct(witness_ef_tail start e1 last h next out sec live kinds lo hp sl nc l ret M B Next PoolZ PathsZ Inc Pb
ltac:(rewrite SumEq;exact NewSl)N40 ltac:(apply bind_same)ltac:(apply We;[discriminate|exact Sl])ltac:(apply We;[discriminate|exact Nc])
ltac:(apply We;[discriminate|exact Ck])Tail)as(r & -> & (hp2 & m2 & k2 & Step2 & L2) & Ge).
exists r;split;[reflexivity|split;[|lia]].
exists hp2,m2,k2;split;[|exact L2].
apply(del_step_trans s z _ h hp out sec live kinds lo next live kinds hp2 m2 k2).
- split;[exact PoolZ|split;[exact PathsZ|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact KeepSl|split;[constructor;[exact AboveZ|intros a Low _;apply OldZ;lia]|split;[exact DZ|split;[exact BZ|exact TopZ]]]]]]]]].
- exact Step2.
Qed.
 
Theorem witness_ext_finish {F}(start s t:state 64 F) h hp out sec live kinds lo node seg sl nc ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn__delete_ext_finish)s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->path_fresh_floor lo<=w2n hp ->
live node ->kinds node=extension_block ->live_child live nc ->nc<>node ->witness_key_slice s(w2n hp)lo live kinds seg sl ->
has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")nc ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\del_grown s t h hp out sec live kinds lo r /\(r=n2w 0 \/r=node \/w2n hp<=w2n r).
Proof.
intros M B At Pool Paths Lo In Kn Lc Ne Ks Nd Sg Sl Nc Lim Run.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
rewrite ef_shape in Run,At;unfold ef_body in Run,At.
assert(G0:eval s(Cmp asm.Equal(lv "nc")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(nc=n2w 0) then n2w 1 else n2w 0)))
by(pose proof Nc as X;unfold has_word in X;cbn[eval lv];rewrite X;reflexivity).
destruct(bool_decide(nc=n2w 0))eqn:Z.
{ apply(proj1(bool_decide_spec _))in Z;subst nc.
destruct(guard_return _(panLang.Const(n2w 0))_ s t(n2w 0)ret G0 eq_refl Run)as(-> & ->).
exists(n2w 0);split;[reflexivity|split;[|now left]].
exists hp,live,kinds;split;[|now left].
exact(del_step_same s(empty_locals s)h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim). }
assert(Nz:nc<>n2w 0)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
assert(Inc:live nc)by(destruct Lc as[E0|I];[contradiction|exact I]).
pose proof(guard_skip _ _ _ s _ G0 Run)as Run1.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _(guard_skip_run _ _ s G0)))as At1.
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(vk & u & Ek & Body & ->).
destruct(load_word_eval s(strlit "nc")nc 0 vk Nc Ek)as(tag & -> & Mt).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ s _ Ek eq_refl))as At2.
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=trie_block_tag(kinds nc)).
{ destruct Mem as((Graph & _) & _);destruct(Graph nc Inc)as(T & _);rewrite Mt in T;exact T. }
subst tag.
set(s1:=set_var(strlit "ck")(ValWord(trie_block_tag(kinds nc)))s)in *.
assert(W1:forall k0 w0,k0<>strlit "ck" ->has_word s k0 w0 ->has_word s1 k0 w0)by(intros k0 w0 X W;unfold s1;apply bind_other;[congruence|exact W]).
assert(Ck1:has_word s1(strlit "ck")(trie_block_tag(kinds nc)))by apply bind_same.
assert(G3:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(if bool_decide(trie_block_tag(kinds nc)=n2w 3) then n2w 1 else n2w 0)))
by(pose proof Ck1 as X;unfold has_word in X;cbn[eval lv];rewrite X;reflexivity).
assert(G4:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(trie_block_tag(kinds nc)=n2w 0) then n2w 1 else n2w 0)))
by(pose proof Ck1 as X;unfold has_word in X;cbn[eval lv];rewrite X;reflexivity).
unfold ef_kind in Body,At2.
assert(Cat:path_block(kinds nc) ->
evaluate(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))ef_branch panLang.Skip)
(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip)ef_cat),s1)=(Some(panSem.Return ret),u) ->
exists r,ret=ValWord r /\del_grown s1 u h hp out sec live kinds lo r /\(r=n2w 0 \/r=node \/w2n hp<=w2n r)).
{ intros Pb Bd.
assert(G3':eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite G3;destruct Pb as[E|E];rewrite E;vm_compute;reflexivity).
assert(G4':eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)))by(rewrite G4;destruct Pb as[E|E];rewrite E;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ s1 _ G3' Bd)as Bd1.
destruct(mpt_guard_ret _ _ _ s1 u ret C Bd1)as(_ & Bd2).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _(guard_skip_run _ _ s1 G3')))as At3.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _(guard_skip_run _ _ s1 G4')))as At4.
destruct(witness_ef_cat start s1 u h hp out sec live kinds lo seg sl nc ret M B At4 Pool Paths Lo Inc Pb Ks
ltac:(apply W1;[discriminate|exact Sg])ltac:(apply W1;[discriminate|exact Sl])ltac:(apply W1;[discriminate|exact Nc])Ck1 Bd2)
as(r & -> & DG & Ge).
exists r;split;[reflexivity|split;[exact DG|right;right;exact Ge]]. }
destruct(kinds nc)eqn:Kc.
-  
exfalso.
assert(G3':eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite G3;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ s1 _ G3' Body)as Bd1.
destruct(mpt_guard_ret _ _ _ s1 u ret C Bd1)as(Gz & _).
rewrite G4 in Gz;vm_compute in Gz;discriminate Gz.
- destruct(Cat(or_introl eq_refl)Body)as(r & -> & DG & Rr);exists r;split;[reflexivity|split;[exact DG|exact Rr]].
- destruct(Cat(or_intror eq_refl)Body)as(r & -> & DG & Rr);exists r;split;[reflexivity|split;[exact DG|exact Rr]].
-  
assert(G3':eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 1)))by(rewrite G3;vm_compute;reflexivity).
destruct(guard_taken _ _ _ s1 u _ G3' Body)as[Tc|(m0 & Tn & _)].
2:{ exfalso;unfold ef_branch in Tn;destruct(seq_done _ _ _ _ Tn)as(m1 & _ & R2).
rewrite evaluate_eqn in R2;cbn[evaluate_body]in R2;repeat match type of R2 with context[match ?x with _=>_ end]=>destruct x end;discriminate R2. }
unfold ef_branch in Tc.
destruct(seq_return_after _ _ _ _ _ ltac:(intros a b w R;exact(falls_through_sound(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 48)])(lv "nc"))eq_refl _ _ _ R)) Tc)as(m & St & Rt).
assert(Nd1:has_word s1(strlit "node")node)by(apply W1;[discriminate|exact Nd]).
assert(Nc1:has_word s1(strlit "nc")nc)by(apply W1;[discriminate|exact Nc]).
pose proof(increment_eval _ _ _(n2w 48)Nd1)as A48;unfold increment in A48.
destruct(stored_word s1 m _(lv "nc")_ nc A48 Nc1 St)as(_ & Cell & Away).
destruct(store_keeps_bindings _ _ _ _ St)as(Loc & Gl).
destruct(evaluate_invariants _ _ _ _ St)as(Dm & _ & Bm & _).
assert(Ndm:has_word m(strlit "node")node)by(unfold has_word;rewrite Loc;exact Nd1).
destruct(encoding_return m u(lv "node")node ret Ndm Rt)as(-> & ->).
assert(MemT:forall a,memory m a=if decide(a=(node+n2w 48)%w) then panSem.Word nc else memory s a).
{ intros a;destruct(decide _)as[->|Na];[exact Cell|exact(Away a Na)]. }
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF.
assert(O48:w2n(node+n2w 48)%w=w2n node+48)by(apply frame_slot_offset;lia).
assert(Chg:forall a,memory m a<>memory s a ->live_node_cell live kinds a).
{ intros a X;rewrite MemT in X;destruct(decide _)as[->|_];[|contradiction].
exists node;split;[exact In|rewrite Kn,O48;cbn[trie_block_bytes];lia]. }
exists node;split;[reflexivity|split;[|right;now left]].
exists hp,live,kinds;split;[|right;exact In].
split;[|split;[|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[|split;[|split;[exact Dm|split;[exact Bm|exact Lim]]]]]]]]].
+ apply(witness_pool_transfer s m h hp out sec live kinds Pool Gl).
* exact(witness_memory_ext_child h hp kinds live node nc(memory s)(memory m)Blocks In Kn Lc(not_eq_sym(fun E=>Ne(eq_sym E)))Mem MemT).
* apply Away;intro E0;apply(handle_word_apart h hp node kinds live 48 Blocks In(Ap node In)Room);[rewrite Kn;cbn[trie_block_bytes];lia|exact E0].
+ apply(witness_paths_node_writes s m hp node lo live kinds[48]Blocks In);[|exact Dm|exact Bm| |exact Paths].
* intros o[<-|[]];rewrite Kn;split;[cbn[trie_block_bytes];lia|intros _;split;discriminate].
* intros a Ch;rewrite MemT in Ch;destruct(decide _)as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction].
+ intros k0 l0 S0;exact(witness_key_slice_writes s m(w2n hp)lo live kinds k0 l0 HpL Dm Bm(fun a X=>or_introl(Chg a X))S0).
+ constructor.
* intros a A;change(memory m a=memory s a);apply Away;intro E0;subst a;lia.
* intros a _ Clear;change(memory m a=memory s a);destruct(decide(memory m a=memory s a))as[Yes|No];[exact Yes|exact(False_rect _ (Clear(Chg a No)))].
Qed.
End QciY.

Module QKU.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD QAw Qom QaM4 QsH QIk QOK Qanf.
Import Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL QaQu Qa6 Qbfk QaWs Qu6 Qad.
Import Q5h QUk Qbho Qa96 Qbmk.
Import Qab2 Qvp Qje Q0W Qer.
Import Qbml QaiD QkM QpJ Qs4 Qatc QeB Qbje QacM Qln Qa4d Qa6M Qats QaY6 Qbfj QakJ QaC QaB QeR.
Import Qbu1 Qbyg Qbjw Qbmj QbQ QhJ Quu QaZ.
Import Q5I Q3Q Ql0 Qme Qab QU Qarb Qau QxY.
Import SourceSemantics.
Import Qbyh QaiD Qff Qaez QaZ QaB Qba QacM QcR Qa1E QciX Qb89 Qb88 Qnt QaC QJ3 QcB Qat QZ QaT Qyp Qcs Qau QaI QU QciY Qkn Qa8 Qag Qcc Qae QkS Qab Qbml Q7t QaM Qbmh QHf QOK QvE QQr QaG.
 
Lemma guard_cases {F} g p rest(s t:state 64 F) v:evaluate(Seq(If g p panLang.Skip)rest,s)=(Some(panSem.Return v),t) ->
(eval s g=Some(ValWord(n2w 0)) /\evaluate(rest,s)=(Some(panSem.Return v),t)) \/
(exists w,eval s g=Some(ValWord w) /\w<>n2w 0 /\(evaluate(p,s)=(Some(panSem.Return v),t) \/exists u,evaluate(p,s)=(None,u) /\evaluate(rest,u)=(Some(panSem.Return v),t))).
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
 
Theorem tail_new_leaf {F}(start s t:state 64 F) h hp out sec live kinds lo args nib nlen vp vl ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call None(strlit "node_new_leaf")args)s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->
setter_value hp h kinds live vp vl ->witness_key_slice s(w2n hp)lo live kinds nib nlen ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->vs=[ValWord nib;ValWord nlen;ValWord vp;ValWord vl]) ->
evaluate(panLang.Call None(strlit "node_new_leaf")args,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\del_step s t h hp out sec live kinds lo(heap_next hp(n2w 64))(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block).
Proof.
intros M B At Pool Paths V Ks ArgsEq Run.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _).
pose proof(w2n_lt hp)as HpL.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
destruct(returned_tail_frame _ _ _ _ _ Run)as(pc & ls & rt & z & Enter & Make & Mu & Gu).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ rt Enter))as AtC.
destruct Enter as(vs & Args & Look & _);apply ArgsEq in Args;subst vs.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Make with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Hw:has_word callee(strlit "nib")nib /\has_word callee(strlit "nlen")nlen /\has_word callee(strlit "vptr")vp /\has_word callee(strlit "vlen")vl).
{ unfold callee,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1 & H2 & H3 & H4).
destruct(witness_pool_new_leaf start callee z h hp out sec live kinds nib nlen vp vl ret M B AtC Pool V H1 H2 H3 H4 Make)as(-> & _ & Below & P2).
pose proof(witness_new_leaf_paths start callee z h hp out sec live kinds nib nlen vp vl _ lo M B AtC Pool V H1 H2 H3 H4 Paths Ks Make)as Q2.
destruct(new_leaf_frame start callee z(ValWord hp)M B AtC(ex_intro _ nib(ex_intro _ _(ex_intro _ vp(ex_intro _ vl(conj H1(conj H2(conj H3 H4))))))) Make)
as(hp0 & Ptr0 & Al0 & _ & Above & Dz & Bz & TopN).
unfold heap_ptr_at in Hp,Ptr0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr0;rewrite Hp in Ptr0;injection Ptr0 as <-.
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P2)))))))hp(or_intror eq_refl))as Fit.
unfold extended_kind in Fit;destruct(decide(hp=hp))as[_|Nh];[|contradiction];cbn[trie_block_bytes]in Fit.
split;[reflexivity|].
assert(Same:forall n,live n ->(live n \/n=hp) /\extended_kind kinds hp leaf_block n=kinds n).
{ intros n I;split;[now left|unfold extended_kind;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]]. }
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
destruct(pool_same_state z t h _ out sec _ _ lo Mu Gu ltac:(rewrite Dt,Dz;reflexivity)ltac:(rewrite Bt,Bz;reflexivity)P2 Q2)as(P3 & Q3 & K3).
split;[exact P3|split;[exact Q3|split;[lia|split;[exact Fresh|split;[exact Same|split;[|split;[|split;[exact Dt|split;[exact Bt|exact TopN]]]]]]]]].
- intros k0 l0 S0;apply K3.
exact(witness_key_slice_grow s z hp(heap_next hp(n2w 64))lo live kinds _ _ k0 l0 Al0 ltac:(lia)Dz Bz
ltac:(intros a A;apply Below;lia)Fresh(fun n I=>proj2(Same n I))S0).
- constructor;[intros a A;rewrite Mu;exact(Above a A)|intros a A _;rewrite Mu;apply Below;lia].
Qed.
Theorem tail_new_ext {F}(start s t:state 64 F) h hp out sec live kinds lo args nib nlen child ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call None(strlit "node_new_ext")args)s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->
live_child live child ->witness_key_slice s(w2n hp)lo live kinds nib nlen ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->vs=[ValWord nib;ValWord nlen;ValWord child]) ->
evaluate(panLang.Call None(strlit "node_new_ext")args,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\del_step s t h hp out sec live kinds lo(heap_next hp(n2w 56))(fun x=>live x \/x=hp)(extended_kind kinds hp extension_block).
Proof.
intros M B At Pool Paths Ch Ks ArgsEq Run.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _).
pose proof(w2n_lt hp)as HpL.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
destruct(returned_tail_frame _ _ _ _ _ Run)as(pc & ls & rt & z & Enter & Make & Mu & Gu).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ rt Enter))as AtC.
destruct Enter as(vs & Args & Look & _);apply ArgsEq in Args;subst vs.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Make with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Hw:has_word callee(strlit "nib")nib /\has_word callee(strlit "nlen")nlen /\has_word callee(strlit "child")child).
{ unfold callee,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1 & H2 & H3).
destruct(witness_pool_new_ext start callee z h hp out sec live kinds nib nlen child ret M B AtC Pool Ch H1 H2 H3 Make)as(-> & _ & Below & P2).
pose proof(witness_new_ext_paths start callee z h hp out sec live kinds nib nlen child _ lo M B AtC Pool Ch H1 H2 H3 Paths Ks Make)as Q2.
destruct(new_ext_frame start callee z(ValWord hp)M B AtC(ex_intro _ nib(ex_intro _ _(ex_intro _ child(conj H1(conj H2 H3))))) Make)
as(hp0 & Ptr0 & Al0 & _ & Above & Dz & Bz & TopN).
unfold heap_ptr_at in Hp,Ptr0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr0;rewrite Hp in Ptr0;injection Ptr0 as <-.
pose proof(proj1(proj1(proj2(proj2(proj2(proj2(proj2(proj2 P2)))))))hp(or_intror eq_refl))as Fit.
unfold extended_kind in Fit;destruct(decide(hp=hp))as[_|Nh];[|contradiction];cbn[trie_block_bytes]in Fit.
split;[reflexivity|].
assert(Same:forall n,live n ->(live n \/n=hp) /\extended_kind kinds hp extension_block n=kinds n).
{ intros n I;split;[now left|unfold extended_kind;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]]. }
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
destruct(pool_same_state z t h _ out sec _ _ lo Mu Gu ltac:(rewrite Dt,Dz;reflexivity)ltac:(rewrite Bt,Bz;reflexivity)P2 Q2)as(P3 & Q3 & K3).
split;[exact P3|split;[exact Q3|split;[lia|split;[exact Fresh|split;[exact Same|split;[|split;[|split;[exact Dt|split;[exact Bt|exact TopN]]]]]]]]].
- intros k0 l0 S0;apply K3.
exact(witness_key_slice_grow s z hp(heap_next hp(n2w 56))lo live kinds _ _ k0 l0 Al0 ltac:(lia)Dz Bz
ltac:(intros a A;apply Below;lia)Fresh(fun n I=>proj2(Same n I))S0).
- constructor;[intros a A;rewrite Mu;exact(Above a A)|intros a A _;rewrite Mu;apply Below;lia].
Qed.
Definition ln(x:string)(o:N):exp 64:=panLang.Load One(Op asm.Add[lv x;panLang.Const(n2w o)]).
Definition cb_slot:exp 64:=panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 32);Panop Mul[lv "idx";panLang.Const(n2w 8)]]).
Definition cb_len:exp 64:=Op asm.Add[panLang.Const(n2w 1);ln "child" 40].
Definition cb_cat:prog 64:=DecCall(strlit "cat")One(strlit "nibbles_concat")[lv "nib";panLang.Const(n2w 1);ln "child" 32;ln "child" 40]
(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 1)))(panLang.Call None(strlit "node_new_leaf")[lv "cat";cb_len;ln "child" 48;ln "child" 56])panLang.Skip)
(panLang.Call None(strlit "node_new_ext")[lv "cat";cb_len;ln "child" 48])).
Definition cb_nib:prog 64:=DecCall(strlit "nib")One(strlit "alloc")[panLang.Const(n2w 8)]
(Seq(StoreByte(lv "nib")(lv "idx"))(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))(panLang.Call None(strlit "node_new_ext")[lv "nib";panLang.Const(n2w 1);lv "child"])panLang.Skip)cb_cat)).
Definition cb_one:prog 64:=Dec(strlit "child")One cb_slot(Dec(strlit "ck")One(ln "child" 0)
(Seq(If(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip)cb_nib)).
Definition cb_zero:prog 64:=Seq(If(Cmp asm.Equal(lv "vl")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 12)])panLang.Skip)
(panLang.Call None(strlit "node_new_leaf")[lv "node";panLang.Const(n2w 0);ln "node" 160;lv "vl"]).
Definition cb_cond:exp 64:=Op asm.And[Cmp asm.NotEqual(panLang.Const(n2w 0))(Cmp asm.Equal(lv "count")(panLang.Const(n2w 1)));
Cmp asm.NotEqual(panLang.Const(n2w 0))(Cmp asm.Equal(lv "vl")(panLang.Const(n2w 0)))].
Definition cb_rest:prog 64:=Seq(If(Cmp asm.Equal(lv "count")(panLang.Const(n2w 0)))cb_zero panLang.Skip)(Seq(If cb_cond cb_one panLang.Skip)(panLang.Return(lv "node"))).
Definition cb_body:prog 64:=Dec(strlit "count")One(panLang.Const(n2w 0))(Dec(strlit "idx")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))
(Seq collapse_scan(Dec(strlit "vl")One(ln "node" 168)cb_rest)))).
Lemma cb_shape:function_body guestFn__collapse_branch=cb_body.
Proof. vm_compute;reflexivity. Qed.
Lemma const_add_eval {F}(s:state 64 F) c e v:eval s(Op asm.Add[panLang.Const c;e])=Some v ->
exists w,eval s e=Some(ValWord w) /\v=ValWord(c+w)%w.
Proof.
intros E;cbn[eval extra.OPT_MMAP]in E.
destruct(eval s e)as[[[w]| |]|];cbn in E;try discriminate E.
injection E as <-;exists w;split;[reflexivity|rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Lemma word_of(m:word_heap) a:m a=panSem.Word(theWord(m a)).
Proof. destruct(m a);reflexivity. Qed.
 
Theorem witness_cb_cat {F}(start s t:state 64 F) h hp out sec live kinds lo nib child ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start cb_cat s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->path_fresh_floor lo<=w2n hp ->
live child ->path_block(kinds child) ->witness_key_slice s(w2n hp)lo live kinds nib(n2w 1) ->
has_word s(strlit "nib")nib ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(cb_cat,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\del_grown s t h hp out sec live kinds lo r /\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Lo Inc Pb Ks Nb Ch Ck Run.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _).
destruct(witness_paths_slice s(w2n hp)lo live kinds child Paths Inc Pb)as(k & l & K32 & K40 & Kn).
unfold cb_cat in Run,At.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Site & Cat & _ & Next & Tail & ->).
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Nb in Args.
destruct(eval s(ln "child" 32))as[v32|]eqn:E32;[|discriminate Args].
destruct(eval s(ln "child" 40))as[v40|]eqn:E40;[|discriminate Args].
cbv beta iota in Args;injection Args as <-.
destruct(load_word_eval s(strlit "child")child 32 v32 Ch E32)as(w32 & -> & M32);rewrite K32 in M32;injection M32 as <-.
destruct(load_word_eval s(strlit "child")child 40 v40 Ch E40)as(w40 & -> & M40);rewrite K40 in M40;injection M40 as <-.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Hw:has_word callee(strlit "a")nib /\has_word callee(strlit "al")(n2w 1) /\has_word callee(strlit "b")k /\has_word callee(strlit "bl")(n2w(w2n l))).
{ rewrite !n2w_w2n;unfold callee,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(Ha & Hal & Hb & Hbl).
destruct(out_alloc_site_heap start callee(function_body guestFn_nibbles_concat)M B ltac:(vm_compute;reflexivity)Site)as(hp0 & Ptr & HBase & HLim & HAl).
unfold heap_ptr_at in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp0))in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
assert(LB:w2n l<=w2n hp)by(destruct(proj1 Kn)as[->|(F1 & _)];[change(w2n(@n2w 64 0))with 0;lia|lia]).
assert(Fit:1+w2n l+32<dimword 64)by(pose proof HLim as HL2;change scratchStart with 2952790016 in HL2;change(dimword 64)with 18446744073709551616;lia).
assert(Kn':witness_key_slice callee(w2n hp)lo live kinds k(n2w(w2n l)))by(rewrite n2w_w2n;exact Kn).
pose proof(witness_concat callee z h hp out sec live kinds lo nib k 1(w2n l)v C HLim HAl Lo Pool Paths Ks Kn' Ha Hb Hal Hbl Fit Cat)as Cc.
cbv zeta in Cc;destruct Cc as(-> & PoolZ & PathsZ & NewSl & RoomZ & OldZ & DZ & BZ & KeepSl & AboveZ & TopZ).
set(next:=heap_next hp(n2w(1+w2n l)))in *.
lazymatch type of Tail with evaluate(_,?st)=_=>set(e1:=st)in * end.
assert(We:forall k0 w0,k0<>strlit "cat" ->has_word s k0 w0 ->has_word e1 k0 w0)by(intros k0 w0 X W;unfold e1;apply bind_other;[congruence|exact W]).
assert(Ct1:has_word e1(strlit "cat")hp)by apply bind_same.
assert(Ch1:has_word e1(strlit "child")child)by(apply We;[discriminate|exact Ch]).
assert(Ck1:has_word e1(strlit "ck")(trie_block_tag(kinds child)))by(apply We;[discriminate|exact Ck]).
pose proof(proj1 Blocks child Inc)as CF.
assert(R:64<=trie_block_bytes(kinds child) \/kinds child=extension_block)by(destruct Pb as[E|E];rewrite E;cbn;[left;lia|right;reflexivity]).
assert(Field:forall o,o+8<=trie_block_bytes(kinds child) ->memory e1(child+n2w o)%w=memory s(child+n2w o)%w).
{ intros o O;change(memory z(child+n2w o)%w=memory s(child+n2w o)%w);apply OldZ;rewrite frame_slot_offset by lia;lia. }
assert(SumEq:(n2w 1+l)%w=n2w(1+w2n l))by(rewrite <-word_add_n2w,!n2w_w2n;reflexivity).
assert(L40:forall x,eval e1 cb_len=Some x ->x=ValWord(n2w 1+l)%w).
{ intros x EL;destruct(const_add_eval e1 _ _ _ EL)as(x40 & EX & ->).
destruct(load_word_eval e1(strlit "child")child 40(ValWord x40)Ch1 EX)as(x' & Ex & Mx);injection Ex as <-.
rewrite Field in Mx by(destruct Pb as[E|E];rewrite E;cbn;lia);rewrite K40 in Mx;injection Mx as <-;reflexivity. }
assert(Concat:del_step s e1 h hp out sec live kinds lo next live kinds).
{ split;[exact PoolZ|split;[exact PathsZ|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact KeepSl|split;[constructor;[exact AboveZ|intros a Bound _;apply OldZ;lia]|split;[exact DZ|split;[exact BZ|exact TopZ]]]]]]]]]. }
pose proof PoolZ as(_ & _ & _ & _ & _ & _ & _ & _ & MemZ & _).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & MemS & _).
destruct Pb as[Kl|Ke].
-  
assert(G1:eval e1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 1)))=Some(ValWord(n2w 1)))
by(pose proof Ck1 as X;unfold has_word in X;cbn[eval lv];rewrite X,Kl;vm_compute;reflexivity).
destruct(guard_taken _ _ _ e1 last _ G1 Tail)as[Tc|(u0 & Tn & _)];[|exfalso;exact(tail_never_normal _ _ _ _ Tn)].
pose proof(reached_child _ _ _ _ _ _ Next(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ e1 _ G1))as At2;cbn in At2.
pose proof(pool_value_setter h next kinds live(memory z)child 48 MemZ Inc ltac:(rewrite Kl;reflexivity))as V0.
change(48+8)with 56 in V0.
assert(ArgsL:forall vs,extra.OPT_MMAP(eval e1)[lv "cat";cb_len;ln "child" 48;ln "child" 56]=Some vs ->
vs=[ValWord hp;ValWord(n2w 1+l)%w;ValWord(theWord(memory z(child+n2w 48)%w));ValWord(theWord(memory z(child+n2w 56)%w))]).
{ intros vs A;cbn[extra.OPT_MMAP eval lv]in A;rewrite Ct1 in A.
destruct(eval e1 cb_len)as[x|]eqn:EL;[|discriminate A].
destruct(eval e1(ln "child" 48))as[y|]eqn:E48;[|discriminate A].
destruct(eval e1(ln "child" 56))as[w|]eqn:E56;[|discriminate A].
cbv beta iota in A;injection A as <-.
rewrite(L40 x eq_refl).
destruct(load_word_eval e1(strlit "child")child 48 y Ch1 E48)as(y' & -> & My).
destruct(load_word_eval e1(strlit "child")child 56 w Ch1 E56)as(w' & -> & Mw).
change(memory e1)with(memory z)in My,Mw;rewrite My,Mw;reflexivity. }
destruct(tail_new_leaf start e1 last h next out sec live kinds lo _ hp(n2w 1+l)%w _ _ ret M B At2 PoolZ PathsZ V0
ltac:(rewrite SumEq;exact NewSl)ArgsL Tc)as(-> & Step).
exists next;split;[reflexivity|split;[|lia]].
exists(heap_next next(n2w 64)),(fun x=>live x \/x=next),(extended_kind kinds next leaf_block);split;[|right;right;reflexivity].
exact(del_step_trans s e1 last h hp out sec live kinds lo next live kinds _ _ _ Concat Step).
-  
assert(G1:eval e1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 1)))=Some(ValWord(n2w 0)))
by(pose proof Ck1 as X;unfold has_word in X;cbn[eval lv];rewrite X,Ke;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ e1 _ G1 Tail)as Tc.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _(guard_skip_run _ _ e1 G1)))as At2.
assert(Gc:live_child live(theWord(memory z(child+n2w 48)%w))).
{ destruct MemS as((Graph & _) & _);destruct(Graph child Inc)as(_ & Ed);rewrite Ke in Ed;cbn[stored_edges]in Ed.
change(memory z(child+n2w 48)%w)with(memory e1(child+n2w 48)%w);rewrite Field by(rewrite Ke;cbn;lia);exact Ed. }
assert(ArgsE:forall vs,extra.OPT_MMAP(eval e1)[lv "cat";cb_len;ln "child" 48]=Some vs ->
vs=[ValWord hp;ValWord(n2w 1+l)%w;ValWord(theWord(memory z(child+n2w 48)%w))]).
{ intros vs A;cbn[extra.OPT_MMAP eval lv]in A;rewrite Ct1 in A.
destruct(eval e1 cb_len)as[x|]eqn:EL;[|discriminate A].
destruct(eval e1(ln "child" 48))as[y|]eqn:E48;[|discriminate A].
cbv beta iota in A;injection A as <-.
rewrite(L40 x eq_refl).
destruct(load_word_eval e1(strlit "child")child 48 y Ch1 E48)as(y' & -> & My).
change(memory e1)with(memory z)in My;rewrite My;reflexivity. }
destruct(tail_new_ext start e1 last h next out sec live kinds lo _ hp(n2w 1+l)%w _ ret M B At2 PoolZ PathsZ Gc
ltac:(rewrite SumEq;exact NewSl)ArgsE Tc)as(-> & Step).
exists next;split;[reflexivity|split;[|lia]].
exists(heap_next next(n2w 56)),(fun x=>live x \/x=next),(extended_kind kinds next extension_block);split;[|right;right;reflexivity].
exact(del_step_trans s e1 last h hp out sec live kinds lo next live kinds _ _ _ Concat Step).
Qed.
Lemma storebyte_no_return {F}(a b:state 64 F) w e1 e2:evaluate(StoreByte e1 e2,a)<>(Some(panSem.Return w),b).
Proof. intros R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;repeat(match type of R with context[match ?x with _=>_ end]=>destruct x end;cbv beta iota in R);congruence. Qed.
 
Lemma del_step_raise {F}(s t:state 64 F) h hp out sec live kinds lo next:
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->aligned 3 hp ->
globals t=globals s |+ (strlit "heap_ptr",ValWord next) ->w2n hp<=w2n next ->
(forall a,w2n a+8<=w2n hp \/w2n next<=w2n a ->memory t a=memory s a) ->memaddrs t=memaddrs s ->be t=be s ->w2n next<=w2n heap_limit ->
del_step s t h hp out sec live kinds lo next live kinds.
Proof.
intros Pool Paths Al G Le Keep D Be Lim.
pose proof Pool as(P & O & R & K & Kn & Ap & Blocks & Fl & Mem & Sec).
pose proof(w2n_lt hp)as HpL.
assert(Old:forall a0,w2n a0+8<=w2n hp ->memory t a0=memory s a0)by(intros a0 A0;apply Keep;now left).
assert(Blk:trie_blocks(w2n next)live kinds).
{ destruct Blocks as(Bf & Bd);split;[intros n I;specialize(Bf n I);lia|exact Bd]. }
split;[|split;[|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[|split;[|split;[exact D|split;[exact Be|exact Lim]]]]]]]]].
- split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|].
split;[rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact O]|].
split;[lia|split;[exact K|split;[exact Kn|split;[exact Ap|split;[exact Blk|split;[exact Fl|split]]]]]].
+ apply(witness_memory_raise h hp next kinds live(memory t));[lia|].
apply(holds_local _(memory s)(memory t));[|exact Mem].
intros x(n & In & Lw & Up);pose proof(proj1 Blocks n In);apply Old;lia.
+ rewrite Old;[exact Sec|rewrite frame_slot_offset by lia;lia].
- apply(witness_paths_grow s t hp next lo live kinds live kinds Al Le Blocks D Be Old(fun n I=>or_introl I)(fun _ _=>eq_refl));
[intros n M0 NL;contradiction|exact Paths].
- intros k l Sk;exact(witness_key_slice_grow s t hp next lo live kinds live kinds k l Al Le D Be Old(fun n I=>or_introl I)(fun _ _=>eq_refl)Sk).
- constructor;[intros a A;apply Keep;now right|intros a A _;exact(Old a A)].
Qed.
 
Theorem witness_cb_nib {F}(start s t:state 64 F) h hp out sec live kinds lo child idx ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start cb_nib s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->path_fresh_floor lo<=w2n hp ->
live child ->kinds child<>hashed_block ->w2n idx<16 ->
has_word s(strlit "idx")idx ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(cb_nib,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\del_grown s t h hp out sec live kinds lo r /\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Lo Inc Nh Ib Ix Ch Ck Run.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _).
destruct(nib_alloc_site_heap start s cb_nib M B ltac:(vm_compute;reflexivity)At)as(hp0 & Ptr & HBase & HLim & HAl).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
unfold cb_nib in Run,At.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Site & Alloc & _ & Next & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z(n2w 8)v C eq_refl Alloc)as(p & Pp & Grow & Top & -> & Mz & Gz) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Pp;rewrite Hp in Pp;injection Pp as <-.
pose proof(Grow HLim)as Room;change(w2n(@n2w 64 8))with 8 in Room.
set(next:=heap_next hp(n2w 8))in *.
lazymatch type of Tail with evaluate(_,?st)=_=>set(e1:=st)in * end.
assert(We:forall k0 w0,k0<>strlit "nib" ->has_word s k0 w0 ->has_word e1 k0 w0)by(intros k0 w0 X W;unfold e1;apply bind_other;[congruence|exact W]).
assert(N1:has_word e1(strlit "nib")hp)by apply bind_same.
assert(I1:has_word e1(strlit "idx")idx)by(apply We;[discriminate|exact Ix]).
destruct(seq_return_after _ _ _ _ _ (fun a b w=>storebyte_no_return a b w _ _)Tail)as(e2 & SB & Rest).
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ SB))as At2.
destruct(byte_write_range(lv "nib")(lv "idx")e1 e2 hp(w2n hp)8 N1 ltac:(lia)SB)as(L2 & G2 & Keep8).
pose proof(append_nibble e1 e2 hp 0(lv "nib")(lv "idx")idx ltac:(intros j J;lia)ltac:(cbn;lia)
ltac:(rewrite(proj1 WORD_ADD_0);exact N1)I1 Ib SB)as Pre1.
destruct(evaluate_invariants _ _ _ _ SB)as(D2 & _ & B2 & _).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Da & _ & Ba & _).
assert(Raise:del_step s e2 h hp out sec live kinds lo next live kinds).
{ apply(del_step_raise s e2 h hp out sec live kinds lo next Pool Paths HAl);[| |intros a A|change(memaddrs e2=memaddrs s);rewrite D2;exact Da|change(be e2=be s);rewrite B2;exact Ba|exact Top].
- rewrite G2;unfold e1;cbn[set_var set_locals globals];rewrite Gz;reflexivity.
- lia.
- rewrite Keep8 by(destruct A;[left|right];lia);change(memory z a=memory s a);rewrite Mz;reflexivity. }
pose proof Raise as(PoolN & PathsN & _).
assert(HA8:w2n hp mod 8=0)by(pose proof HAl as X;apply aligned_w2n in X;exact X).
pose proof(w2n_lt next)as NxL.
assert(Slice:witness_key_slice e2(w2n next)lo live kinds hp(n2w 1)).
{ split;[right;split;[change(w2n(@n2w 64 1))with 1;lia|exact Pre1]|split].
- intros x Cx(n & In & Lw & Up);pose proof(proj1 Blocks n In).
pose proof(nibble_cells_floor hp(n2w 1)(w2n hp)x HA8(N.le_refl _)ltac:(change(w2n(@n2w 64 1))with 1;lia)Cx);lia.
- intros x Cx;apply path_allowed_fresh;pose proof(nibble_cells_floor hp(n2w 1)(w2n hp)x HA8(N.le_refl _)ltac:(change(w2n(@n2w 64 1))with 1;lia)Cx);lia. }
assert(Ch2:has_word e2(strlit "child")child)by(unfold has_word;rewrite L2;exact(We(strlit "child")child ltac:(discriminate)Ch)).
assert(Ck2:has_word e2(strlit "ck")(trie_block_tag(kinds child)))by(unfold has_word;rewrite L2;exact(We(strlit "ck")(trie_block_tag(kinds child))ltac:(discriminate)Ck)).
assert(N2:has_word e2(strlit "nib")hp)by(unfold has_word;rewrite L2;exact N1).
assert(G3:eval e2(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(if bool_decide(trie_block_tag(kinds child)=n2w 3) then n2w 1 else n2w 0)))
by(pose proof Ck2 as X;unfold has_word in X;cbn[eval lv];rewrite X;reflexivity).
destruct(kinds child)eqn:Kc;[contradiction| | |].
-  
assert(G0:eval e2(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite G3;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ e2 _ G0 Rest)as Cat.
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _(guard_skip_run _ _ e2 G0)))as AtC.
destruct(witness_cb_cat start e2 last h next out sec live kinds lo hp child ret M B AtC PoolN PathsN ltac:(lia)Inc
ltac:(rewrite Kc;now left)Slice N2 Ch2 ltac:(rewrite Kc;exact Ck2)Cat)as(r & -> & (h2 & m2 & k2 & St2 & L2r) & Ge).
exists r;split;[reflexivity|split;[|lia]];exists h2,m2,k2;split;[exact(del_step_trans s e2 last h hp out sec live kinds lo next live kinds h2 m2 k2 Raise St2)|exact L2r].
-  
assert(G0:eval e2(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite G3;vm_compute;reflexivity).
pose proof(guard_skip _ _ _ e2 _ G0 Rest)as Cat.
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _(guard_skip_run _ _ e2 G0)))as AtC.
destruct(witness_cb_cat start e2 last h next out sec live kinds lo hp child ret M B AtC PoolN PathsN ltac:(lia)Inc
ltac:(rewrite Kc;now right)Slice N2 Ch2 ltac:(rewrite Kc;exact Ck2)Cat)as(r & -> & (h2 & m2 & k2 & St2 & L2r) & Ge).
exists r;split;[reflexivity|split;[|lia]];exists h2,m2,k2;split;[exact(del_step_trans s e2 last h hp out sec live kinds lo next live kinds h2 m2 k2 Raise St2)|exact L2r].
-  
assert(G1:eval e2(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 3)))=Some(ValWord(n2w 1)))by(rewrite G3;vm_compute;reflexivity).
destruct(guard_taken _ _ _ e2 last _ G1 Rest)as[Tc|(u0 & Tn & _)];[|exfalso;exact(tail_never_normal _ _ _ _ Tn)].
pose proof(reached_child _ _ _ _ _ _ At2(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ e2 _ G1))as AtE;cbn in AtE.
assert(ArgsE:forall vs,extra.OPT_MMAP(eval e2)[lv "nib";panLang.Const(n2w 1);lv "child"]=Some vs ->vs=[ValWord hp;ValWord(n2w 1);ValWord child]).
{ intros vs A;cbn[extra.OPT_MMAP eval lv]in A;rewrite N2,Ch2 in A;injection A as <-;reflexivity. }
destruct(tail_new_ext start e2 last h next out sec live kinds lo _ hp(n2w 1)child ret M B AtE PoolN PathsN(or_intror Inc)Slice ArgsE Tc)as(-> & Step).
exists next;split;[reflexivity|split;[|lia]].
exists(heap_next next(n2w 56)),(fun x=>live x \/x=next),(extended_kind kinds next extension_block);split;[|right;right;reflexivity].
exact(del_step_trans s e2 last h hp out sec live kinds lo next live kinds _ _ _ Raise Step).
Qed.
Lemma load_in_domain {F}(s:state 64 F) e p v:eval s e=Some(ValWord p) ->eval s(panLang.Load One e)=Some v ->memaddrs s p.
Proof.
intros A V;cbn [eval] in V;rewrite A in V;destruct(is_wf_shape _ _) in V;[|discriminate V].
unfold mem_load in V;cbn [mem_load_f ValWord] in V;destruct(classical_dec (pred_set.IN p (memaddrs s))) in V;[exact i|discriminate V].
Qed.
 
Lemma zero_load_fails {F}(s:state 64 F) x v:memaddrs s=ordinaryDomain ->has_word s x(n2w 0) ->
eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const(n2w 0)]))=Some v ->False.
Proof.
intros Dm X E;pose proof(increment_eval _ _ _(n2w 0)X)as A0;unfold increment in A0.
pose proof(load_in_domain s _ _ v A0 E)as In;rewrite Dm in In.
assert(Z:(n2w 0+n2w 0:word 64)%w=byte_align(n2w 0))by(vm_compute;reflexivity).
rewrite Z in In;pose proof(ordinary_byte _ In)as(Lo & _).
change(w2n(@n2w 64 0))with 0 in Lo;change sourceBase with 2701131776 in Lo;lia.
Qed.
 
Theorem witness_cb_one {F}(start s t:state 64 F) h hp out sec live kinds lo node j ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start cb_one s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->path_fresh_floor lo<=w2n hp ->
live node ->kinds node=branch_block ->j<16 ->has_word s(strlit "idx")(n2w j) ->has_word s(strlit "node")node ->
evaluate(cb_one,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\del_grown s t h hp out sec live kinds lo r /\w2n hp<=w2n r.
Proof.
intros M B At Pool Paths Lo In Kn J Ix Nd Run.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
unfold cb_one in Run,At.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vc & u & Ec & Body & ->).
pose proof(slot_expr_address s(strlit "node")(lv "idx")node j Nd Ix)as A0.
change(eval s(panLang.Load One(slot_expr(strlit "node")(lv "idx")))=Some vc)in Ec.
destruct(load_scalar_word s _ _ vc A0 Ec)as(child & -> & Mc).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ec eq_refl))as At1.
set(s0:=set_var(strlit "child")(ValWord child)s)in *.
assert(W0:forall k0 w0,k0<>strlit "child" ->has_word s k0 w0 ->has_word s0 k0 w0)by(intros k0 w0 X W;unfold s0;apply bind_other;[congruence|exact W]).
assert(Ch0:has_word s0(strlit "child")child)by apply bind_same.
assert(Lc:live_child live child).
{ destruct Mem as((Graph & _) & _);destruct(Graph node In)as(_ & Ed);rewrite Kn in Ed;cbn[stored_edges]in Ed.
specialize(Ed j J);unfold slot_at in Ed;rewrite Mc in Ed;exact Ed. }
destruct(returned_decl _ _ _ _ _ _ _ Body)as(vk & u1 & Ek & Body1 & ->).
assert(Nz:child<>n2w 0).
{ intros ->;exact(zero_load_fails s0(strlit "child")vk(proj2 Ms)Ch0 Ek). }
assert(Inc:live child)by(destruct Lc as[Z|I];[contradiction|exact I]).
destruct(load_word_eval s0(strlit "child")child 0 vk Ch0 Ek)as(tag & -> & Mt).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ s0 _ Ek eq_refl))as At2.
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=trie_block_tag(kinds child)).
{ destruct Mem as((Graph & _) & _);destruct(Graph child Inc)as(T & _);change(memory s0 child)with(memory s child)in Mt;rewrite Mt in T;exact T. }
subst tag.
set(s1:=set_var(strlit "ck")(ValWord(trie_block_tag(kinds child)))s0)in *.
assert(W1:forall k0 w0,k0<>strlit "ck" ->has_word s0 k0 w0 ->has_word s1 k0 w0)by(intros k0 w0 X W;unfold s1;apply bind_other;[congruence|exact W]).
assert(Ck1:has_word s1(strlit "ck")(trie_block_tag(kinds child)))by apply bind_same.
destruct(mpt_guard_ret _ _ _ s1 u1 ret C Body1)as(Gz & Rest).
assert(Nh:kinds child<>hashed_block).
{ intro Hk;pose proof Ck1 as X;unfold has_word in X;cbn[eval lv]in Gz;rewrite X,Hk in Gz;vm_compute in Gz;discriminate Gz. }
assert(G0:eval s1(Cmp asm.Equal(lv "ck")(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)))by exact Gz.
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _(guard_skip_run _ _ s1 G0)))as At3.
assert(Ib:w2n(@n2w 64 j)<16)by(rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);exact J).
destruct(witness_cb_nib start s1 u1 h hp out sec live kinds lo child(n2w j)ret M B At3 Pool Paths Lo Inc Nh Ib
ltac:(apply W1;[discriminate|apply W0;[discriminate|exact Ix]])ltac:(apply W1;[discriminate|exact Ch0])Ck1 Rest)
as(r & -> & DG & Ge).
exists r;split;[reflexivity|split;[exact DG|exact Ge]].
Qed.
 
Lemma cb_cat_never_normal {F}(s t:state 64 F):evaluate(cb_cat,s)<>(None,t).
Proof. intro E;unfold cb_cat in E;destruct(normal_binding_route _ _ _ _ _ _ _ E)as(en & last & _ & R & _);destruct(seq_done _ _ _ _ R)as(u & _ & T);exact(tail_never_normal _ _ _ _ T). Qed.
Lemma cb_nib_never_normal {F}(s t:state 64 F):evaluate(cb_nib,s)<>(None,t).
Proof.
intro E;unfold cb_nib in E;destruct(normal_binding_route _ _ _ _ _ _ _ E)as(en & last & _ & R & _).
destruct(seq_done _ _ _ _ R)as(u & _ & R2);destruct(seq_done _ _ _ _ R2)as(u2 & _ & R3);exact(cb_cat_never_normal _ _ R3).
Qed.
Lemma cb_one_never_normal {F}(s t:state 64 F):evaluate(cb_one,s)<>(None,t).
Proof.
intro E;unfold cb_one in E;destruct(normal_decl _ _ _ _ _ _ E)as(v & u & _ & R & _);destruct(normal_decl _ _ _ _ _ _ R)as(v2 & u2 & _ & R2 & _).
destruct(seq_done _ _ _ _ R2)as(u3 & _ & R3);exact(cb_nib_never_normal _ _ R3).
Qed.
Lemma cb_zero_never_normal {F}(s t:state 64 F):evaluate(cb_zero,s)<>(None,t).
Proof. intro E;unfold cb_zero in E;destruct(seq_done _ _ _ _ E)as(u & _ & T);exact(tail_never_normal _ _ _ _ T). Qed.
Lemma scan_no_return {F}(a b:state 64 F) w:evaluate(collapse_scan,a)<>(Some(panSem.Return w),b).
Proof. intro R;assert(Ft:ordinary_with_bytes collapse_scan=true)by(vm_compute;reflexivity);pose proof(byte_flow_sound collapse_scan Ft _ _ _ R)as Q;exact Q. Qed.
 
Theorem witness_collapse {F}(start s t:state 64 F) h hp out sec live kinds lo node ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn__collapse_branch)s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->path_fresh_floor lo<=w2n hp ->
live node ->kinds node=branch_block ->has_word s(strlit "node")node ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn__collapse_branch,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\del_grown s t h hp out sec live kinds lo r /\(r=node \/w2n hp<=w2n r).
Proof.
intros M B At Pool Paths Lo In Kn Nd Lim Run.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
rewrite cb_shape in Run,At;unfold cb_body in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Ix0:has_word entry(strlit "idx")(n2w 0))by(unfold entry;apply bind_other;[discriminate|apply bind_same]).
assert(I0:has_word entry(strlit "i")(n2w 0))by(unfold entry;apply bind_same).
assert(Nd0:has_word entry(strlit "node")node)
by(unfold entry;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|exact Nd]]]).
destruct(seq_return_after _ _ _ _ _(fun a b w=>scan_no_return a b w)Run)as(m & Sc & Rest).
assert(Z16:(0:N)<=16)by lia.
assert(Z16':(0:N)<16)by lia.
destruct(collapse_scan_idx entry m 0 Z16 I0(ex_intro _ 0(conj Z16' Ix0))Sc)as(j & J & IxM).
pose proof(read_only_sound no_reads(@no_reads_sound F)collapse_scan eq_refl entry m None C Sc)as Obs.
assert(MemM:memory m=memory s)by exact(f_equal fst Obs).
assert(GlM:globals m=globals s)by exact(f_equal snd Obs).
destruct(evaluate_invariants _ _ _ _ Sc)as(DmM & _ & BeM & _).
assert(NdM:has_word m(strlit "node")node).
{ unfold has_word;rewrite(framed_sound(strlit "node")collapse_scan eq_refl _ _ _ Sc Logic.I);exact Nd0. }
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Sc))as AtR.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(vv & u & Ev & Body & ->).
destruct(load_word_eval m(strlit "node")node 168 vv NdM Ev)as(vl & -> & Mvl).
pose proof(reached_child _ _ _ _ _ _ AtR(dec_run _ _ _ _ m _ Ev eq_refl))as AtB.
set(m1:=set_var(strlit "vl")(ValWord vl)m)in *.
assert(Step0:del_step s m1 h hp out sec live kinds lo hp live kinds).
{ apply(del_step_same s m1 h hp out sec live kinds lo);[exact MemM|exact GlM|change(memaddrs m=memaddrs s);rewrite DmM;reflexivity|change(be m=be s);rewrite BeM;reflexivity|exact Pool|exact Paths|exact Lim]. }
pose proof Step0 as(P1 & Q1 & _).
assert(Nd1:has_word m1(strlit "node")node)by(unfold m1;apply bind_other;[discriminate|exact NdM]).
assert(Ix1:has_word m1(strlit "idx")(n2w j))by(unfold m1;apply bind_other;[discriminate|exact IxM]).
assert(Vl1:has_word m1(strlit "vl")vl)by(unfold m1;apply bind_same).
assert(C1:code m1=guest_table)by(change(code m=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Sc);exact C).
unfold cb_rest in Body,AtB.
destruct(guard_cases _ _ _ m1 u ret Body)as[(G0 & Body2)|(w & Gw & Nw & [Zr|(u0 & Zn & _)])].
- pose proof(reached_child _ _ _ _ _ _ AtB(seq_right_run _ _ _ _(guard_skip_run _ _ m1 G0)))as AtS.
destruct(guard_cases _ _ _ m1 u ret Body2)as[(G1 & Ret)|(w1 & Gw1 & Nw1 & [One|(u0 & On & _)])].
+ destruct(encoding_return m1 u(lv "node")node ret Nd1 Ret)as(-> & ->).
exists node;split;[reflexivity|split;[|now left]].
exists hp,live,kinds;split;[|right;exact In].
exact(del_step_trans s m1 _ h hp out sec live kinds lo hp live kinds hp live kinds Step0
(del_step_same m1 _ h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl P1 Q1 Lim)).
+ pose proof(reached_child _ _ _ _ _ _ AtS(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ m1 _ Gw1))as AtO.
assert(Tk:negb(bool_decide(w1=n2w 0))=true)by(destruct(bool_decide(w1=n2w 0))eqn:X;[apply(proj1(bool_decide_spec _))in X;contradiction|reflexivity]).
cbn in AtO;rewrite Tk in AtO.
destruct(witness_cb_one start m1 u h hp out sec live kinds lo node j ret M B AtO P1 Q1 Lo In Kn J Ix1 Nd1 One)as(r & -> & (h2 & m2 & k2 & St2 & L2) & Ge).
exists r;split;[reflexivity|split;[|right;exact Ge]].
exists h2,m2,k2;split;[exact(del_step_trans s m1 u h hp out sec live kinds lo hp live kinds h2 m2 k2 Step0 St2)|exact L2].
+ exfalso;exact(cb_one_never_normal _ _ On).
-  
pose proof(reached_child _ _ _ _ _ _ AtB(seq_left_run _ _ _))as AtI.
pose proof(reached_child _ _ _ _ _ _ AtI(branch_run _ _ _ m1 _ Gw))as AtZ.
assert(Tk:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply(proj1(bool_decide_spec _))in X;contradiction|reflexivity]).
cbn in AtZ;rewrite Tk in AtZ.
unfold cb_zero in Zr,AtZ.
destruct(mpt_guard_ret _ _ _ m1 u ret C1 Zr)as(Gv & Tl).
pose proof(reached_child _ _ _ _ _ _ AtZ(seq_right_run _ _ _ _(guard_skip_run _ _ m1 Gv)))as AtT.
pose proof P1 as(_ & _ & _ & _ & _ & _ & _ & _ & Mem1 & _).
pose proof(pool_value_setter h hp kinds live(memory m1)node 160 Mem1 In ltac:(rewrite Kn;reflexivity))as V0.
change(160+8)with 168 in V0;change(memory m1)with(memory m)in V0;rewrite Mvl in V0;cbn[theWord]in V0.
assert(Ks0:witness_key_slice m1(w2n hp)lo live kinds node(n2w 0)).
{ split;[now left|split;[intros x(i & I & _);change(w2n(@n2w 64 0))with 0 in I;lia|intros x(i & I & _);change(w2n(@n2w 64 0))with 0 in I;lia]]. }
assert(ArgsZ:forall vs,extra.OPT_MMAP(eval m1)[lv "node";panLang.Const(n2w 0);ln "node" 160;lv "vl"]=Some vs ->
vs=[ValWord node;ValWord(n2w 0);ValWord(theWord(memory m(node+n2w 160)%w));ValWord vl]).
{ intros vs A;cbn[extra.OPT_MMAP eval lv]in A;rewrite Nd1,Vl1 in A.
destruct(eval m1(ln "node" 160))as[y|]eqn:E1;[|discriminate A].
cbv beta iota in A;injection A as <-.
destruct(load_word_eval m1(strlit "node")node 160 y Nd1 E1)as(y' & -> & My).
change(memory m1)with(memory m)in My;rewrite My;reflexivity. }
destruct(tail_new_leaf start m1 u h hp out sec live kinds lo _ node(n2w 0)_ vl ret M B AtT P1 Q1 V0 Ks0 ArgsZ Tl)as(-> & Step).
exists hp;split;[reflexivity|split;[|right;lia]].
exists(heap_next hp(n2w 64)),(fun x=>live x \/x=hp),(extended_kind kinds hp leaf_block);split;[|right;right;reflexivity].
exact(del_step_trans s m1 u h hp out sec live kinds lo hp live kinds _ _ _ Step0 Step).
- exfalso;exact(cb_zero_never_normal _ _ Zn).
Qed.
End QKU.

Module QcMX.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD QAw Qom QaM4 QsH QIk QOK Qanf.
Import Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL QaQu Qa6 Qbfk QaWs Qu6 Qad.
Import Q5h QUk Qbho Qa96 Qbmk.
Import Qab2 Qvp Qje Q0W Qer.
Import Qbml QaiD QkM QpJ Qs4 Qatc QeB Qbje QacM Qln Qa4d Qa6M Qats QaY6 Qbfj QakJ QaC QaB QeR.
Import Qbu1 Qbyg Qbjw Qbmj QbQ QhJ Quu QaZ.
Import Q5I Q3Q Ql0 Qme Qab QU Qarb Qau QxY.
Import SourceSemantics.
Import Qbyh QaiD Qff Qaez QaZ QaB Qba QacM QcR Qa1E QciX Qb89 Qb88 Qnt QaC QcB Qat QZ QaT Qyp Qcs Qau QaI QU QciY QKU Qa8 Qbml QaM Qbmh Qasg Qyq Qash Qi5 Qer QIt QiY.

 
Inductive dl_frame := DExt(seg sl:word 64) |DBranch(idx:N).
Fixpoint dl_stack(m:word_heap)(top:word 64)(fs:list(word 64*dl_frame)):Prop:=
match fs with
|[]=>top=n2w 0
|(n,f)::rest=>top<>n2w 0 /\scratchStart<=w2n top /\w2n top+40<=scratchEnd /\m(top+n2w 8)%w=panSem.Word n /\
(match f with
|DExt seg sl=>m(top+n2w 16)%w=panSem.Word(n2w 2) /\m(top+n2w 24)%w=panSem.Word seg /\m(top+n2w 32)%w=panSem.Word sl
|DBranch i=>m(top+n2w 16)%w=panSem.Word(n2w 3) /\m(top+n2w 32)%w=panSem.Word(n2w i) /\i<16 end) /\
exists prev,m top=panSem.Word prev /\dl_stack m prev rest end.
Fixpoint dl_ok {F}(s:state 64 F)(hp hp0:word 64)(live:word 64->Prop) kinds lo(fs:list(word 64*dl_frame)):Prop:=
match fs with
|[]=>True
|(n,f)::rest=>live n /\n<>n2w 0 /\w2n n+8<=w2n hp0 /\
(match f with DExt seg sl=>kinds n=extension_block /\witness_key_slice s(w2n hp)lo live kinds seg sl |DBranch _=>kinds n=branch_block end) /\
(match rest with []=>True |(n',_)::_=>n'<>n end) /\dl_ok s hp hp0 live kinds lo rest end.
Definition top_res_ok(fs:list(word 64*dl_frame))(res:word 64):=match fs with []=>True |(n,_)::_=>res<>n end.
Lemma dl_stack_keep(m m':word_heap) top fs:(forall a,scratchStart<=w2n a ->m' a=m a) ->dl_stack m top fs ->dl_stack m' top fs.
Proof.
intros Keep;revert top;induction fs as[|(n,f)rest IH];intros top S;[exact S|].
destruct S as(Nz & Lo & Hi & N8 & Fr & prev & Pv & R).
assert(Off:forall o,o<40 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(K:forall o,o<40 ->m'(top+n2w o)%w=m(top+n2w o)%w)by(intros o O;apply Keep;rewrite Off by exact O;lia).
split;[exact Nz|split;[exact Lo|split;[exact Hi|split;[rewrite K by lia;exact N8|split]]]].
- destruct f;rewrite !K by lia;exact Fr.
- exists prev;split;[rewrite Keep by lia;exact Pv|exact(IH prev R)].
Qed.
Lemma dl_ok_step {F}(s t:state 64 F) h hp out sec live kinds lo hp' more ks hp0 fs:
del_step s t h hp out sec live kinds lo hp' more ks ->dl_ok s hp hp0 live kinds lo fs ->dl_ok t hp' hp0 more ks lo fs.
Proof.
intros(_ & _ & _ & _ & Same & Ks & _);induction fs as[|(n,f)rest IH];intros D;[exact Logic.I|].
destruct D as(In & Nz & Lo & Fk & Adj & R);destruct(Same n In)as(Mn & Kn).
split;[exact Mn|split;[exact Nz|split;[exact Lo|split;[|split;[exact Adj|exact(IH R)]]]]].
destruct f as[seg sl|i];[rewrite Kn;exact(conj(proj1 Fk)(Ks _ _(proj2 Fk)))|rewrite Kn;exact Fk].
Qed.
Lemma cmp_const_eval {F}(s:state 64 F) e c w:eval s(Cmp asm.Equal e(panLang.Const c))=Some(ValWord w) ->
exists v,eval s e=Some(ValWord v) /\w=(if bool_decide(v=c) then n2w 1 else n2w 0).
Proof.
intros E;cbn[eval]in E;destruct(eval s e)as[[[v]| |]|];cbn in E;try discriminate E.
injection E as <-;exists v;split;[reflexivity|reflexivity].
Qed.
 
Theorem unwind_ext_step {F}(start s1 s2:state 64 F) h hp out sec live kinds lo top n seg sl res:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ext_finish s1 ->
witness_pool_at s1 h hp out sec live kinds ->witness_paths s1(w2n hp)lo live kinds ->path_fresh_floor lo<=w2n hp ->w2n hp<=w2n heap_limit ->
live n ->kinds n=extension_block ->witness_key_slice s1(w2n hp)lo live kinds seg sl ->live_child live res ->res<>n ->
has_word s1(strlit "fnode")n ->has_word s1 top_key top ->has_word s1(strlit "res")res ->
memory s1(top+n2w 24)%w=panSem.Word seg ->memory s1(top+n2w 32)%w=panSem.Word sl ->
evaluate(ext_finish,s1)=(None,s2) ->
exists r hp' more ks,del_step s1 s2 h hp out sec live kinds lo hp' more ks /\live_child more r /\(r=n2w 0 \/r=n \/w2n hp<=w2n r) /\
has_word s2(strlit "res")r /\(forall k w,k<>strlit "res" ->has_word s1 k w ->has_word s2 k w).
Proof.
intros M B At Pool Paths Lo Lim In Kn Ks Lr Ne Fn Tp Rs M24 M32 Run.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
unfold ext_finish,result_call in Run,At.
destruct(assignment_call _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & Args & Look & Call & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s1))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact Run]]]. }
unfold ext_args in Args;cbn[extra.OPT_MMAP]in Args.
assert(EF:eval s1(named "fnode")=Some(ValWord n))by exact Fn.
assert(ER:eval s1(named "res")=Some(ValWord res))by exact Rs.
rewrite EF,ER in Args.
destruct(eval s1(panLang.Load One(increment top_key(n2w 24))))as[v24|]eqn:E24;[|discriminate Args].
destruct(eval s1 saved_slot)as[v32|]eqn:E32;[|discriminate Args].
cbv beta iota in Args;injection Args as <-.
unfold increment in E24;destruct(load_word_eval s1 top_key top 24 v24 Tp E24)as(w24 & -> & W24);rewrite M24 in W24;injection W24 as <-.
unfold saved_slot,increment in E32;destruct(load_word_eval s1 top_key top 32 v32 Tp E32)as(w32 & -> & W32);rewrite M32 in W32;injection W32 as <-.
assert(D:FLOOKUP guest_table(strlit "_delete_ext_finish")=Some([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(function_body guestFn__delete_ext_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Hw:has_word callee(strlit "node")n /\has_word callee(strlit "seg")seg /\has_word callee(strlit "sl")sl /\has_word callee(strlit "nc")res).
{ unfold callee,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(H1 & H2 & H3 & H4).
destruct(witness_ext_finish start callee z h hp out sec live kinds lo n seg sl res v M B Visit Pool Paths Lo In Kn Lr Ne Ks H1 H2 H3 H4 Lim Call)
as(r & -> & (hp' & more & ks & Step & Lc) & Rr).
exists r,hp',more,ks;split;[exact Step|split;[exact Lc|split;[exact Rr|split;[apply bind_same|]]]].
intros k w X W;apply bind_other;[congruence|exact W].
Qed.
 
Theorem unwind_branch_step {F}(start s1 s2:state 64 F) h hp out sec live kinds lo top n i res:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start branch_finish s1 ->
witness_pool_at s1 h hp out sec live kinds ->witness_paths s1(w2n hp)lo live kinds ->path_fresh_floor lo<=w2n hp ->w2n hp<=w2n heap_limit ->
live n ->kinds n=branch_block ->i<16 ->live_child live res ->res<>n ->
has_word s1(strlit "fnode")n ->has_word s1 top_key top ->has_word s1(strlit "res")res ->memory s1(top+n2w 32)%w=panSem.Word(n2w i) ->
evaluate(branch_finish,s1)=(None,s2) ->
exists r hp' more ks,del_step s1 s2 h hp out sec live kinds lo hp' more ks /\live_child more r /\(r=n \/w2n hp<=w2n r) /\
has_word s2(strlit "res")r /\(forall k w,k<>strlit "res" ->has_word s1 k w ->has_word s2 k w).
Proof.
intros M B At Pool Paths Lo Lim In Kn I Lr Ne Fn Tp Rs M32 Run.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
unfold branch_finish in Run,At.
destruct(seq_done _ _ _ _ Run)as(s3 & St & Col).
assert(ES:eval s1 saved_slot=Some(ValWord(n2w i))).
{ destruct(eval s1 saved_slot)as[sv|]eqn:E0.
- unfold saved_slot,increment in E0;destruct(load_word_eval s1 top_key top 32 sv Tp E0)as(w & -> & W);rewrite M32 in W;injection W as ->;reflexivity.
- exfalso;assert(EA:eval s1 delete_child_addr=None).
{ unfold delete_child_addr;cbn[eval extra.OPT_MMAP];rewrite Fn,E0;reflexivity. }
unfold delete_child_store in St;rewrite evaluate_eqn in St;cbn[evaluate_body]in St;rewrite EA in St;discriminate St. }
pose proof(slot_expr_address s1(strlit "fnode")saved_slot n i Fn ES)as A0.
destruct(stored_word s1 s3 delete_child_addr(Var Local(strlit "res"))(slot_address n i)res A0 Rs St)as(_ & Cell & Away).
destruct(store_keeps_bindings _ _ _ _ St)as(Loc & Gl).
destruct(evaluate_invariants _ _ _ _ St)as(D3 & _ & B3 & _).
assert(MemT:forall a,memory s3 a=if decide(a=slot_address n i) then panSem.Word res else memory s1 a).
{ intros a;destruct(decide _)as[->|Na];[exact Cell|exact(Away a Na)]. }
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF.
assert(Os:w2n(slot_address n i)=w2n n+(32+i*8))by(unfold slot_address;apply frame_slot_offset;lia).
assert(Chg:forall a,memory s3 a<>memory s1 a ->live_node_cell live kinds a).
{ intros a X;rewrite MemT in X;destruct(decide _)as[->|_];[|contradiction].
exists n;split;[exact In|rewrite Kn,Os;cbn[trie_block_bytes];lia]. }
assert(Step1:del_step s1 s3 h hp out sec live kinds lo hp live kinds).
{ split;[|split;[|split;[lia|split;[intros q Q;now left|split;[intros q Q;auto|split;[|split;[|split;[exact D3|split;[exact B3|exact Lim]]]]]]]]].
- apply(witness_pool_transfer s1 s3 h hp out sec live kinds Pool Gl).
+ exact(witness_memory_branch_slot h hp kinds live n i res(memory s1)(memory s3)Blocks In Kn I Lr Ne Mem MemT).
+ apply Away;unfold slot_address;intro E0;apply(handle_word_apart h hp n kinds live(32+i*8)Blocks In(Ap n In)Room);[rewrite Kn;cbn[trie_block_bytes];lia|exact E0].
- apply(witness_paths_node_writes s1 s3 hp n lo live kinds[32+i*8]Blocks In);[|exact D3|exact B3| |exact Paths].
+ intros o[<-|[]];rewrite Kn;split;[cbn[trie_block_bytes];lia|intros[E0|E0];discriminate E0].
+ intros a Ch;rewrite MemT in Ch;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction].
- intros k0 l0 S0;exact(witness_key_slice_writes s1 s3(w2n hp)lo live kinds k0 l0 HpL D3 B3(fun a X=>or_introl(Chg a X))S0).
- constructor;[intros a A;apply Away;intro E0;subst a;lia|].
intros a _ Clear;destruct(decide(memory s3 a=memory s1 a))as[Yes|No];[exact Yes|exact(False_rect _ (Clear(Chg a No)))]. }
pose proof Step1 as(P3 & Q3 & _).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ St))as AtC.
unfold result_call in Col,AtC.
destruct(assignment_call _ _ _ _ _ Col)as(vs & pc & ls & rt & v & z & Args & Look & Call & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s3))).
{ eapply reached_child;[exact AtC|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact Col]]]. }
assert(Fn3:has_word s3(strlit "fnode")n)by(unfold has_word;rewrite Loc;exact Fn).
cbn[extra.OPT_MMAP eval named]in Args;rewrite Fn3 in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_collapse_branch")=Some([(strlit "node",One)],(function_body guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
assert(C3:code s3=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ St);exact C).
unfold lookup_code in Look;rewrite C3,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(H1:has_word callee(strlit "node")n).
{ unfold callee,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(witness_collapse start callee z h hp out sec live kinds lo n v M B Visit P3 Q3 Lo In Kn H1 Lim Call)
as(r & -> & (hp' & more & ks & Step2 & Lc) & Rr).
exists r,hp',more,ks;split;[exact(del_step_trans s1 s3 _ h hp out sec live kinds lo hp live kinds hp' more ks Step1 Step2)|].
split;[exact Lc|split;[exact Rr|split;[apply bind_same|]]].
intros k w X W;apply bind_other;[congruence|unfold has_word in *;cbn[set_locals locals];rewrite Loc;exact W].
Qed.
Lemma ne0_guard {F}(s:state 64 F) k w:has_word s k w ->
eval s(Cmp asm.NotEqual(Var Local k)(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(w=n2w 0) then n2w 0 else n2w 1)).
Proof. intros H;cbn[eval];rewrite H;cbn;destruct(bool_decide(w=n2w 0));reflexivity. Qed.
 
Theorem witness_unwind_row {F}(start s t:state 64 F) h hp out sec live kinds lo hp0 top fs res:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start erase_unwind s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->path_fresh_floor lo<=w2n hp ->w2n hp0<=w2n hp ->w2n hp<=w2n heap_limit ->
has_word s top_key top ->has_word s(strlit "res")res ->dl_stack(memory s)top fs ->top<>n2w 0 ->dl_ok s hp hp0 live kinds lo fs ->
live_child live res ->top_res_ok fs res ->
evaluate(erase_unwind,s)=(None,t) ->
exists hp' more ks top' fs' res',del_step s t h hp out sec live kinds lo hp' more ks /\has_word t top_key top' /\has_word t(strlit "res")res' /\
dl_stack(memory t)top' fs' /\dl_ok t hp' hp0 more ks lo fs' /\live_child more res' /\top_res_ok fs' res' /\(length fs'<length fs)%nat /\
(forall k w,k<>top_key ->k<>strlit "res" ->k<>strlit "fnode" ->has_word s k w ->has_word t k w).
Proof.
intros M B At Pool Paths Lo H0 Lim Tp Rs St Nz Ok Lr Tr Run.
destruct fs as[|(n,f)rest];[cbn in St;contradiction|].
destruct St as(_ & SLo & SHi & N8 & Fr & prev & Pv & Rest).
destruct Ok as(In & Nn & NLo & Fk & Adj & OkR).
cbn in Tr.
assert(HLs:w2n heap_limit=scratchStart)by(vm_compute;reflexivity).
rewrite unwind_code in Run,At.
destruct(normal_decl _ _ _ _ _ _ Run)as(vf & u & Ef & Body & ->).
unfold unwind_node,increment in Ef;destruct(load_word_eval s top_key top 8 vf Tp Ef)as(w8 & -> & W8);rewrite N8 in W8;injection W8 as <-.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ef eq_refl))as At1.
set(s1:=set_var(strlit "fnode")(ValWord n)s)in *.
assert(W1:forall k0 w0,k0<>strlit "fnode" ->has_word s k0 w0 ->has_word s1 k0 w0)by(intros k0 w0 X W;unfold s1;apply bind_other;[congruence|exact W]).
assert(Fn1:has_word s1(strlit "fnode")n)by apply bind_same.
assert(Tp1:has_word s1 top_key top)by(apply W1;[discriminate|exact Tp]).
assert(Rs1:has_word s1(strlit "res")res)by(apply W1;[discriminate|exact Rs]).
destruct(seq_done _ _ _ _ Body)as(s2 & Fin & Pop).
pose proof(reached_child _ _ _ _ _ _ At1(seq_left_run _ _ _))as AtF.
rewrite unwind_branches in Fin,AtF.
destruct(eval s1 frame_kind_guard)as[[[gw]| |]|]eqn:G;
try(rewrite(evaluate_eqn(If _ _ _))in Fin;cbn[evaluate_body]in Fin;rewrite G in Fin;discriminate Fin).
destruct(cmp_const_eval s1 _ _ _ G)as(v16 & E16 & ->).
destruct(load_word_eval s1 top_key top 16(ValWord v16)Tp1 E16)as(w16 & Ew & W16);injection Ew as <-.
 
assert(Post:exists r hp' more ks,del_step s1 s2 h hp out sec live kinds lo hp' more ks /\live_child more r /\(r=n2w 0 \/r=n \/w2n hp<=w2n r) /\
has_word s2(strlit "res")r /\(forall k w,k<>strlit "res" ->has_word s1 k w ->has_word s2 k w)).
{ destruct f as[seg sl|i].
- destruct Fr as(T16 & T24 & T32);change(memory s1)with(memory s)in W16;rewrite T16 in W16;injection W16 as <-.
destruct Fk as(Ke & Ks).
assert(G1:eval s1 frame_kind_guard=Some(ValWord(n2w 1)))by(rewrite G;vm_compute;reflexivity).
rewrite take_true in Fin by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtF(branch_run _ _ _ s1 _ G1))as AtE;cbn in AtE.
exact(unwind_ext_step start s1 s2 h hp out sec live kinds lo top n seg sl res M B AtE Pool Paths Lo Lim In Ke Ks Lr Tr Fn1 Tp1 Rs1 T24 T32 Fin).
- destruct Fr as(T16 & T32 & I);change(memory s1)with(memory s)in W16;rewrite T16 in W16;injection W16 as <-.
assert(G0:eval s1 frame_kind_guard=Some(ValWord(n2w 0)))by(rewrite G;vm_compute;reflexivity).
rewrite take_false in Fin by exact G0.
pose proof(reached_child _ _ _ _ _ _ AtF(branch_run _ _ _ s1 _ G0))as AtBr;cbn in AtBr.
destruct(unwind_branch_step start s1 s2 h hp out sec live kinds lo top n i res M B AtBr Pool Paths Lo Lim In Fk I Lr Tr Fn1 Tp1 Rs1 T32 Fin)
as(r & hp' & more & ks & Step & Lc & Rr & R2 & K2).
exists r,hp',more,ks;split;[exact Step|split;[exact Lc|split;[destruct Rr as[E|E];[right;left;exact E|right;right;exact E]|split;[exact R2|exact K2]]]]. }
destruct Post as(r & hp' & more & ks & Step & Lc & Rr & R2 & K2).
pose proof Step as(P2 & Q2 & G' & _ & Same & _ & Above & _ & _ & Lim').
 
assert(Tp2:has_word s2 top_key top)by(apply K2;[discriminate|exact Tp1]).
unfold unwind_pop in Pop.
destruct(QaF5.assigned_value _ _ _ _ Pop)as(vp & Ep & ->).
unfold increment in Ep;destruct(load_word_eval s2 top_key top 0 vp Tp2 Ep)as(w0 & -> & W0).
rewrite(proj1 WORD_ADD_0)in W0.
assert(Keep:forall a,scratchStart<=w2n a ->memory s2 a=memory s a)by(intros a A;rewrite (deletion_above Above a) by lia;reflexivity).
rewrite Keep in W0 by lia;rewrite Pv in W0;injection W0 as <-.
exists hp',more,ks,prev,rest,r.
split;[exact Step|].
split;[apply leave_word;[discriminate|apply bind_same]|].
split;[apply leave_word;[discriminate|apply bind_other;[discriminate|exact R2]]|].
split;[exact(dl_stack_keep(memory s)(memory s2)prev rest Keep Rest)|].
split.
{ pose proof(dl_ok_step s s1 h hp out sec live kinds lo hp live kinds hp0 rest(del_step_same s s1 h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)OkR)as O1.
pose proof(dl_ok_step s1 s2 h hp out sec live kinds lo hp' more ks hp0 rest Step O1)as O2.
exact(dl_ok_step s2(leave_local s(set_var top_key(ValWord prev)s2)(strlit "fnode"))h hp' out sec more ks lo hp' more ks hp0 rest
(del_step_same s2 _ h hp' out sec more ks lo eq_refl eq_refl eq_refl eq_refl P2 Q2 Lim')O2). }
split;[exact Lc|split;[|split;[cbn;lia|]]].
- destruct rest as[|(n',f')rest'];[exact Logic.I|cbn].
destruct OkR as(_ & Nn' & Lo' & _).
intro E0;subst r;destruct Rr as[Z|[Z|Z]];[exact(Nn' Z)|exact(Adj Z)|lia].
- intros k w X1 X2 X3 W;apply leave_word;[congruence|apply bind_other;[congruence|apply K2;[exact X2|apply W1;[exact X3|exact W]]]].
Qed.
 
Theorem witness_unwind_loop {F}(start:state 64 F) h out sec lo hp0:
mapped start ->base_addr start=n2w sourceBase ->
forall s t hp live kinds top fs res,reached QG.entry_call start(While stack_guard erase_unwind)s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->path_fresh_floor lo<=w2n hp ->w2n hp0<=w2n hp ->w2n hp<=w2n heap_limit ->
has_word s top_key top ->has_word s(strlit "res")res ->dl_stack(memory s)top fs ->dl_ok s hp hp0 live kinds lo fs ->
live_child live res ->top_res_ok fs res ->
evaluate(While stack_guard erase_unwind,s)=(None,t) ->
exists hp' more ks r,del_step s t h hp out sec live kinds lo hp' more ks /\has_word t(strlit "res")r /\live_child more r /\
(forall k w,k<>top_key ->k<>strlit "res" ->k<>strlit "fnode" ->has_word s k w ->has_word t k w).
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp live kinds top fs res At Pool Paths Lo H0 Lim Tp Rs St Ok Lr Tr E.
pose proof(ne0_guard s _ _ Tp)as G.
destruct(bool_decide(top=n2w 0))eqn:Z.
-  
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;change(eval s stack_guard)with(eval s(Cmp asm.NotEqual(Var Local top_key)(panLang.Const(n2w 0))))in E.
rewrite G in E;injection E as <-.
exists hp,live,kinds,res;split;[exact(del_step_same s s h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)|].
split;[exact Rs|split;[exact Lr|intros k w _ _ _ W;exact W]].
- assert(Nz:top<>n2w 0)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
assert(G1:eval s stack_guard=Some(ValWord(n2w 1)))by exact G.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G1 in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(erase_unwind,dec_clock s))as[[o|]u]eqn:Row.
+ assert(Q:ordinary_with_bytes erase_unwind=true)by(vm_compute;reflexivity).
pose proof(byte_flow_sound erase_unwind Q _ _ _ Row)as Qo;destruct o;try contradiction;discriminate E.
+ assert(Site:reached QG.entry_call start erase_unwind(dec_clock s))
by(eapply reached_child;[exact At|eapply while_body_run;[exact G1|discriminate|exact C]]).
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
destruct(witness_unwind_row start(dec_clock s)u h hp out sec live kinds lo hp0 top fs res M B Site Pool Paths Lo H0 Lim Tp Rs St Nz
(dl_ok_step s(dec_clock s)h hp out sec live kinds lo hp live kinds hp0 fs(del_step_same s(dec_clock s)h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)Ok)Lr Tr Row)
as(hp1 & m1 & k1 & top1 & fs1 & res1 & Step1 & Tp1 & Rs1 & St1 & Ok1 & Lr1 & Tr1 & _ & K1).
pose proof Step1 as(P1 & Q1 & G1' & _ & _ & _ & _ & _ & _ & Lim1).
assert(Next:reached QG.entry_call start(While stack_guard erase_unwind)u)
by(eapply reached_child;[exact At|eapply while_next_run;[exact G1|discriminate|exact C|exact Row|auto]]).
destruct(IH(clock u)ltac:(lia)u eq_refl t hp1 m1 k1 top1 fs1 res1 Next P1 Q1 ltac:(lia)ltac:(lia)Lim1 Tp1 Rs1 St1 Ok1 Lr1 Tr1 E)
as(hp2 & m2 & k2 & r & Step2 & R2 & L2 & K2).
exists hp2,m2,k2,r;split;[exact(del_step_trans s u t h hp out sec live kinds lo hp1 m1 k1 hp2 m2 k2 Step1 Step2)|].
split;[exact R2|split;[exact L2|intros k w X1 X2 X3 W;exact(K2 k w X1 X2 X3(K1 k w X1 X2 X3 W))]].
Qed.
End QcMX.

Module Qa8h.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD QAw Qom QaM4 QsH QIk QOK Qanf.
Import Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL QaQu Qa6 Qbfk QaWs Qu6 Qad.
Import Q5h QUk Qbho Qa96 Qbmk.
Import Qab2 Qvp Qje Q0W Qer.
Import Qbml QaiD QkM QpJ Qs4 Qatc QeB Qbje QacM Qln Qa4d Qa6M Qats QaY6 Qbfj QakJ QaC QaB QeR.
Import Qbu1 Qbyg Qbjw Qbmj QbQ QhJ Quu QaZ.
Import Q5I Q3Q Ql0 Qme Qab QU Qarb Qau QxY.
Import SourceSemantics.
Import Qbyh QaiD Qff Qaez QaZ QaB Qba QacM QcR Qa1E QciX Qb89 Qb88 Qnt QaC QcB Qat QZ QaT Qyp Qcs Qau QaI QU QciY QKU Qa8 Qbml QaM Qbmh Qasg Qyq Qash Qi5 Qer QIt QiY QcMX Qeh QwN Qhi Qnr Qa6.

Definition push_tail_ext:prog 64:=Seq(Assign Local top_key(lv "fr"))(Seq(Assign Local(strlit "node")(panLang.Load One(Op asm.Add[lv "node";panLang.Const(n2w 48)])))
(Seq(Assign Local(strlit "level")(Op asm.Add[lv "level";lv "sl"]))(Assign Local(strlit "go")(panLang.Const(n2w 1))))).
Definition push_body_ext:prog 64:=Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 0)])(lv "top"))
(Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 8)])(lv "node"))(Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 16)])(panLang.Const(n2w 2)))
(Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 24)])(lv "seg"))(Seq(panLang.Store(Op asm.Add[lv "fr";panLang.Const(n2w 32)])(lv "sl"))push_tail_ext)))).
Lemma push_ext_shape:deletion_push_body(strlit "fr")=push_body_ext.
Proof. vm_compute;reflexivity. Qed.
Definition push_tail_br:prog 64:=Seq(Assign Local top_key(lv "fr2"))(Seq(Assign Local(strlit "node")(panLang.Load One(slot_expr(strlit "node")(lv "idx"))))
(Seq(Assign Local(strlit "level")(Op asm.Add[lv "level";panLang.Const(n2w 1)]))(Assign Local(strlit "go")(panLang.Const(n2w 1))))).
Definition push_body_br:prog 64:=Seq(panLang.Store(Op asm.Add[lv "fr2";panLang.Const(n2w 0)])(lv "top"))
(Seq(panLang.Store(Op asm.Add[lv "fr2";panLang.Const(n2w 8)])(lv "node"))(Seq(panLang.Store(Op asm.Add[lv "fr2";panLang.Const(n2w 16)])(panLang.Const(n2w 3)))
(Seq(panLang.Store(Op asm.Add[lv "fr2";panLang.Const(n2w 32)])(lv "idx"))push_tail_br))).
Lemma push_br_shape:deletion_push_body(strlit "fr2")=push_body_br.
Proof. vm_compute;reflexivity. Qed.
Import QgP.
 
Theorem witness_push_ext {F}(s t:state 64 F) sp fp qs node seg sl level:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
0<w2n fp<=w2n sp ->has_word s top_key(parent_of qs) ->deletion_stack(memory s)(w2n sp)qs ->
has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "level")level ->
w2n node+56<=w2n fp ->
evaluate(allocating_push true,s)=(None,t) ->
exists q child,has_word t top_key q /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\w2n fp<=w2n q /\w2n q+40<=w2n sp /\
deletion_stack(memory t)(w2n q)(q::qs) /\
(forall a,(forall o,o<40 ->a<>(q+n2w o)%w) ->memory t a=memory s a) /\
memory t(q+n2w 8)%w=panSem.Word node /\memory t(q+n2w 16)%w=panSem.Word(n2w 2) /\memory t(q+n2w 24)%w=panSem.Word seg /\memory t(q+n2w 32)%w=panSem.Word sl /\
memory s(node+n2w 48)%w=panSem.Word child /\has_word t(strlit "node")child /\has_word t(strlit "level")(level+sl)%w /\has_word t(strlit "go")(n2w 1) /\
(forall k w,k<>top_key ->k<>strlit "node" ->k<>strlit "level" ->k<>strlit "go" ->has_word s k w ->has_word t k w) /\
memaddrs t=memaddrs s /\be t=be s.
Proof.
intros C Sp Fp Range Top Stack Nd Sg Sl Lv Below E.
destruct(allocated_deletion_stack true s t sp fp qs C Sp Fp Range Top Stack
(conj(ex_intro _ node Nd)(ex_intro _ seg(ex_intro _ sl(conj Sg Sl))))E)as(q & Tq & Gt & Fq & Room & DS & High).
destruct(evaluate_invariants _ _ _ _ E)as(Dt & _ & Bt & _).
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & z & u & [= <-] & L & Alloc & Fill & ->).
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & P & F0 & Above & Room' & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
set(q':=scratch_base(n2w 40)sp)in *.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Fr:has_word entry(strlit "fr")q')by(unfold entry;cbn[push_key];apply bind_same).
assert(We:forall k w,k<>strlit "fr" ->has_word s k w ->has_word entry k w)by(intros k w X W;unfold entry;apply bind_other;[cbn[push_key];congruence|exact W]).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as <-.
assert(Rq:w2n q'+40<=w2n sp).
{ specialize(Room'(proj2 Range));change(w2n q'+40<=w2n sp)in Room';exact Room'. }
pose proof(w2n_lt sp)as SpL.
assert(Off:forall o,o<40 ->w2n(q'+n2w o)%w=w2n q'+o)by(intros o O;apply frame_slot_offset;lia).
assert(Nq:forall o r,o<40 ->r<40 ->o<>r ->(q'+n2w o)%w<>(q'+n2w r)%w)
by(intros o r O R Dq E0;apply(f_equal w2n)in E0;rewrite !Off in E0 by assumption;lia).
cbn[push_key]in Fill;rewrite push_ext_shape in Fill;unfold push_body_ext in Fill.
destruct(seq_done _ _ _ _ Fill)as(m1 & S1 & F1).
destruct(seq_done _ _ _ _ F1)as(m2 & S2 & F2).
destruct(seq_done _ _ _ _ F2)as(m3 & S3 & F3).
destruct(seq_done _ _ _ _ F3)as(m4 & S4 & F4).
destruct(seq_done _ _ _ _ F4)as(m5 & S5 & Tl).
destruct(store_keeps_bindings _ _ _ _ S1)as(L1 & G1).
destruct(store_keeps_bindings _ _ _ _ S2)as(L2 & G2).
destruct(store_keeps_bindings _ _ _ _ S3)as(L3 & G3).
destruct(store_keeps_bindings _ _ _ _ S4)as(L4 & G4).
destruct(store_keeps_bindings _ _ _ _ S5)as(L5 & G5).
assert(H1:forall k w,has_word entry k w ->has_word m1 k w)by(intros k w X;unfold has_word in *;rewrite L1;exact X).
assert(H2:forall k w,has_word entry k w ->has_word m2 k w)by(intros k w X;unfold has_word in *;rewrite L2,L1;exact X).
assert(H3:forall k w,has_word entry k w ->has_word m3 k w)by(intros k w X;unfold has_word in *;rewrite L3,L2,L1;exact X).
assert(H4:forall k w,has_word entry k w ->has_word m4 k w)by(intros k w X;unfold has_word in *;rewrite L4,L3,L2,L1;exact X).
assert(H5:forall k w,has_word entry k w ->has_word m5 k w)by(intros k w X;unfold has_word in *;rewrite L5,L4,L3,L2,L1;exact X).
assert(Te:has_word entry top_key(parent_of qs))by(apply We;[discriminate|exact Top]).
assert(Ne:has_word entry(strlit "node")node)by(apply We;[discriminate|exact Nd]).
assert(Se:has_word entry(strlit "seg")seg)by(apply We;[discriminate|exact Sg]).
assert(Le:has_word entry(strlit "sl")sl)by(apply We;[discriminate|exact Sl]).
assert(Ve:has_word entry(strlit "level")level)by(apply We;[discriminate|exact Lv]).
destruct(stored_word entry m1 _(lv "top")(q'+n2w 0)%w(parent_of qs)(increment_eval _ _ _(n2w 0)Fr)Te S1)as(_ & C1 & W1).
destruct(stored_word m1 m2 _(lv "node")(q'+n2w 8)%w node(increment_eval _ _ _(n2w 8)(H1 _ _ Fr))(H1 _ _ Ne)S2)as(_ & C2 & W2).
destruct(stored_word m2 m3 _(panLang.Const(n2w 2))(q'+n2w 16)%w(n2w 2)(increment_eval _ _ _(n2w 16)(H2 _ _ Fr))eq_refl S3)as(_ & C3 & W3).
destruct(stored_word m3 m4 _(lv "seg")(q'+n2w 24)%w seg(increment_eval _ _ _(n2w 24)(H3 _ _ Fr))(H3 _ _ Se)S4)as(_ & C4 & W4).
destruct(stored_word m4 m5 _(lv "sl")(q'+n2w 32)%w sl(increment_eval _ _ _(n2w 32)(H4 _ _ Fr))(H4 _ _ Le)S5)as(_ & C5 & W5).
assert(Frame:forall a,(forall o,o<40 ->a<>(q'+n2w o)%w) ->memory m5 a=memory s a).
{ intros a X;rewrite W5,W4,W3,W2,W1 by(apply X;lia);change(memory z a=memory s a);rewrite Mem;reflexivity. }
destruct(evaluate_invariants _ _ _ _ S1)as(D1 & _ & B1 & _).
unfold push_tail_ext in Tl.
destruct(seq_done _ _ _ _ Tl)as(m6 & T1 & Tl2).
rewrite(assign_from_word _ _ _ _ _(H5 _ _ Fr)T1)in Tl2.
destruct(seq_done _ _ _ _ Tl2)as(m7 & T2 & Tl3).
destruct(QaF5.assigned_value _ _ _ _ T2)as(v7 & E7 & ->).
assert(N6:has_word(set_var top_key(ValWord q')m5)(strlit "node")node)by(apply bind_other;[discriminate|exact(H5 _ _ Ne)]).
destruct(load_word_eval _(strlit "node")node 48 v7 N6 E7)as(child & -> & M48).
assert(K48:memory s(node+n2w 48)%w=panSem.Word child).
{ change(memory m5(node+n2w 48)%w=panSem.Word child)in M48;rewrite Frame in M48;[exact M48|].
pose proof(w2n_lt fp);intros o O E0;apply(f_equal w2n)in E0;rewrite Off in E0 by exact O;rewrite frame_slot_offset in E0 by lia;lia. }
destruct(seq_done _ _ _ _ Tl3)as(m8 & T3 & T4).
destruct(QaF5.assigned_value _ _ _ _ T3)as(v8 & E8 & ->).
assert(V7:has_word(set_var(strlit "node")(ValWord child)(set_var top_key(ValWord q')m5))(strlit "level")level)
by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact(H5 _ _ Ve)]]).
destruct(add_var_eval _ _ _ _ _ V7 E8)as(wsl & Esl & ->).
assert(Sl7:has_word(set_var(strlit "node")(ValWord child)(set_var top_key(ValWord q')m5))(strlit "sl")sl)
by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact(H5 _ _ Le)]]).
unfold has_word in Sl7;cbn[eval lv]in Esl;rewrite Sl7 in Esl;injection Esl as <-.
destruct(QaF5.assigned_value _ _ _ _ T4)as(v9 & E9 & ->);cbn in E9;injection E9 as <-.
assert(Qe:q=q').
{ lazymatch type of Tq with has_word ?st _ _=>assert(Tq':has_word st top_key q') end.
{ apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]]]. }
unfold has_word in Tq,Tq';rewrite Tq' in Tq;injection Tq as ->;reflexivity. }
subst q.
exists q',child;split;[exact Tq|split;[exact Gt|split;[exact Fq|split;[exact Room|split;[exact DS|]]]]].
split;[intros a X;change(memory m5 a=memory s a);exact(Frame a X)|].
split;[change(memory m5(q'+n2w 8)%w=panSem.Word node);rewrite W5,W4,W3 by(apply Nq;lia);exact C2|].
split;[change(memory m5(q'+n2w 16)%w=panSem.Word(n2w 2));rewrite W5,W4 by(apply Nq;lia);exact C3|].
split;[change(memory m5(q'+n2w 24)%w=panSem.Word seg);rewrite W5 by(apply Nq;lia);exact C4|].
split;[exact C5|split;[exact K48|]].
split;[apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]]|].
split;[apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_same]]|].
split;[apply leave_word;[discriminate|apply bind_same]|].
split;[|split;[exact Dt|exact Bt]].
intros k w X1 X2 X3 X4 W.
destruct(decide(k=strlit "fr"))as[->|Xf].
- unfold has_word in *;cbn[leave_local set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[_|Nn];[exact W|contradiction].
- apply leave_word;[cbn[push_key];congruence|].
apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|]]]].
exact(H5 _ _(We k w Xf W)).
Qed.
 
Theorem witness_push_br {F}(s t:state 64 F) sp fp qs node i level:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
0<w2n fp<=w2n sp ->has_word s top_key(parent_of qs) ->deletion_stack(memory s)(w2n sp)qs ->
has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w i) ->i<16 ->has_word s(strlit "level")level ->
w2n node+176<=w2n fp ->
evaluate(allocating_push false,s)=(None,t) ->
exists q child,has_word t top_key q /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\w2n fp<=w2n q /\w2n q+40<=w2n sp /\
deletion_stack(memory t)(w2n q)(q::qs) /\
(forall a,(forall o,o<40 ->a<>(q+n2w o)%w) ->memory t a=memory s a) /\
memory t(q+n2w 8)%w=panSem.Word node /\memory t(q+n2w 16)%w=panSem.Word(n2w 3) /\memory t(q+n2w 32)%w=panSem.Word(n2w i) /\
memory s(slot_address node i)=panSem.Word child /\has_word t(strlit "node")child /\has_word t(strlit "level")(level+n2w 1)%w /\has_word t(strlit "go")(n2w 1) /\
(forall k w,k<>top_key ->k<>strlit "node" ->k<>strlit "level" ->k<>strlit "go" ->has_word s k w ->has_word t k w) /\
memaddrs t=memaddrs s /\be t=be s.
Proof.
intros C Sp Fp Range Top Stack Nd Ix I Lv Below E.
destruct(allocated_deletion_stack false s t sp fp qs C Sp Fp Range Top Stack
(conj(ex_intro _ node Nd)(ex_intro _(n2w i)Ix))E)as(q & Tq & Gt & Fq & Room & DS & High).
destruct(evaluate_invariants _ _ _ _ E)as(Dt & _ & Bt & _).
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & z & u & [= <-] & L & Alloc & Fill & ->).
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & P & F0 & Above & Room' & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
set(q':=scratch_base(n2w 40)sp)in *.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Fr:has_word entry(strlit "fr2")q')by(unfold entry;cbn[push_key];apply bind_same).
assert(We:forall k w,k<>strlit "fr2" ->has_word s k w ->has_word entry k w)by(intros k w X W;unfold entry;apply bind_other;[cbn[push_key];congruence|exact W]).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as <-.
assert(Rq:w2n q'+40<=w2n sp).
{ specialize(Room'(proj2 Range));change(w2n q'+40<=w2n sp)in Room';exact Room'. }
pose proof(w2n_lt sp)as SpL.
assert(Off:forall o,o<40 ->w2n(q'+n2w o)%w=w2n q'+o)by(intros o O;apply frame_slot_offset;lia).
assert(Nq:forall o r,o<40 ->r<40 ->o<>r ->(q'+n2w o)%w<>(q'+n2w r)%w)
by(intros o r O R Dq E0;apply(f_equal w2n)in E0;rewrite !Off in E0 by assumption;lia).
cbn[push_key]in Fill;rewrite push_br_shape in Fill;unfold push_body_br in Fill.
destruct(seq_done _ _ _ _ Fill)as(m1 & S1 & F1).
destruct(seq_done _ _ _ _ F1)as(m2 & S2 & F2).
destruct(seq_done _ _ _ _ F2)as(m3 & S3 & F3).
destruct(seq_done _ _ _ _ F3)as(m4 & S4 & Tl).
destruct(store_keeps_bindings _ _ _ _ S1)as(L1 & G1).
destruct(store_keeps_bindings _ _ _ _ S2)as(L2 & G2).
destruct(store_keeps_bindings _ _ _ _ S3)as(L3 & G3).
destruct(store_keeps_bindings _ _ _ _ S4)as(L4 & G4).
assert(H1:forall k w,has_word entry k w ->has_word m1 k w)by(intros k w X;unfold has_word in *;rewrite L1;exact X).
assert(H2:forall k w,has_word entry k w ->has_word m2 k w)by(intros k w X;unfold has_word in *;rewrite L2,L1;exact X).
assert(H3:forall k w,has_word entry k w ->has_word m3 k w)by(intros k w X;unfold has_word in *;rewrite L3,L2,L1;exact X).
assert(H4:forall k w,has_word entry k w ->has_word m4 k w)by(intros k w X;unfold has_word in *;rewrite L4,L3,L2,L1;exact X).
assert(Te:has_word entry top_key(parent_of qs))by(apply We;[discriminate|exact Top]).
assert(Ne:has_word entry(strlit "node")node)by(apply We;[discriminate|exact Nd]).
assert(Ie:has_word entry(strlit "idx")(n2w i))by(apply We;[discriminate|exact Ix]).
assert(Ve:has_word entry(strlit "level")level)by(apply We;[discriminate|exact Lv]).
destruct(stored_word entry m1 _(lv "top")(q'+n2w 0)%w(parent_of qs)(increment_eval _ _ _(n2w 0)Fr)Te S1)as(_ & C1 & W1).
destruct(stored_word m1 m2 _(lv "node")(q'+n2w 8)%w node(increment_eval _ _ _(n2w 8)(H1 _ _ Fr))(H1 _ _ Ne)S2)as(_ & C2 & W2).
destruct(stored_word m2 m3 _(panLang.Const(n2w 3))(q'+n2w 16)%w(n2w 3)(increment_eval _ _ _(n2w 16)(H2 _ _ Fr))eq_refl S3)as(_ & C3 & W3).
destruct(stored_word m3 m4 _(lv "idx")(q'+n2w 32)%w(n2w i)(increment_eval _ _ _(n2w 32)(H3 _ _ Fr))(H3 _ _ Ie)S4)as(_ & C4 & W4).
assert(Frame:forall a,(forall o,o<40 ->a<>(q'+n2w o)%w) ->memory m4 a=memory s a).
{ intros a X;rewrite W4,W3,W2,W1 by(apply X;lia);change(memory z a=memory s a);rewrite Mem;reflexivity. }
unfold push_tail_br in Tl.
destruct(seq_done _ _ _ _ Tl)as(m6 & T1 & Tl2).
rewrite(assign_from_word _ _ _ _ _(H4 _ _ Fr)T1)in Tl2.
destruct(seq_done _ _ _ _ Tl2)as(m7 & T2 & Tl3).
destruct(QaF5.assigned_value _ _ _ _ T2)as(v7 & E7 & ->).
assert(N6:has_word(set_var top_key(ValWord q')m4)(strlit "node")node)by(apply bind_other;[discriminate|exact(H4 _ _ Ne)]).
assert(I6:has_word(set_var top_key(ValWord q')m4)(strlit "idx")(n2w i))by(apply bind_other;[discriminate|exact(H4 _ _ Ie)]).
pose proof(slot_expr_address _(strlit "node")(lv "idx")node i N6 I6)as A7.
destruct(load_scalar_word _ _ _ v7 A7 E7)as(child & -> & M7).
assert(K7:memory s(slot_address node i)=panSem.Word child).
{ change(memory m4(slot_address node i)=panSem.Word child)in M7;rewrite Frame in M7;[exact M7|].
pose proof(w2n_lt fp);intros o O E0;apply(f_equal w2n)in E0;rewrite Off in E0 by exact O;unfold slot_address in E0;rewrite frame_slot_offset in E0 by lia;lia. }
destruct(seq_done _ _ _ _ Tl3)as(m8 & T3 & T4).
destruct(QaF5.assigned_value _ _ _ _ T3)as(v8 & E8 & ->).
assert(V7:has_word(set_var(strlit "node")(ValWord child)(set_var top_key(ValWord q')m4))(strlit "level")level)
by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact(H4 _ _ Ve)]]).
destruct(add_var_eval _ _ _ _ _ V7 E8)as(w1 & E1 & ->);cbn in E1;injection E1 as <-.
destruct(QaF5.assigned_value _ _ _ _ T4)as(v9 & E9 & ->);cbn in E9;injection E9 as <-.
assert(Qe:q=q').
{ lazymatch type of Tq with has_word ?st _ _=>assert(Tq':has_word st top_key q') end.
{ apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]]]. }
unfold has_word in Tq,Tq';rewrite Tq' in Tq;injection Tq as ->;reflexivity. }
subst q.
exists q',child;split;[exact Tq|split;[exact Gt|split;[exact Fq|split;[exact Room|split;[exact DS|]]]]].
split;[intros a X;change(memory m4 a=memory s a);exact(Frame a X)|].
split;[change(memory m4(q'+n2w 8)%w=panSem.Word node);rewrite W4,W3 by(apply Nq;lia);exact C2|].
split;[change(memory m4(q'+n2w 16)%w=panSem.Word(n2w 3));rewrite W4 by(apply Nq;lia);exact C3|].
split;[exact C4|split;[exact K7|]].
split;[apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]]|].
split;[apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_same]]|].
split;[apply leave_word;[discriminate|apply bind_same]|].
split;[|split;[exact Dt|exact Bt]].
intros k w X1 X2 X3 X4 W.
destruct(decide(k=strlit "fr2"))as[->|Xf].
- unfold has_word in *;cbn[leave_local set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[_|Nn];[exact W|contradiction].
- apply leave_word;[cbn[push_key];congruence|].
apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|]]]].
exact(H4 _ _(We k w Xf W)).
Qed.
Import Qvp Qa6M Qarb.
Lemma zero_setter hp h kinds(live:word 64->Prop):setter_value hp h kinds live(n2w 0)(n2w 0).
Proof. split;[split;[change(w2n(@n2w 64 0))with 0;change heapEnd with 33806089704;lia|intro X;vm_compute in X;discriminate X]|intro X;vm_compute in X;discriminate X]. Qed.
 
Lemma del_invalidate {F}(s t:state 64 F) h hp out sec live kinds lo node:
code s=guest_table ->witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->live node ->
has_word s(strlit "node")node ->evaluate(invalidate_site,s)=(None,t) ->
witness_pool_at t h hp out sec live kinds /\witness_paths t(w2n hp)lo live kinds /\locals t=locals s /\
memaddrs t=memaddrs s /\be t=be s /\(forall a,memory t a<>memory s a ->live_node_cell live kinds a) /\
(forall k l,witness_key_slice s(w2n hp)lo live kinds k l ->witness_key_slice t(w2n hp)lo live kinds k l).
Proof.
intros C Pool Paths In N Run.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(w2n_lt hp)as HpL;pose proof(proj1 Blocks node In)as NF;pose proof(trie_minimum_block(kinds node)).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
destruct(invalidate_call_words s t node C N Run)as(G & W).
assert(Loc:locals t=locals s).
{ destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & u & _ & _ & _ & _ & ->);reflexivity. }
assert(St:witness_setter_at t h(n2w 0)(n2w 0)hp out sec live kinds).
{ apply(witness_setter_invalidate s t h(n2w 0)(n2w 0)hp out sec live kinds node C);
[apply(proj2(witness_setter_at_pool _ _ _ _ _ _ _ _ _));exact(conj Pool(zero_setter hp h kinds live))|exact In|exact N|exact Run]. }
destruct(proj1(witness_setter_at_pool _ _ _ _ _ _ _ _ _)St)as(Pt & _).
assert(Wo:forall a,memory t a<>memory s a ->exists o,List.In o[8;16;24] /\a=(node+n2w o)%w).
{ intros a Ch;rewrite W in Ch;destruct(decide _)as[I|_];[|contradiction].
destruct I as[<-|[<-|[<-|[]]]];[exists 8|exists 16|exists 24];(split;[cbn;tauto|reflexivity]). }
assert(Ex:forall a,memory t a<>memory s a ->live_node_cell live kinds a).
{ intros a Ch;destruct(Wo a Ch)as(o & Io & ->);exists node;split;[exact In|].
destruct Io as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia. }
split;[exact Pt|split;[|split;[exact Loc|split;[exact D|split;[exact Be|split;[exact Ex|]]]]]].
- apply(witness_paths_node_writes s t hp node lo live kinds[8;16;24]Blocks In);[|exact D|exact Be|exact Wo|exact Paths].
intros o Io;split;[destruct Io as[<-|[<-|[<-|[]]]];lia|intros _;destruct Io as[<-|[<-|[<-|[]]]];split;discriminate].
- intros k l K;exact(witness_key_slice_writes s t _ _ _ _ _ _ HpL D Be(fun a X=>or_introl(Ex a X))K).
Qed.
 
Lemma dl_stack_low(m m':word_heap) low qs top fs:deletion_stack m low qs ->top=parent_of qs ->length qs=length fs ->
dl_stack m top fs ->(forall a,low<=w2n a ->m' a=m a) ->dl_stack m' top fs.
Proof.
revert low top fs;induction qs as[|q qs IH];intros low top fs DS Tp Ln S Keep;destruct fs as[|(n,f)rest];try discriminate Ln;[exact S|].
cbn in Tp;subst top;destruct DS as(Lo & Nz & Lk & DR).
destruct S as(_ & SLo & Hi & N8 & Fr & prev & Pv & R).
rewrite Lk in Pv;injection Pv as <-.
assert(Off:forall o,o<40 ->w2n(q+n2w o)%w=w2n q+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(K:forall o,o<40 ->m'(q+n2w o)%w=m(q+n2w o)%w)by(intros o O;apply Keep;rewrite Off by exact O;lia).
split;[exact Nz|split;[exact SLo|split;[exact Hi|split;[rewrite K by lia;exact N8|split]]]].
- destruct f;rewrite !K by lia;exact Fr.
- exists(parent_of qs);split;[rewrite Keep by lia;exact Lk|].
exact(IH(w2n q+40)(parent_of qs)rest DR eq_refl ltac:(cbn in Ln;congruence)R(fun a A=>Keep a ltac:(lia))).
Qed.
Definition er_leaf:prog 64:=Seq(Assign Local(strlit "res")(lv "node"))
(If(Cmp asm.Equal(ln "node" 40)(Op asm.Sub[lv "klen";lv "level"]))
(DecCall(strlit "eq")One(strlit "memeq")[ln "node" 32;Op asm.Add[lv "key";lv "level"];Op asm.Sub[lv "klen";lv "level"]]
(If(Cmp asm.NotEqual(lv "eq")(panLang.Const(n2w 0)))(Assign Local(strlit "res")(panLang.Const(n2w 0)))panLang.Skip))panLang.Skip).
Definition er_ext:prog 64:=Dec(strlit "seg")One(ln "node" 32)(Dec(strlit "sl")One(ln "node" 40)
(DecCall(strlit "pl")One(strlit "common_prefix_length")[lv "seg";lv "sl";Op asm.Add[lv "key";lv "level"];Op asm.Sub[lv "klen";lv "level"]]
(If(Cmp asm.Lower(lv "pl")(lv "sl"))(Assign Local(strlit "res")(lv "node"))(allocating_push true)))).
Definition er_brval:prog 64:=If(Cmp asm.Equal(ln "node" 168)(panLang.Const(n2w 0)))(Assign Local(strlit "res")(lv "node"))
(Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 160)])(panLang.Const(n2w 0)))(Seq(panLang.Store(Op asm.Add[lv "node";panLang.Const(n2w 168)])(panLang.Const(n2w 0)))
(panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[lv "node"]))).
Definition er_branch:prog 64:=If(Cmp asm.Equal(lv "level")(lv "klen"))er_brval(Dec(strlit "idx")One(LoadByte(Op asm.Add[lv "key";lv "level"]))(allocating_push false)).
Definition er_kind:prog 64:=Dec(strlit "k")One(ln "node" 0)(Seq(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip)
(Seq invalidate_site(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))er_leaf(If(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))er_ext er_branch)))).
Definition er_tail:prog 64:=If(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))(Assign Local(strlit "res")(panLang.Const(n2w 0)))er_kind.
Lemma erase_tail_shape:erase_tail=er_tail.
Proof. vm_compute;reflexivity. Qed.
Import Ql0 QyU.
 
Lemma erase_leaf_res {F}(s t:state 64 F) node:code s=guest_table ->has_word s(strlit "node")node ->evaluate(er_leaf,s)=(None,t) ->
memory t=memory s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\
(exists r,has_word t(strlit "res")r /\(r=node \/r=n2w 0)) /\(forall k w,k<>strlit "res" ->k<>strlit "eq" ->has_word s k w ->has_word t k w).
Proof.
intros C Nd Run.
assert(Ro:read_only erase_read_env er_leaf=true)by(vm_compute;reflexivity).
pose proof(read_only_sound erase_read_env(@erase_reads_sound F)er_leaf Ro s t None C Run)as Obs.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact D|split;[exact Be|]]]].
unfold er_leaf in Run.
destruct(seq_done _ _ _ _ Run)as(u & A1 & R).
rewrite(assign_from_word _ _ _ _ _ Nd A1)in R.
set(u1:=set_var(strlit "res")(ValWord node)s)in *.
assert(Wu:forall k w,k<>strlit "res" ->has_word s k w ->has_word u1 k w)by(intros k w X W;unfold u1;apply bind_other;[congruence|exact W]).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(eval u1(Cmp asm.Equal(ln "node" 40)(Op asm.Sub[lv "klen";lv "level"])))as[[[gw]| |]|]eqn:G;try discriminate R.
destruct(negb(bool_decide(gw=n2w 0))).
- destruct(normal_bind _ _ _ _ _ _ _ R)as(vs & pc & ls & rt & val & z & u2 & _ & _ & _ & Fin & ->).
set(e1:=set_var(strlit "eq")val(set_locals(locals u1)z))in *.
assert(We:forall k w,k<>strlit "eq" ->has_word u1 k w ->has_word e1 k w)by(intros k w X W;unfold e1;apply bind_other;[congruence|exact W]).
rewrite evaluate_eqn in Fin;cbn[evaluate_body]in Fin.
destruct(eval e1(Cmp asm.NotEqual(lv "eq")(panLang.Const(n2w 0))))as[[[w2]| |]|]eqn:G2;try discriminate Fin.
destruct(negb(bool_decide(w2=n2w 0))).
+ destruct(QaF5.assigned_value _ _ _ _ Fin)as(v0 & E0 & ->);cbn in E0;injection E0 as <-.
split;[exists(n2w 0);split;[apply leave_word;[discriminate|apply bind_same]|now right]|].
intros k w X1 X2 W;apply leave_word;[congruence|apply bind_other;[congruence|exact(We k w X2(Wu k w X1 W))]].
+ rewrite evaluate_eqn in Fin;cbn[evaluate_body]in Fin;injection Fin as <-.
split;[exists node;split;[apply leave_word;[discriminate|apply We;[discriminate|apply bind_same]]|now left]|].
intros k w X1 X2 W;apply leave_word;[congruence|exact(We k w X2(Wu k w X1 W))].
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;injection R as <-.
split;[exists node;split;[apply bind_same|now left]|].
intros k w X1 X2 W;exact(Wu k w X1 W).
Qed.
 
Lemma pool_scratch_frame {F}(s t:state 64 F) h hp out sec live kinds lo v:
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->
globals t=globals s |+ (strlit "scratch_ptr",v) ->(forall a,memory t a<>memory s a ->w2n hp<=w2n a) ->
memaddrs t=memaddrs s ->be t=be s ->
witness_pool_at t h hp out sec live kinds /\witness_paths t(w2n hp)lo live kinds /\
(forall k l,witness_key_slice s(w2n hp)lo live kinds k l ->witness_key_slice t(w2n hp)lo live kinds k l).
Proof.
intros Pool Paths G W D Be.
pose proof Pool as(P & O & R & K & Kn & Ap & Blocks & Fl & Mem & Sec).
pose proof(w2n_lt hp)as HpL.
assert(Old:forall a,w2n a<w2n hp ->memory t a=memory s a).
{ intros a A;destruct(decide(memory t a=memory s a))as[E|X];[exact E|pose proof(W a X);lia]. }
split;[|split].
- split;[unfold heap_ptr_at in *;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact P]|].
split;[rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact O]|].
split;[exact R|split;[exact K|split;[exact Kn|split;[exact Ap|split;[exact Blocks|split;[exact Fl|split]]]]]].
+ apply(holds_local _(memory s)(memory t));[|exact Mem].
intros x(n & In & Lw & Up);pose proof(proj1 Blocks n In);apply Old;lia.
+ rewrite Old;[exact Sec|rewrite frame_slot_offset by lia;lia].
- apply(witness_paths_writes s t(w2n hp)lo live kinds HpL D Be);[intros a X;right;exact(W a X)| |exact Paths].
intros n In Pb;pose proof(proj1 Blocks n In);assert(R2:48<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Old;rewrite frame_slot_offset by lia;lia.
- intros k l Kl;exact(witness_key_slice_writes s t _ _ _ _ _ _ HpL D Be(fun a X=>or_intror(W a X))Kl).
Qed.
Lemma dl_ok_carry {F}(s t:state 64 F) hp hp0 live kinds lo fs:
(forall k l,witness_key_slice s(w2n hp)lo live kinds k l ->witness_key_slice t(w2n hp)lo live kinds k l) ->
dl_ok s hp hp0 live kinds lo fs ->dl_ok t hp hp0 live kinds lo fs.
Proof.
intros K;induction fs as[|(n,f)rest IH];intros D;[exact Logic.I|].
destruct D as(In & Nz & Lo & Fk & Adj & R);split;[exact In|split;[exact Nz|split;[exact Lo|split;[|split;[exact Adj|exact(IH R)]]]]].
destruct f;[exact(conj(proj1 Fk)(K _ _(proj2 Fk)))|exact Fk].
Qed.
 
Definition erase_inv {F}(s:state 64 F)(h hp out sec:word 64) live kinds lo(key klen level node top sp fp:word 64) fs qs:=
witness_pool_at s h hp out sec live kinds /\witness_paths s(w2n hp)lo live kinds /\path_fresh_floor lo<=w2n hp /\w2n hp<=w2n heap_limit /\
witness_key_slice s(w2n hp)lo live kinds key klen /\w2n level<=w2n klen /\
has_word s(strlit "key")key /\has_word s(strlit "klen")klen /\has_word s(strlit "level")level /\has_word s(strlit "node")node /\has_word s top_key top /\
live_child live node /\dl_stack(memory s)top fs /\dl_ok s hp hp live kinds lo fs /\top_res_ok fs node /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
0<w2n fp<=w2n sp /\scratchStart<=w2n fp /\w2n sp<=scratchEnd /\
deletion_stack(memory s)(w2n sp)qs /\top=parent_of qs /\length qs=length fs.
Lemma lower_vars {F}(s:state 64 F) x y a b w:has_word s x a ->has_word s y b ->
eval s(Cmp asm.Lower(Var Local x)(Var Local y))=Some(ValWord w) ->(w=n2w 0 ->w2n b<=w2n a) /\(w<>n2w 0 ->w2n a<w2n b).
Proof.
intros A B E;cbn[eval]in E;rewrite A,B in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n a)(w2n b))as[L|L];injection E as <-;split;intro X;try lia.
- apply(f_equal w2n)in X;vm_compute in X;discriminate X.
- exfalso;exact(X eq_refl).
Qed.
 
Lemma readonly_call {F}(s z:state 64 F) f vs b ls rt val:
code s=guest_table ->erase_read_env f=true ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->memory z=memory s /\globals z=globals s.
Proof.
intros C A L E;rewrite C in L.
pose proof(@erase_reads_sound F f A vs b ls rt L(set_locals ls(dec_clock s))z _ C E)as Obs.
exact(conj(f_equal fst Obs)(f_equal snd Obs)).
Qed.
Import Q5I Qbjw.
 
Theorem erase_ext_arm {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level node top sp fp fs qs:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start er_ext s ->
erase_inv s h hp out sec live kinds lo key klen level node top sp fp fs qs ->live node ->node<>n2w 0 ->kinds node=extension_block ->
evaluate(er_ext,s)=(None,t) ->
(memory t=memory s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\has_word t(strlit "res")node /\
(forall k w,k<>strlit "res" ->k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "pl" ->has_word s k w ->has_word t k w)) \/
(exists q child seg sl,erase_inv t h hp out sec live kinds lo key klen(level+sl)%w child q q fp((node,DExt seg sl)::fs)(q::qs) /\
has_word t(strlit "go")(n2w 1) /\(forall a,w2n a+8<=w2n hp ->memory t a=memory s a)).
Proof.
intros M B At(Pool & Paths & Lo & Lim & Ks & Le & K & Kl & Lv & Nd & Tp & Lc & St & Ok & Tr & SP & FP & Rg & SS & SE & DS & TQ & Ln) In Nz Kn Run.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF.
destruct(witness_paths_slice s(w2n hp)lo live kinds node Paths In ltac:(rewrite Kn;now right))as(seg & sl & K32 & K40 & Ksg).
unfold er_ext in Run,At.
destruct(normal_decl _ _ _ _ _ _ Run)as(v1 & u1 & E1 & R1 & ->).
destruct(load_word_eval s(strlit "node")node 32 v1 Nd E1)as(w1 & -> & M1);rewrite K32 in M1;injection M1 as <-.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ E1 eq_refl))as At1.
set(s1:=set_var(strlit "seg")(ValWord seg)s)in *.
assert(Nd1:has_word s1(strlit "node")node)by(apply bind_other;[discriminate|exact Nd]).
destruct(normal_decl _ _ _ _ _ _ R1)as(v2 & u2 & E2 & R2 & ->).
destruct(load_word_eval s1(strlit "node")node 40 v2 Nd1 E2)as(w2 & -> & M2);change(memory s1)with(memory s)in M2;rewrite K40 in M2;injection M2 as <-.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ s1 _ E2 eq_refl))as At2.
set(s2:=set_var(strlit "sl")(ValWord sl)s1)in *.
assert(W2:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->has_word s k w ->has_word s2 k w)
by(intros k w X Y W;unfold s2,s1;apply bind_other;[congruence|apply bind_other;[congruence|exact W]]).
assert(Sg2:has_word s2(strlit "seg")seg)by(unfold s2;apply bind_other;[discriminate|apply bind_same]).
assert(Sl2:has_word s2(strlit "sl")sl)by(unfold s2;apply bind_same).
assert(K2:has_word s2(strlit "key")key)by(apply W2;[discriminate|discriminate|exact K]).
assert(Kl2:has_word s2(strlit "klen")klen)by(apply W2;[discriminate|discriminate|exact Kl]).
assert(Lv2:has_word s2(strlit "level")level)by(apply W2;[discriminate|discriminate|exact Lv]).
assert(Ck:clock s2<>0).
{ intro Z;pose proof R2 as R2';rewrite evaluate_eqn in R2';cbn[evaluate_body]in R2';destruct(extra.OPT_MMAP _ _);[|discriminate R2'];
destruct(lookup_code _ _ _)as[[? [? ?]]|];[rewrite Z in R2';discriminate R2'|discriminate R2']. }
destruct(normal_bind _ _ _ _ _ _ _ R2)as(vs & pc & ls & rt & val & z & u3 & Args & Look & Call & Fin & ->).
pose proof Args as Args0;pose proof Look as Look0.
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Sg2,Sl2,K2,Lv2,Kl2 in Args;cbn in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "common_prefix_length")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_common_prefix_length,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(C:code s2=guest_table),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(readonly_call s2 z(strlit "common_prefix_length")_ _ _ _ val C ltac:(vm_compute;reflexivity)Look0 Call)as(Mz & Gz).
destruct(evaluate_invariants _ _ _ _ Call)as(Dz & _ & Bz & _).
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Hw:has_word callee(strlit "al")sl /\has_word callee(strlit "bl")(klen-level)%w).
{ unfold callee,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Hw as(Hal & Hbl).
destruct(common_prefix_length_bound callee z sl(klen-level)%w val C Hal Hbl Call)as(w & -> & Wsl & Wbl).
rewrite(word_sub_n2w klen level Le),w2n_n2w,N.mod_small in Wbl by(pose proof(w2n_lt klen);lia).
assert(AtF:reached QG.entry_call start(If(Cmp asm.Lower(lv "pl")(lv "sl"))(Assign Local(strlit "res")(lv "node"))(allocating_push true))
(set_var(strlit "pl")(ValWord w)(set_locals(locals s2)z))).
{ eapply reached_child;[exact At2|eapply continuation_run;[eexists;split;[exact Args0|split;[exact Look0|exact Ck]]|exact Call|reflexivity|reflexivity]]. }
set(e3:=set_var(strlit "pl")(ValWord w)(set_locals(locals s2)z))in *.
assert(W3:forall k w0,k<>strlit "pl" ->has_word s2 k w0 ->has_word e3 k w0)by(intros k w0 X W;unfold e3;apply bind_other;[congruence|exact W]).
assert(Pl3:has_word e3(strlit "pl")w)by(unfold e3;apply bind_same).
assert(Sl3:has_word e3(strlit "sl")sl)by(apply W3;[discriminate|exact Sl2]).
rewrite evaluate_eqn in Fin;cbn[evaluate_body]in Fin.
destruct(eval e3(Cmp asm.Lower(lv "pl")(lv "sl")))as[[[gw]| |]|]eqn:G;try discriminate Fin.
destruct(lower_vars e3 _ _ w sl gw Pl3 Sl3 G)as(G0 & G1).
pose proof(reached_child _ _ _ _ _ _ AtF(branch_run _ _ _ e3 _ G))as AtB.
destruct(decide(gw=n2w 0))as[->|Ngw].
-  
right.
assert(Bz0:bool_decide((n2w 0:word 64)=n2w 0)=true)by reflexivity.
rewrite Bz0 in Fin,AtB;cbn[negb]in Fin,AtB.
pose proof(G0 eq_refl)as Ge.
assert(HLs:w2n heap_limit=scratchStart)by(vm_compute;reflexivity).
assert(Ce:code e3=guest_table)by(change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
assert(SP3:FLOOKUP(globals e3)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp));rewrite Gz;exact SP).
assert(FP3:FLOOKUP(globals e3)(strlit "frame_mem_ptr")=Some(ValWord fp))by(change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gz;exact FP).
assert(DS3:deletion_stack(memory e3)(w2n sp)qs)by(change(deletion_stack(memory z)(w2n sp)qs);rewrite Mz;exact DS).
assert(Tp3:has_word e3 top_key(parent_of qs))by(rewrite <-TQ;apply W3;[discriminate|apply W2;[discriminate|discriminate|exact Tp]]).
assert(Nd3:has_word e3(strlit "node")node)by(apply W3;[discriminate|apply W2;[discriminate|discriminate|exact Nd]]).
assert(Sg3:has_word e3(strlit "seg")seg)by(apply W3;[discriminate|exact Sg2]).
assert(Lv3:has_word e3(strlit "level")level)by(apply W3;[discriminate|exact Lv2]).
destruct(witness_push_ext e3 u3 sp fp qs node seg sl level Ce SP3 FP3 Rg Tp3 DS3 Nd3 Sg3 Sl3 Lv3 ltac:(lia)Fin)
as(q & child & Tq & Gq & Fq & Room & DS' & Frame & R8 & R16 & R24 & R32 & Kc & Nc & Lvq & Goq & Keepq & Dq & Bq).
pose proof(w2n_lt sp)as SpL.
assert(Offq:forall o,o<40 ->w2n(q+n2w o)%w=w2n q+o)by(intros o O;apply frame_slot_offset;lia).
assert(Chg:forall a,memory u3 a<>memory s a ->w2n hp<=w2n a).
{ intros a X;destruct(classical_dec(exists o,o<40 /\a=(q+n2w o)%w))as[(o & O & ->)|NX].
- rewrite Offq by exact O;lia.
- exfalso;apply X;rewrite Frame;[change(memory z a=memory s a);rewrite Mz;reflexivity|intros o O E0;apply NX;exists o;auto]. }
assert(Gt:globals u3=globals s |+ (strlit "scratch_ptr",ValWord q))by(rewrite Gq;change(globals z |+ (strlit "scratch_ptr",ValWord q)=globals s |+ (strlit "scratch_ptr",ValWord q));rewrite Gz;reflexivity).
assert(Dt:memaddrs u3=memaddrs s)by(rewrite Dq;change(memaddrs z=memaddrs s);rewrite Dz;reflexivity).
assert(Bt:be u3=be s)by(rewrite Bq;change(be z=be s);rewrite Bz;reflexivity).
destruct(pool_scratch_frame s u3 h hp out sec live kinds lo(ValWord q)Pool Paths Gt Chg Dt Bt)as(PoolT & PathsT & KsT).
assert(Kc':memory s(node+n2w 48)%w=panSem.Word child)by(change(memory z(node+n2w 48)%w=panSem.Word child)in Kc;rewrite Mz in Kc;exact Kc).
destruct Mem as((Graph & _ & _ & Edges & _) & _).
assert(Lcc:live_child live child).
{ destruct(Graph node In)as(_ & Ed);rewrite Kn in Ed;cbn[stored_edges]in Ed;rewrite Kc' in Ed;exact Ed. }
assert(Cne:child<>node).
{ pose proof(Edges node In)as Ed;rewrite Kn in Ed;rewrite Kc' in Ed;exact Ed. }
assert(Keep_t:forall k w0,k<>top_key ->k<>strlit "node" ->k<>strlit "level" ->k<>strlit "go" ->k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "pl" ->
has_word s k w0 ->has_word(leave_local s(leave_local s1(leave_local s2 u3(strlit "pl"))(strlit "sl"))(strlit "seg"))k w0).
{ intros k w0 X1 X2 X3 X4 X5 X6 X7 W;apply leave_word;[congruence|apply leave_word;[congruence|apply leave_word;[congruence|]]].
apply Keepq;[exact X1|exact X2|exact X3|exact X4|apply W3;[exact X7|apply W2;[exact X5|exact X6|exact W]]]. }
assert(Lv':w2n level+w2n sl<=w2n klen)by lia.
exists q,child,seg,sl.
split;[|split;[apply leave_word;[discriminate|apply leave_word;[discriminate|apply leave_word;[discriminate|exact Goq]]]|]].
2:{ intros a Low;change(memory u3 a=memory s a);destruct(decide(memory u3 a=memory s a))as[Yes|No];[exact Yes|specialize(Chg a No);lia]. }
split;[exact PoolT|split;[exact PathsT|split;[exact Lo|split;[exact Lim|split;[exact(KsT _ _ Ks)|split]]]]].
{ pose proof(frame_slot_offset level(w2n sl)ltac:(pose proof(w2n_lt klen);lia))as X;rewrite n2w_w2n in X;rewrite X;lia. }
assert(LvT:forall k w0,k<>strlit "pl" ->k<>strlit "sl" ->k<>strlit "seg" ->has_word u3 k w0 ->
has_word(leave_local s(leave_local s1(leave_local s2 u3(strlit "pl"))(strlit "sl"))(strlit "seg"))k w0)
by(intros k w0 X1 X2 X3 W;apply leave_word;[congruence|apply leave_word;[congruence|apply leave_word;[congruence|exact W]]]).
split;[apply Keep_t;[discriminate..|exact K]|].
split;[apply Keep_t;[discriminate..|exact Kl]|].
split;[apply LvT;[discriminate..|exact Lvq]|].
split;[apply LvT;[discriminate..|exact Nc]|].
split;[apply LvT;[discriminate..|exact Tq]|].
split;[exact Lcc|].
assert(KeepSp:forall a,w2n sp<=w2n a ->memory u3 a=memory s a).
{ intros a A;rewrite Frame;[change(memory z a=memory s a);rewrite Mz;reflexivity|intros o O E0;subst a;rewrite Offq in A by exact O;lia]. }
split.
{ cbn[dl_stack];split;[intro Z;subst q;change(w2n(@n2w 64 0))with 0 in Fq;lia|].
split;[lia|split;[lia|split;[exact R8|split;[exact(conj R16(conj R24 R32))|]]]].
exists(parent_of qs);split;[destruct DS' as(_ & _ & Lk & _);exact Lk|].
rewrite TQ in St;exact(dl_stack_low(memory s)(memory u3)(w2n sp)qs(parent_of qs)fs DS eq_refl Ln St KeepSp). }
split.
{ cbn[dl_ok];split;[exact In|split;[exact Nz|split;[lia|split;[exact(conj Kn(KsT _ _ Ksg))|split]]]].
- destruct fs as[|(n',f')rest];[exact Logic.I|cbn in Tr;exact(not_eq_sym Tr)].
- exact(dl_ok_carry s(leave_local s(leave_local s1(leave_local s2 u3(strlit "pl"))(strlit "sl"))(strlit "seg"))hp hp live kinds lo fs KsT Ok). }
split;[exact Cne|].
split;[change(FLOOKUP(globals u3)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gt,FLOOKUP_UPDATE;reflexivity|].
split;[change(FLOOKUP(globals u3)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gt,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact FP]|].
split;[lia|split;[exact SS|split;[lia|split;[exact DS'|split;[reflexivity|cbn;congruence]]]]].
-  
left.
pose proof(G1 Ngw)as Glt.
assert(Bn:bool_decide(gw=n2w 0)=false)by(destruct(bool_decide(gw=n2w 0))eqn:X;[apply(proj1(bool_decide_spec _))in X;contradiction|reflexivity]).
rewrite Bn in Fin;cbn[negb]in Fin.
assert(Nd3:has_word e3(strlit "node")node)by(apply W3;[discriminate|apply W2;[discriminate|discriminate|exact Nd]]).
rewrite(assign_from_word _ _ _ _ _ Nd3 Fin).
split;[change(memory z=memory s);exact Mz|split;[change(globals z=globals s);exact Gz|split;[change(memaddrs z=memaddrs s);exact Dz|split;[change(be z=be s);exact Bz|split]]]].
+ apply leave_word;[discriminate|apply leave_word;[discriminate|apply leave_word;[discriminate|apply bind_same]]].
+ intros k w0 X1 X2 X3 X4 W;apply leave_word;[congruence|apply leave_word;[congruence|apply leave_word;[congruence|]]].
apply bind_other;[congruence|apply W3;[exact X4|apply W2;[exact X2|exact X3|exact W]]].
Qed.
Import QhJ Qa4d.
 
Theorem erase_branch_arm {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level node top sp fp fs qs:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start er_branch s ->
erase_inv s h hp out sec live kinds lo key klen level node top sp fp fs qs ->live node ->node<>n2w 0 ->kinds node=branch_block ->
evaluate(er_branch,s)=(None,t) ->
(exists hp' more ks r,del_step s t h hp out sec live kinds lo hp' more ks /\live_child more r /\(r=node \/w2n hp<=w2n r) /\
has_word t(strlit "res")r /\(forall k w,k<>strlit "res" ->k<>strlit "idx" ->has_word s k w ->has_word t k w)) \/
(exists q child i,erase_inv t h hp out sec live kinds lo key klen(level+n2w 1)%w child q q fp((node,DBranch i)::fs)(q::qs) /\
has_word t(strlit "go")(n2w 1) /\(forall a,w2n a+8<=w2n hp ->memory t a=memory s a)).
Proof.
intros M B At(Pool & Paths & Lo & Lim & Ks & Le & K & Kl & Lv & Nd & Tp & Lc & St & Ok & Tr & SP & FP & Rg & SS & SE & DS & TQ & Ln) In Nz Kn Run.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF.
assert(HLs:w2n heap_limit=scratchStart)by(vm_compute;reflexivity).
unfold er_branch in Run,At.
assert(GL:eval s(Cmp asm.Equal(lv "level")(lv "klen"))=Some(ValWord(if bool_decide(level=klen) then n2w 1 else n2w 0)))
by(pose proof Lv as A;pose proof Kl as Bq;unfold has_word in A,Bq;cbn[eval lv];rewrite A,Bq;reflexivity).
destruct(bool_decide(level=klen))eqn:EL.
-  
left.
rewrite take_true in Run by exact GL.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ GL))as AtV;cbn in AtV.
unfold er_brval in Run,AtV.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s(Cmp asm.Equal(ln "node" 168)(panLang.Const(n2w 0))))as[[[gv]| |]|]eqn:GV;try discriminate Run.
destruct(cmp_const_eval s _ _ _ GV)as(vl & EV & ->).
destruct(load_word_eval s(strlit "node")node 168(ValWord vl)Nd EV)as(vl' & Ev & M168);injection Ev as <-.
pose proof(reached_child _ _ _ _ _ _ AtV(branch_run _ _ _ s _ GV))as AtW.
destruct(bool_decide(vl=n2w 0))eqn:Ev0;cbn[negb]in Run,AtW.
+  
rewrite(assign_from_word _ _ _ _ _ Nd Run).
exists hp,live,kinds,node;split;[exact(del_step_same s _ h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)|].
split;[now right|split;[now left|split;[apply bind_same|intros k w X _ W;apply bind_other;[congruence|exact W]]]].
+  
destruct(seq_done _ _ _ _ Run)as(u1 & W1 & R1);destruct(seq_done _ _ _ _ R1)as(u2 & W2 & Col).
destruct(header_store s u1(strlit "node")node 160(panLang.Const(n2w 0))(n2w 0)Nd eq_refl W1)as(Lu & Gu & S1).
assert(Nu:has_word u1(strlit "node")node)by(unfold has_word;rewrite Lu;exact Nd).
destruct(header_store u1 u2(strlit "node")node 168(panLang.Const(n2w 0))(n2w 0)Nu eq_refl W2)as(Lu2 & Gu2 & S2).
destruct(evaluate_invariants _ _ _ _ W1)as(D1 & _ & B1 & _);destruct(evaluate_invariants _ _ _ _ W2)as(D2 & _ & B2 & _).
assert(MemT:forall a,memory u2 a=if decide(a=(node+n2w 168)%w) then panSem.Word(n2w 0) else if decide(a=(node+n2w 160)%w) then panSem.Word(n2w 0) else memory s a)
by(intros a;rewrite S2,S1;reflexivity).
assert(O160:w2n(node+n2w 160)%w=w2n node+160)by(apply frame_slot_offset;lia).
assert(O168:w2n(node+n2w 168)%w=w2n node+168)by(apply frame_slot_offset;lia).
assert(Chg:forall a,memory u2 a<>memory s a ->live_node_cell live kinds a).
{ intros a X;rewrite MemT in X;destruct(decide _)as[->|_];[exists node;split;[exact In|rewrite Kn,O168;cbn;lia]|].
destruct(decide _)as[->|_];[exists node;split;[exact In|rewrite Kn,O160;cbn;lia]|contradiction]. }
assert(Step1:del_step s u2 h hp out sec live kinds lo hp live kinds).
{ split;[|split;[|split;[lia|split;[intros q Q;now left|split;[intros q Q;auto|split;[|split;[|split;[rewrite D2;exact D1|split;[rewrite B2;exact B1|exact Lim]]]]]]]]].
- apply(witness_pool_transfer s u2 h hp out sec live kinds Pool(eq_trans Gu2 Gu)).
+ exact(witness_memory_branch_payload h hp kinds live node(n2w 0)(n2w 0)(memory s)(memory u2)Blocks In Kn Mem(zero_setter hp h kinds live)MemT).
+ rewrite MemT;destruct(decide _)as[E|_];[exfalso;exact(handle_word_apart h hp node kinds live 168 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[trie_block_bytes];lia)E)|].
destruct(decide _)as[E|_];[exfalso;exact(handle_word_apart h hp node kinds live 160 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[trie_block_bytes];lia)E)|reflexivity].
- apply(witness_paths_node_writes s u2 hp node lo live kinds[160;168]Blocks In);
[intros o[<-|[<-|[]]];rewrite Kn;split;[cbn[trie_block_bytes];lia|intros[E|E];discriminate E|cbn[trie_block_bytes];lia|intros[E|E];discriminate E]
|rewrite D2;exact D1|rewrite B2;exact B1
|intros a Ch;rewrite MemT in Ch;destruct(decide _)as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|];destruct(decide _)as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction]
|exact Paths].
- intros k0 l0 S0;exact(witness_key_slice_writes s u2(w2n hp)lo live kinds k0 l0 HpL ltac:(rewrite D2;exact D1)ltac:(rewrite B2;exact B1)(fun a X=>or_introl(Chg a X))S0).
- constructor;[|intros a _ Clear;destruct(decide(memory u2 a=memory s a))as[Yes|No];[exact Yes|exact(False_rect _ (Clear(Chg a No))) ]].
intros a A;rewrite MemT;destruct(decide _)as[->|_];[lia|];destruct(decide _)as[->|_];[lia|reflexivity]. }
pose proof Step1 as(P2 & Q2 & _).
assert(AtC:reached QG.entry_call start(panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[lv "node"])u2).
{ eapply reached_child;[eapply reached_child;[exact AtW|apply seq_right_run;exact W1]|apply seq_right_run;exact W2]. }
destruct(assignment_call _ _ _ _ _ Col)as(vs & pc & ls & rt & v & z & Args & Look & Call & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock u2))).
{ eapply reached_child;[exact AtC|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact Col]]]. }
assert(Nu2:has_word u2(strlit "node")node)by(unfold has_word;rewrite Lu2;exact Nu).
cbn[extra.OPT_MMAP eval lv]in Args;rewrite Nu2 in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_collapse_branch")=Some([(strlit "node",One)],(function_body guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
assert(C2:code u2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ W2),(evaluate_code_invariant _ _ _ _ W1);exact C).
unfold lookup_code in Look;rewrite C2,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(H1:has_word callee(strlit "node")node).
{ unfold callee,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(witness_collapse start callee z h hp out sec live kinds lo node v M B Visit P2 Q2 Lo In Kn H1 Lim Call)
as(r & -> & (hp' & more & ks & Step2 & Lc2) & Rr).
exists hp',more,ks,r;split;[exact(del_step_trans s u2 _ h hp out sec live kinds lo hp live kinds hp' more ks Step1 Step2)|].
split;[exact Lc2|split;[exact Rr|split;[apply bind_same|]]].
intros k w X _ W;apply bind_other;[congruence|unfold has_word in *;cbn[set_locals locals];rewrite Lu2,Lu;exact W].
-  
right.
rewrite take_false in Run by exact GL.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ GL))as AtD;cbn in AtD.
assert(Ne:level<>klen)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
assert(Lt:w2n level<w2n klen).
{ destruct(N.eq_dec(w2n level)(w2n klen))as[E|E];[exfalso;apply Ne;rewrite <-(n2w_w2n level),<-(n2w_w2n klen),E;reflexivity|lia]. }
assert(Z1:(klen-level)%w<>n2w 0).
{ intro E0;rewrite(word_sub_n2w klen level Le)in E0;apply(f_equal w2n)in E0.
rewrite w2n_n2w,N.mod_small in E0 by(pose proof(w2n_lt klen);lia);change(w2n(n2w 0:word 64))with 0 in E0;lia. }
destruct(slice_suffix_nibble s key klen level(w2n hp)HpL(proj1 Ks)Le Z1)as(i & I & _ & Byte).
destruct(normal_decl _ _ _ _ _ _ Run)as(vi & u & Vi & Body & ->).
pose proof Vi as Vi0;unfold lv in Vi;rewrite(loadbyte_sum s _ _ key level K Lv),Byte in Vi;injection Vi as <-.
pose proof(reached_child _ _ _ _ _ _ AtD(dec_run _ _ _ _ s _ Vi0 eq_refl))as AtP.
set(s1:=set_var(strlit "idx")(ValWord(n2w i))s)in *.
assert(W1:forall k w0,k<>strlit "idx" ->has_word s k w0 ->has_word s1 k w0)by(intros k w0 X W;unfold s1;apply bind_other;[congruence|exact W]).
assert(Tp1:has_word s1 top_key(parent_of qs))by(rewrite <-TQ;apply W1;[discriminate|exact Tp]).
destruct(witness_push_br s1 u sp fp qs node i level C SP FP Rg Tp1 DS ltac:(apply W1;[discriminate|exact Nd])ltac:(unfold s1;apply bind_same)I
ltac:(apply W1;[discriminate|exact Lv])ltac:(lia)Body)
as(q & child & Tq & Gq & Fq & Room' & DS' & Frame & R8 & R16 & R32 & Kc & Nc & Lvq & Goq & Keepq & Dq & Bq).
pose proof(w2n_lt sp)as SpL.
assert(Offq:forall o,o<40 ->w2n(q+n2w o)%w=w2n q+o)by(intros o O;apply frame_slot_offset;lia).
assert(Chg:forall a,memory u a<>memory s a ->w2n hp<=w2n a).
{ intros a X;destruct(classical_dec(exists o,o<40 /\a=(q+n2w o)%w))as[(o & O & ->)|NX].
- rewrite Offq by exact O;lia.
- exfalso;apply X;rewrite Frame;[reflexivity|intros o O E0;apply NX;exists o;auto]. }
destruct(pool_scratch_frame s u h hp out sec live kinds lo(ValWord q)Pool Paths Gq Chg Dq Bq)as(PoolT & PathsT & KsT).
change(memory s1)with(memory s)in Kc.
destruct Mem as((Graph & _ & _ & Edges & _) & _).
assert(Lcc:live_child live child).
{ destruct(Graph node In)as(_ & Ed);rewrite Kn in Ed;cbn[stored_edges]in Ed;specialize(Ed i I);unfold slot_at in Ed;rewrite Kc in Ed;exact Ed. }
assert(Cne:child<>node).
{ pose proof(Edges node In)as Ed;rewrite Kn in Ed;specialize(Ed i I);unfold slot_at in Ed;rewrite Kc in Ed;exact Ed. }
assert(LvT:forall k w0,k<>strlit "idx" ->has_word u k w0 ->has_word(leave_local s u(strlit "idx"))k w0)
by(intros k w0 X W;apply leave_word;[congruence|exact W]).
assert(Keep_t:forall k w0,k<>top_key ->k<>strlit "node" ->k<>strlit "level" ->k<>strlit "go" ->k<>strlit "idx" ->
has_word s k w0 ->has_word(leave_local s u(strlit "idx"))k w0)
by(intros k w0 X1 X2 X3 X4 X5 W;apply LvT;[exact X5|apply Keepq;[exact X1|exact X2|exact X3|exact X4|apply W1;[exact X5|exact W]]]).
exists q,child,i.
split;[|split;[apply LvT;[discriminate|exact Goq]|]].
2:{ intros a Low;change(memory u a=memory s a);destruct(decide(memory u a=memory s a))as[Yes|No];[exact Yes|specialize(Chg a No);lia]. }
split;[exact PoolT|split;[exact PathsT|split;[exact Lo|split;[exact Lim|split;[exact(KsT _ _ Ks)|split]]]]].
{ pose proof(frame_slot_offset level 1 ltac:(pose proof(w2n_lt klen);lia))as X;rewrite X;lia. }
split;[apply Keep_t;[discriminate..|exact K]|].
split;[apply Keep_t;[discriminate..|exact Kl]|].
split;[apply LvT;[discriminate|exact Lvq]|].
split;[apply LvT;[discriminate|exact Nc]|].
split;[apply LvT;[discriminate|exact Tq]|].
split;[exact Lcc|].
assert(KeepSp:forall a,w2n sp<=w2n a ->memory u a=memory s a).
{ intros a A;rewrite Frame;[reflexivity|intros o O E0;subst a;rewrite Offq in A by exact O;lia]. }
split.
{ cbn[dl_stack];split;[intro Z;subst q;change(w2n(@n2w 64 0))with 0 in Fq;lia|].
split;[lia|split;[lia|split;[exact R8|split;[exact(conj R16(conj R32 I))|]]]].
exists(parent_of qs);split;[destruct DS' as(_ & _ & Lk & _);exact Lk|].
rewrite TQ in St;exact(dl_stack_low(memory s)(memory u)(w2n sp)qs(parent_of qs)fs DS eq_refl Ln St KeepSp). }
split.
{ cbn[dl_ok];split;[exact In|split;[exact Nz|split;[lia|split;[exact Kn|split]]]].
- destruct fs as[|(n',f')rest];[exact Logic.I|cbn in Tr;exact(not_eq_sym Tr)].
- exact(dl_ok_carry s(leave_local s u(strlit "idx"))hp hp live kinds lo fs KsT Ok). }
split;[exact Cne|].
split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gq,FLOOKUP_UPDATE;reflexivity|].
split;[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gq,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact FP]|].
split;[lia|split;[exact SS|split;[lia|split;[exact DS'|split;[reflexivity|cbn;congruence]]]]].
Qed.
 
Definition erase_stop {F}(s t:state 64 F)(h hp out sec:word 64) live kinds lo(top:word 64) fs:=exists hp' more ks r,
del_step s t h hp out sec live kinds lo hp' more ks /\has_word t(strlit "go")(n2w 0) /\has_word t(strlit "res")r /\live_child more r /\
top_res_ok fs r /\has_word t top_key top /\dl_stack(memory t)top fs /\dl_ok t hp' hp more ks lo fs.
Lemma erase_inv_leave {F}(s0 t:state 64 F) k h hp out sec live kinds lo key klen level node top sp fp fs qs:
k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->k<>strlit "node" ->k<>top_key ->
erase_inv t h hp out sec live kinds lo key klen level node top sp fp fs qs ->erase_inv(leave_local s0 t k)h hp out sec live kinds lo key klen level node top sp fp fs qs.
Proof.
intros X1 X2 X3 X4 X5(Pool & Paths & Lo & Lim & Ks & Le & K & Kl & Lv & Nd & Tp & Lc & St & Ok & Tr & SP & FP & Rg & SS & SE & DS & TQ & Ln).
split;[exact Pool|split;[exact Paths|split;[exact Lo|split;[exact Lim|split;[exact Ks|split;[exact Le|]]]]]].
split;[apply leave_word;[congruence|exact K]|split;[apply leave_word;[congruence|exact Kl]|split;[apply leave_word;[congruence|exact Lv]|]]].
split;[apply leave_word;[congruence|exact Nd]|split;[apply leave_word;[congruence|exact Tp]|split;[exact Lc|split;[exact St|]]]].
split;[exact(dl_ok_carry t(leave_local s0 t k)hp hp live kinds lo fs(fun _ _ X=>X)Ok)|].
exact(conj Tr(conj SP(conj FP(conj Rg(conj SS(conj SE(conj DS(conj TQ Ln)))))))).
Qed.
Lemma erase_stop_leave {F}(s s0 t:state 64 F) k h hp out sec live kinds lo top fs:
k<>strlit "go" ->k<>strlit "res" ->k<>top_key ->
erase_stop s t h hp out sec live kinds lo top fs ->erase_stop s(leave_local s0 t k)h hp out sec live kinds lo top fs.
Proof.
intros X1 X2 X3(hp' & more & ks & r & Step & Go & Rs & Lr & Tr & Tp & St & Ok).
exists hp',more,ks,r;split;[exact Step|split;[apply leave_word;[congruence|exact Go]|split;[apply leave_word;[congruence|exact Rs]|]]].
split;[exact Lr|split;[exact Tr|split;[apply leave_word;[congruence|exact Tp]|split;[exact St|]]]].
exact(dl_ok_carry t(leave_local s0 t k)hp' hp more ks lo fs(fun _ _ X=>X)Ok).
Qed.
Lemma erase_inv_set {F}(t:state 64 F) k v h hp out sec live kinds lo key klen level node top sp fp fs qs:
k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->k<>strlit "node" ->k<>top_key ->
erase_inv t h hp out sec live kinds lo key klen level node top sp fp fs qs ->erase_inv(set_var k v t)h hp out sec live kinds lo key klen level node top sp fp fs qs.
Proof.
intros X1 X2 X3 X4 X5(Pool & Paths & Lo & Lim & Ks & Le & K & Kl & Lv & Nd & Tp & Lc & St & Ok & Tr & SP & FP & Rg & SS & SE & DS & TQ & Ln).
split;[exact Pool|split;[exact Paths|split;[exact Lo|split;[exact Lim|split;[exact Ks|split;[exact Le|]]]]]].
split;[apply bind_other;[congruence|exact K]|split;[apply bind_other;[congruence|exact Kl]|split;[apply bind_other;[congruence|exact Lv]|]]].
split;[apply bind_other;[congruence|exact Nd]|split;[apply bind_other;[congruence|exact Tp]|split;[exact Lc|split;[exact St|]]]].
split;[exact(dl_ok_carry t(set_var k v t)hp hp live kinds lo fs(fun _ _ X=>X)Ok)|].
exact(conj Tr(conj SP(conj FP(conj Rg(conj SS(conj SE(conj DS(conj TQ Ln)))))))).
Qed.
Lemma top_res_cases {F}(s:state 64 F) hp hp0 live kinds lo fs node r:dl_ok s hp hp0 live kinds lo fs ->top_res_ok fs node ->
(r=n2w 0 \/r=node \/w2n hp0<=w2n r) ->top_res_ok fs r.
Proof.
intros Ok Tr Rr;destruct fs as[|(n,f)rest];[exact Logic.I|cbn in Tr|-*].
destruct Ok as(_ & Nz & Lo & _);intro E0;subst r;destruct Rr as[Z|[Z|Z]];[exact(Nz Z)|exact(Tr(eq_sym Z))|lia].
Qed.
Import QUk Qbu1 QxY.
 
Theorem erase_row {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level node top sp fp fs qs:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start erase_step s ->
erase_inv s h hp out sec live kinds lo key klen level node top sp fp fs qs ->evaluate(erase_step,s)=(None,t) ->
erase_stop s t h hp out sec live kinds lo top fs \/
exists level' node' top' sp' fs' qs',erase_inv t h hp out sec live kinds lo key klen level' node' top' sp' fp fs' qs' /\has_word t(strlit "go")(n2w 1) /\(forall a,w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a).
Proof.
intros M B At Inv Run.
pose proof Inv as(Pool & Paths & Lo & Lim & Ks & Le & K & Kl & Lv & Nd & Tp & Lc & St & Ok & Tr & SP & FP & Rg & SS & SE & DS & TQ & Ln).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
assert(HLs:w2n heap_limit=scratchStart)by(vm_compute;reflexivity).
rewrite erase_reset_site in Run,At.
destruct(seq_done _ _ _ _ Run)as(s0 & A0 & Tl).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A0))as AtT.
destruct(QaF5.assigned_value _ _ _ _ A0)as(v0 & E0 & ->);cbn in E0;injection E0 as <-.
set(s0:=set_var(strlit "go")(ValWord(n2w 0))s)in *.
assert(Inv0:erase_inv s0 h hp out sec live kinds lo key klen level node top sp fp fs qs)by(apply erase_inv_set;[discriminate..|exact Inv]).
assert(Go0:has_word s0(strlit "go")(n2w 0))by apply bind_same.
rewrite erase_tail_shape in Tl,AtT;unfold er_tail in Tl,AtT.
assert(Nd0:has_word s0(strlit "node")node)by(apply bind_other;[discriminate|exact Nd]).
assert(GN:eval s0(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(node=n2w 0) then n2w 1 else n2w 0)))
by(pose proof Nd0 as X;unfold has_word in X;cbn[eval lv];rewrite X;reflexivity).
destruct(bool_decide(node=n2w 0))eqn:Z.
-  
left.
rewrite take_true in Tl by exact GN.
destruct(QaF5.assigned_value _ _ _ _ Tl)as(vr & Er & ->);cbn in Er;injection Er as <-.
exists hp,live,kinds,(n2w 0);split;[exact(del_step_same s _ h hp out sec live kinds lo eq_refl eq_refl eq_refl eq_refl Pool Paths Lim)|].
split;[apply bind_other;[discriminate|exact Go0]|split;[apply bind_same|split;[now left|split]]].
+ exact(top_res_cases s hp hp live kinds lo fs node(n2w 0)Ok Tr(or_introl eq_refl)).
+ split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact Tp]]|split;[exact St|]].
exact(dl_ok_carry s(set_var(strlit "res")(ValWord(n2w 0))s0)hp hp live kinds lo fs(fun _ _ X=>X)Ok).
- assert(Nz:node<>n2w 0)by(intro E1;apply(proj2(bool_decide_spec _))in E1;congruence).
assert(In:live node)by(destruct Lc as[E1|I];[contradiction|exact I]).
rewrite take_false in Tl by exact GN.
pose proof(reached_child _ _ _ _ _ _ AtT(branch_run _ _ _ s0 _ GN))as AtK;cbn in AtK.
unfold er_kind in Tl,AtK.
destruct(normal_decl _ _ _ _ _ _ Tl)as(vk & u & Ek & Body & ->).
destruct(load_word_eval s0(strlit "node")node 0 vk Nd0 Ek)as(tag & -> & Mt).
pose proof(reached_child _ _ _ _ _ _ AtK(dec_run _ _ _ _ s0 _ Ek eq_refl))as At1.
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=trie_block_tag(kinds node)).
{ destruct Mem as((Graph & _) & _);destruct(Graph node In)as(T & _);change(memory s0 node)with(memory s node)in Mt;rewrite Mt in T;exact T. }
subst tag.
set(s1:=set_var(strlit "k")(ValWord(trie_block_tag(kinds node)))s0)in *.
assert(Inv1:erase_inv s1 h hp out sec live kinds lo key klen level node top sp fp fs qs)by(apply erase_inv_set;[discriminate..|exact Inv0]).
assert(K1:has_word s1(strlit "k")(trie_block_tag(kinds node)))by apply bind_same.
assert(C1:code s1=guest_table)by exact C.
destruct(seq_done _ _ _ _ Body)as(u1 & Gd & Rest1).
assert(G0:eval s1(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(trie_block_tag(kinds node)=n2w 0) then n2w 1 else n2w 0)))
by(pose proof K1 as X;unfold has_word in X;cbn[eval lv];rewrite X;reflexivity).
assert(NH:kinds node<>hashed_block).
{ intro Hk;rewrite Hk in G0;cbn in G0.
refine(mpt_fail_taken(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))[panLang.Const(n2w 2)]s1 u1(n2w 1)C _ _ Gd);
[exact G0|intro E1;apply(f_equal w2n)in E1;vm_compute in E1;discriminate E1]. }
pose proof(mpt_fail_guard _ _ s1 u1 C Gd)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Gd))as At2.
destruct(seq_done _ _ _ _ Rest1)as(s2 & Iv & Disp).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Iv))as AtD.
pose proof Inv1 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Nd1 & _).
destruct(invalidate_call_words s1 s2 node C Nd1 Iv)as(Gl2 & _).
destruct(del_invalidate s1 s2 h hp out sec live kinds lo node C Pool Paths In Nd1 Iv)as(P2 & Q2 & L2 & D2 & B2 & Chg2 & K2).
assert(Hi2:forall a,w2n hp<=w2n a ->memory s2 a=memory s a).
{ intros a A;destruct(decide(memory s2 a=memory s1 a))as[E1|X];[exact E1|exfalso].
destruct(Chg2 a X)as(n & I & Lw & Up);pose proof(proj1 Blocks n I);lia. }
assert(Step01:del_step s s2 h hp out sec live kinds lo hp live kinds).
{ split;[exact P2|split;[exact Q2|split;[lia|split;[intros n I;now left|split;[intros n I;auto|split;[exact K2|split;[constructor;[exact Hi2|intros a _ Clear;destruct(decide(memory s2 a=memory s1 a))as[Yes|No];[exact Yes|exact(False_rect _ (Clear(Chg2 a No)))]]|split;[exact D2|split;[exact B2|exact Lim]]]]]]]]]. }
assert(Inv2:erase_inv s2 h hp out sec live kinds lo key klen level node top sp fp fs qs).
{ destruct Inv1 as(_ & _ & _ & _ & Ks1 & _ & K' & Kl' & Lv' & _ & Tp' & _ & St' & Ok' & _ & SP' & FP' & _).
split;[exact P2|split;[exact Q2|split;[exact Lo|split;[exact Lim|split;[exact(K2 _ _ Ks1)|split;[exact Le|]]]]]].
unfold has_word in K',Kl',Lv',Nd1,Tp'.
split;[unfold has_word;rewrite L2;exact K'|split;[unfold has_word;rewrite L2;exact Kl'|split;[unfold has_word;rewrite L2;exact Lv'|]]].
split;[unfold has_word;rewrite L2;exact Nd1|split;[unfold has_word;rewrite L2;exact Tp'|split;[exact Lc|split]]].
- exact(dl_stack_keep(memory s)(memory s2)top fs(fun a A=>Hi2 a ltac:(lia))St).
- split;[exact(dl_ok_carry s1 s2 hp hp live kinds lo fs K2 Ok')|split;[exact Tr|]].
split;[rewrite Gl2;exact SP'|split;[rewrite Gl2;exact FP'|split;[exact Rg|split;[exact SS|split;[exact SE|]]]]].
split;[exact(stack_above(memory s)(memory s2)qs(w2n sp)DS(fun a A=>Hi2 a ltac:(lia)))|exact(conj TQ Ln)]. }
pose proof Inv2 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Nd2 & Tp2 & _ & St2 & Ok2 & _).
assert(Go2:has_word s2(strlit "go")(n2w 0))by(unfold has_word;rewrite L2;exact(bind_other s0(strlit "k")_(strlit "go")(n2w 0)ltac:(discriminate)Go0)).
assert(K2w:has_word s2(strlit "k")(trie_block_tag(kinds node)))by(unfold has_word;rewrite L2;exact K1).
assert(G1:eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(if bool_decide(trie_block_tag(kinds node)=n2w 1) then n2w 1 else n2w 0)))
by(pose proof K2w as X;unfold has_word in X;cbn[eval lv];rewrite X;reflexivity).
assert(G2:eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(trie_block_tag(kinds node)=n2w 2) then n2w 1 else n2w 0)))
by(pose proof K2w as X;unfold has_word in X;cbn[eval lv];rewrite X;reflexivity).
 
assert(StopSame:forall t',memory t'=memory s2 ->globals t'=globals s2 ->memaddrs t'=memaddrs s2 ->be t'=be s2 ->
forall r,has_word t'(strlit "res")r ->(r=node \/r=n2w 0) ->has_word t'(strlit "go")(n2w 0) ->has_word t' top_key top ->
erase_stop s t' h hp out sec live kinds lo top fs).
{ intros t' Mm Gg Dd Bb r Rs Rv Gt Tt.
destruct(pool_same_state s2 t' h hp out sec live kinds lo Mm Gg Dd Bb P2 Q2)as(P3 & Q3 & K3).
exists hp,live,kinds,r;split;[exact(del_step_trans s s2 t' h hp out sec live kinds lo hp live kinds hp live kinds Step01(del_step_same s2 t' h hp out sec live kinds lo Mm Gg Dd Bb P2 Q2 Lim))|].
split;[exact Gt|split;[exact Rs|split;[destruct Rv as[->| ->];[right;exact In|now left]|split]]].
- exact(top_res_cases s hp hp live kinds lo fs node r Ok Tr ltac:(destruct Rv as[->| ->];[now right;left|now left])).
- split;[exact Tt|split;[rewrite Mm;exact St2|exact(dl_ok_carry s2 t' hp hp live kinds lo fs K3 Ok2)]]. }
destruct(kinds node)eqn:Kn;[contradiction| | |].
+  
left.
assert(G1':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(n2w 1)))by(rewrite G1;vm_compute;reflexivity).
rewrite take_true in Disp by exact G1'.
assert(C2:code s2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Iv);exact C).
destruct(erase_leaf_res s2 _ node C2 Nd2 Disp)as(Mm & Gg & Dd & Bb & (r & Rs & Rv) & Kp).
apply erase_stop_leave;[discriminate..|].
apply(StopSame _ Mm Gg Dd Bb r Rs Rv);[apply Kp;[discriminate|discriminate|exact Go2]|apply Kp;[discriminate|discriminate|exact Tp2]].
+  
assert(G1':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(n2w 0)))by(rewrite G1;vm_compute;reflexivity).
assert(G2':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(n2w 1)))by(rewrite G2;vm_compute;reflexivity).
rewrite take_false in Disp by exact G1';rewrite take_true in Disp by exact G2'.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ s2 _ G1'))as AtE1;cbn in AtE1.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ s2 _ G2'))as AtE;cbn in AtE.
destruct(erase_ext_arm start s2 _ h hp out sec live kinds lo key klen level node top sp fp fs qs M B AtE Inv2 In Nz Kn Disp)
as[(Mm & Gg & Dd & Bb & Rs & Kp)|(q & child & seg & sl & Inv3 & Go3 & Stay)].
* left;apply erase_stop_leave;[discriminate..|].
apply(StopSame _ Mm Gg Dd Bb node Rs(or_introl eq_refl));[apply Kp;[discriminate..|exact Go2]|apply Kp;[discriminate..|exact Tp2]].
* right;exists(level+sl)%w,child,q,q,((node,DExt seg sl)::fs),(q::qs).
split;[apply erase_inv_leave;[discriminate..|exact Inv3]|split;[apply leave_word;[discriminate|exact Go3]|]].
intros a Low Clear;pose proof Step01 as(_ & _ & _ & _ & _ & _ & Frame & _);exact(eq_trans (Stay a Low)(deletion_older Frame a Low Clear)).
+  
assert(G1':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(n2w 0)))by(rewrite G1;vm_compute;reflexivity).
assert(G2':eval s2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))by(rewrite G2;vm_compute;reflexivity).
rewrite take_false in Disp by exact G1';rewrite take_false in Disp by exact G2'.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ s2 _ G1'))as AtE1;cbn in AtE1.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ s2 _ G2'))as AtB;cbn in AtB.
destruct(erase_branch_arm start s2 _ h hp out sec live kinds lo key klen level node top sp fp fs qs M B AtB Inv2 In Nz Kn Disp)
as[(hp' & more & ks & r & Step & Lr & Rr & Rs & Kp)|(q & child & i & Inv3 & Go3 & Stay)].
* left;apply erase_stop_leave;[discriminate..|].
pose proof Step as(_ & _ & Gh & _ & _ & _ & Above & _ & _ & Lim').
exists hp',more,ks,r;split;[exact(del_step_trans s s2 _ h hp out sec live kinds lo hp live kinds hp' more ks Step01 Step)|].
split;[apply Kp;[discriminate|discriminate|exact Go2]|split;[exact Rs|split;[exact Lr|split]]].
-- exact(top_res_cases s hp hp live kinds lo fs node r Ok Tr ltac:(destruct Rr as[->|R];[now right;left|now right;right])).
-- split;[apply Kp;[discriminate|discriminate|exact Tp2]|split].
++ exact(dl_stack_keep(memory s2)_ top fs(fun a A=>Above a ltac:(lia))St2).
++ exact(dl_ok_step s2 _ h hp out sec live kinds lo hp' more ks hp fs Step Ok2).
* right;exists(level+n2w 1)%w,child,q,q,((node,DBranch i)::fs),(q::qs).
split;[apply erase_inv_leave;[discriminate..|exact Inv3]|split;[apply leave_word;[discriminate|exact Go3]|]].
intros a Low Clear;pose proof Step01 as(_ & _ & _ & _ & _ & _ & Frame & _);exact(eq_trans (Stay a Low)(deletion_older Frame a Low Clear)).
Qed.
Lemma erase_inv_clock {F}(s:state 64 F) h hp out sec live kinds lo key klen level node top sp fp fs qs:
erase_inv s h hp out sec live kinds lo key klen level node top sp fp fs qs ->erase_inv(dec_clock s)h hp out sec live kinds lo key klen level node top sp fp fs qs.
Proof.
intros(Pool & Paths & Lo & Lim & Ks & Le & K & Kl & Lv & Nd & Tp & Lc & St & Ok & Tr & R).
exact(conj Pool(conj Paths(conj Lo(conj Lim(conj Ks(conj Le(conj K(conj Kl(conj Lv(conj Nd(conj Tp(conj Lc(conj St
(conj(dl_ok_carry s(dec_clock s)hp hp live kinds lo fs(fun _ _ X=>X)Ok)(conj Tr R))))))))))))))).
Qed.
 
Theorem erase_loop_run {F}(start:state 64 F) h out sec lo key klen:
mapped start ->base_addr start=n2w sourceBase ->
forall s t hp live kinds level node top sp fp fs qs,reached QG.entry_call start erase_loop s ->
erase_inv s h hp out sec live kinds lo key klen level node top sp fp fs qs ->has_word s(strlit "go")(n2w 1) ->
evaluate(erase_loop,s)=(None,t) ->
exists hp' more ks r top' fs',witness_pool_at t h hp' out sec more ks /\witness_paths t(w2n hp')lo more ks /\
w2n hp<=w2n hp' /\w2n hp'<=w2n heap_limit /\(forall n,live n ->more n /\ks n=kinds n) /\(forall n,more n ->live n \/w2n hp<=w2n n) /\
has_word t(strlit "res")r /\live_child more r /\top_res_ok fs' r /\has_word t top_key top' /\dl_stack(memory t)top' fs' /\dl_ok t hp' hp more ks lo fs' /\(forall a,w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a).
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp live kinds level node top sp fp fs qs At Inv Go E.
unfold erase_loop in At,E.
assert(G:eval s descent_guard=Some(ValWord(n2w 1)))by(cbn[descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(erase_step,dec_clock s))as[[o|]u]eqn:Row.
- assert(Q:ordinary_with_bytes erase_step=true)by(vm_compute;reflexivity).
pose proof(byte_flow_sound erase_step Q _ _ _ Row)as Qo;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start erase_step(dec_clock s))
by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
destruct(erase_row start(dec_clock s)u h hp out sec live kinds lo key klen level node top sp fp fs qs M B Site(erase_inv_clock s h hp out sec live kinds lo key klen level node top sp fp fs qs Inv)Row)
as[(hp' & more & ks & r & Step & Go0 & Rs & Lr & Tr & Tp & St & Ok)|(level' & node' & top' & sp' & fs' & qs' & Inv' & Go1 & Stay)].
+ assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Go0;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-.
destruct Step as(P & Q & Gh & Fr & Sm & _ & Frame & _ & _ & Lim').
exists hp',more,ks,r,top,fs;split;[exact P|split;[exact Q|split;[exact Gh|split;[exact Lim'|split;[exact Sm|split;[exact Fr|split;[exact Rs|split;[exact Lr|split;[exact Tr|split;[exact Tp|split;[exact St|exact(conj Ok(deletion_older Frame))]]]]]]]]]]].
+ assert(Next:reached QG.entry_call start(While descent_guard erase_step)u)
by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(IH(clock u)ltac:(lia)u eq_refl t hp live kinds level' node' top' sp' fp fs' qs' Next Inv' Go1 E)
as(hp' & more & ks & r & tp & records & P & Q & Rise & L & Same & Born & R & Ch & Tr & Tp & Stack & Ok & Rest).
exists hp',more,ks,r,tp,records;split;[exact P|split;[exact Q|split;[exact Rise|split;[exact L|split;[exact Same|split;[exact Born|split;[exact R|split;[exact Ch|split;[exact Tr|split;[exact Tp|split;[exact Stack|split;[exact Ok|]]]]]]]]]]]];intros a Low Clear;exact(eq_trans(Rest a Low Clear)(Stay a Low Clear)).
Qed.
Import Qbi7 Qdk.
Definition del_body:prog 64:=Dec top_key One(panLang.Const(n2w 0))(Dec(strlit "res")One(panLang.Const(n2w 0))(Dec(strlit "go")One(panLang.Const(n2w 1))
(Seq erase_loop(Seq(While stack_guard erase_unwind)(panLang.Return(lv "res")))))).
Lemma del_body_shape:function_body guestFn__mpt_delete_node_body=del_body.
Proof. vm_compute;reflexivity. Qed.
Lemma erase_loop_no_return {F}(a b:state 64 F) w:evaluate(erase_loop,a)<>(Some(panSem.Return w),b).
Proof. intro R;assert(Q:ordinary_with_bytes erase_loop=true)by(vm_compute;reflexivity);exact(byte_flow_sound erase_loop Q _ _ _ R). Qed.
Lemma unwind_loop_no_return {F}(a b:state 64 F) w:evaluate(While stack_guard erase_unwind,a)<>(Some(panSem.Return w),b).
Proof. intro R;assert(Q:ordinary_with_bytes(While stack_guard erase_unwind)=true)by(vm_compute;reflexivity);exact(byte_flow_sound _ Q _ _ _ R). Qed.
 
Theorem witness_delete_body_framed {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level node ret:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached QG.entry_call start(function_body guestFn__mpt_delete_node_body)s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->path_fresh_floor lo<=w2n hp ->
witness_key_slice s(w2n hp)lo live kinds key klen ->w2n level<=w2n klen ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "klen")klen ->has_word s(strlit "level")level ->
live_child live node ->
evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
exists hp2 more ks r,ret=ValWord r /\witness_pool_at t h hp2 out sec more ks /\witness_paths t(w2n hp2)lo more ks /\
w2n hp<=w2n hp2 /\(forall n,live n ->more n /\ks n=kinds n) /\(forall n,more n ->live n \/w2n hp<=w2n n) /\live_child more r /\(forall a,w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a).
Proof.
intros M B Sites At Pool Paths Lo Ks Le Nd K Kl Lv Lc Run.
destruct(live_delete_entry_arenas start s M B Sites At)as(hp1 & fp & sp & (Hp1 & Fp & Sp) & Ord).
pose proof Pool as(Hp & _).
unfold heap_ptr_at in Hp;rewrite Hp in Hp1;injection Hp1 as <-.
destruct Ord as(OB & OH & OF & OS & OE & _).
assert(HLs:w2n heap_limit=scratchStart)by(vm_compute;reflexivity).
rewrite del_body_shape in Run,At;unfold del_body in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(We:forall k w,k<>top_key ->k<>strlit "res" ->k<>strlit "go" ->has_word s k w ->has_word entry k w).
{ intros k w X1 X2 X3 W;unfold entry;apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|exact W]]]. }
assert(Inv:erase_inv entry h hp out sec live kinds lo key klen level node(n2w 0)sp fp[][]).
{ split;[exact Pool|split;[exact Paths|split;[exact Lo|split;[lia|split;[exact Ks|split;[exact Le|]]]]]].
split;[apply We;[discriminate..|exact K]|split;[apply We;[discriminate..|exact Kl]|split;[apply We;[discriminate..|exact Lv]|]]].
split;[apply We;[discriminate..|exact Nd]|].
split;[unfold entry;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]|].
split;[exact Lc|split;[reflexivity|split;[exact Logic.I|split;[exact Logic.I|]]]].
split;[exact Sp|split;[exact Fp|split;[change scratchStart with 2952790016 in OF;lia|split;[exact OF|split;[exact OE|]]]]].
split;[exact Logic.I|split;[reflexivity|reflexivity]]. }
assert(Go:has_word entry(strlit "go")(n2w 1))by(unfold entry;apply bind_same).
destruct(seq_return_after _ _ _ _ _(fun a b w=>erase_loop_no_return a b w)Run)as(m & Lp & R2).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as AtL.
destruct(erase_loop_run start h out sec lo key klen M B entry m hp live kinds level node(n2w 0)sp fp[][]AtL Inv Go Lp)
as(hp' & more & ks & r & top' & fs' & P & Q & Gh & Lim' & Sm & Fr & Rs & Lr & Tr & Tp & St & Ok & Descent).
destruct(seq_return_after _ _ _ _ _(fun a b w=>unwind_loop_no_return a b w)R2)as(m2 & Uw & Ret).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Lp))as AtR.
pose proof(reached_child _ _ _ _ _ _ AtR(seq_left_run _ _ _))as AtU.
destruct(witness_unwind_loop start h out sec lo hp M B m m2 hp' more ks top' fs' r AtU P Q ltac:(lia)Gh Lim' Tp Rs St Ok Lr Tr Uw)
as(hp2 & more2 & ks2 & r2 & (P2 & Q2 & G2 & F2 & S2 & _ & Unwind & _) & R2' & L2 & _).
destruct(encoding_return m2 _(lv "res")r2 ret R2' Ret)as(-> & ->).
exists hp2,more2,ks2,r2;split;[reflexivity|split;[exact P2|split;[exact Q2|split;[lia|split]]]].
- intros n I;destruct(Sm n I)as(Mn & Kn);destruct(S2 n Mn)as(Mn2 & Kn2);split;[exact Mn2|congruence].
- split;[|split;[exact L2|]].
2:{ intros a Low Clear;change(memory m2 a=memory s a);rewrite(deletion_older Unwind a ltac:(lia));[exact(Descent a Low Clear)|].
intros(n & I & Cell);destruct(Fr n I)as[Old|New];[apply Clear;exists n;rewrite <-(proj2(Sm n Old));auto|lia]. }
intros n I;destruct(F2 n I)as[J|J];[destruct(Fr n J)as[X|X];[now left|right;lia]|right;lia].
Qed.
End Qa8h.

Module QbPs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaSF QapZ Qa0r QbF3 QaEi QaQF QR1 Qa6O Qa8g Qa98 QVl QCt Qaii Qarb Qa8h QakJ QtF QaOP QaSE QbN Qai QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv Qcj QU Qdb Qae.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation scalar:=QaEi.scalar_site.
Definition storage_deletion_frames {F}(start:state 64 F):Prop:=forall en s h out buf,
reached QG.entry_call start replay en ->lreach replay en storage_pass_loop s ->
has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
normal_region_phrase storage_pass_loop s(fun st=>storage_loop_graph st h out(n2w 1)buf)storage_delete_site.

Lemma reached_storage_mutation_graph {F}(start en caller:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->replay_path_registry start ->storage_deletion_frames start ->
reached QG.entry_call start replay en ->lreach replay en p caller ->(p=scalar \/p=storage_delete_site) ->
exists h out buf,has_word caller(strlit "mpt")h /\has_word caller(strlit "vbuf")buf /\w2n buf+96<dimword 64 /\
w2n h+16<=w2n buf /\storage_loop_graph caller h out(n2w 1)buf.
Proof.
intros M B P S Registry Delete Outer At Mark.
assert(Target:storage_replay_target p=true /\QapZ.mutation_mark p=true)by(destruct Mark as[->| ->];split;reflexivity).
destruct(Registry en Outer)as(ws & hp & lo & hi & Floor & Space & Heap & Lim & Fit & Hi & Ws & Layout & Frames).
destruct(initialized_storage_pass start en caller ws hp lo hi p M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At(proj1 Target))
as(s & h & out & buf & Visit & Tail & H & Buf & Cap & Room & Init).
destruct QapZ.pass_checked as(_ & MH & VH & _).
exists h,out,buf;split;[unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ MH Tail);exact H|].
split;[unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ VH Tail);exact Buf|split;[exact Cap|split;[exact Room|]]].
exact(storage_mutation_entry start en s caller h out (n2w 1)buf p M B Outer Visit H Buf Cap Room
(Delete en s h out buf Outer Visit H Buf Cap Room)Init Tail(proj2 Target)).
Qed.
Local Definition storage_set(p:prog 64):=match p with
|Call _ f (Var Local m::_)=>bool_decide(f=strlit "mpt_set") &&bool_decide(m=strlit "mpt")|_=>false end.
Local Example actual_setters:List.filter storage_set(subs replay)=[storage_insert_site;storage_delete_site].
Proof. vm_compute;reflexivity. Qed.

Theorem storage_setter_inputs {F}(start en caller:state 64 F)kind a b c d:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->replay_path_registry start ->storage_deletion_frames start ->
reached QG.entry_call start replay en ->
lreach replay en(Call kind(strlit "mpt_set")[Var Local(strlit "mpt");a;b;c;d])caller ->
exists h hp out root live kinds ptr len,has_word caller(strlit "mpt")h /\
eval caller c=Some(ValWord ptr) /\eval caller d=Some(ValWord len) /\
witness_path_graph_at caller h hp out root(n2w 1)live kinds /\setter_value hp h kinds live ptr len.
Proof.
intros M B P S Registry Delete Outer At.
pose proof(lreach_sub _ _ _ _ At)as In.
match type of In with List.In ?p _=>assert(Seen:List.In p(List.filter storage_set(subs replay)))by(apply filter_In;split;[exact In|reflexivity])end.
rewrite actual_setters in Seen;destruct Seen as[Eq|[Eq|[]]];injection Eq as <- <- <- <- <-.
- destruct(replay_storage_insert_region start en caller M B Outer At)as(st & Scalar & Info).
destruct(reached_storage_mutation_graph start en st scalar M B P S Registry Delete Outer Scalar(or_introl eq_refl))as(h & out & buf & H & Buf & Cap & Room & hp & root & live & kinds & Fit & Graph & Paths & Away).
destruct(Info h hp out root(n2w 1)live kinds buf _ H Buf Cap Graph Paths Away)as(n & _ & Ptr & Len & Handle & End & _ & Value).
do 8 eexists;exact(conj Handle(conj Ptr(conj Len(conj End Value)))).
- destruct(reached_storage_mutation_graph start en caller storage_delete_site M B P S Registry Delete Outer At(or_intror eq_refl))as(h & out & buf & H & _ & _ & _ & hp & root & live & kinds & _ & Graph & _).
do 8 eexists;exact(conj H(conj eq_refl(conj eq_refl(conj Graph(zero_setter hp h kinds live))))).
Qed.

Definition account_setter_publications {F}(start:state 64 F):Prop:=forall en caller kind a b c d,
reached QG.entry_call start replay en ->
lreach replay en(Call kind(strlit "mpt_set")[Var Local(strlit "state_mpt");a;b;c;d])caller ->
exists h,has_word caller(strlit "state_mpt")h /\published_handle_at caller h.

Theorem replay_setters_from_storage_passes {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->replay_path_registry start ->storage_deletion_frames start ->
account_setter_publications start ->witness_setters_owned start.
Proof.
intros M B P S Registry Delete Accounts kind key a b c d caller Which At.
destruct(reached_witness_setter_activation start caller kind key a b c d(proj1 M)Which At)as(en & Outer & Site).
destruct Which as[->| ->];[exact(Accounts en caller kind a b c d Outer Site)|].
destruct(storage_setter_inputs start en caller kind a b c d M B P S Registry Delete Outer Site)
as(h & hp & out & root & live & kinds & ptr & len & H & _ & _ & Graph & _).
exists h;split;[exact H|apply witness_paths_publish_handle;exists hp,out,root,(n2w 1),live,kinds;exact Graph].
Qed.
End QbPs.

Module Q6g.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF QbX QaV Qck QaP Qx3 Qan.
Import Qms QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import QmP QAW QA8 QBw Qnr Qax QeR QAk Qnv QbV Qp1.
Import QBE QyU QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.
Import QbgZ QaI Qag QbB Qi5 QgB Qci.
Import QCo QblX QbQ Qg7 QyV Qzk Qbi7 Qdk.
Import QCz QaT Qes.


Import QaW.
Import QIt.
Import QaiD Qab2 Qaez Qje QjG Qcc.
Import QXl.
Import QbuA Qaja.
Import QMX.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qau Qao.
Import QbxU QbxV Qat QaA.
Import QbFA QS9 QFt Q0u Qbdd Qadn QHf Q2c Qh9 QQ4 QvE QIk.
Import QcL Qa8h Qa1E QciY QcMX Qbyh Qaii Qats Qarb QaY6 QakJ Q2H.
Definition wrap_tail:prog 64:=match delete_wrapper with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma wrapper_shape:delete_wrapper=DecCall(strlit "mark")One(strlit "scratch_mark")[]wrap_tail.
Proof. vm_compute;reflexivity. Qed.
Import QAw Qad QtF.
Import alignment.
Lemma call_clock_nonzero {F} kind f args(s t:state 64 F):evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _);[|discriminate E].
destruct(lookup_code _ _ _) as [[p[ls sh]]|];[rewrite Z in E|];discriminate E.
Qed.
 
Lemma pool_release {F}(s t:state 64 F) h hp out sec live kinds lo:
memory t=memory s ->(forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->
witness_pool_at t h hp out sec live kinds /\witness_paths t(w2n hp)lo live kinds.
Proof.
intros Mm G D Be(P & O & R & K & Kn & Ap & Blocks & Fl & Mem & Sec) Paths.
split.
- split;[unfold heap_ptr_at in *;rewrite G by discriminate;exact P|split;[rewrite G by discriminate;exact O|]].
split;[exact R|split;[exact K|split;[exact Kn|split;[exact Ap|split;[exact Blocks|split;[exact Fl|split;[rewrite Mm;exact Mem|rewrite Mm;exact Sec]]]]]]].
- apply(witness_paths_writes s t(w2n hp)lo live kinds(w2n_lt hp)D Be);[intros a X;exfalso;apply X;rewrite Mm;reflexivity|intros;rewrite Mm;split;reflexivity|exact Paths].
Qed.
 
Theorem witness_delete_wrapper_framed {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level node ret:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached QG.entry_call start delete_wrapper s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->path_fresh_floor lo<=w2n hp ->
witness_key_slice s(w2n hp)lo live kinds key klen ->w2n level<=w2n klen ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "klen")klen ->has_word s(strlit "level")level ->
live_child live node ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->
exists hp2 more ks r,ret=ValWord r /\witness_pool_at t h hp2 out sec more ks /\witness_paths t(w2n hp2)lo more ks /\
w2n hp<=w2n hp2 /\(forall n,live n ->more n /\ks n=kinds n) /\(forall n,more n ->live n \/w2n hp<=w2n n) /\live_child more r /\(forall a,w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a).
Proof.
intros M B Sites At Pool Paths Lo Ks Le Nd K Kl Lv Lc E.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
rewrite wrapper_shape in E,At.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & mark & z & last & Args & Look & _ & Mark & _ & Next & Tail & ->).
cbn in Args;injection Args as <-.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->.
apply return_state in Mark;subst z.
unfold wrap_tail in Next,Tail;cbn in Next,Tail.
do 2 (lazymatch type of Tail with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ Next(dec_run k One e q en _ eq_refl eq_refl)) as Next2;
clear Tail Next;rename BodyRun into Tail;rename Next2 into Next end).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
pose proof(reached_child _ _ _ _ _ _ Next(seq_left_run _ _ _))as AtT.
pose proof(call_clock_nonzero _ _ _ caller mid Try)as Ck.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Wc:forall k w,k<>strlit "mark" ->k<>strlit "e" ->k<>strlit "res" ->has_word s k w ->has_word caller k w).
{ intros k w X1 X2 X3 W;unfold caller,has_word in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _);[congruence|]);exact W. }
assert(Visit:reached QG.entry_call start body(set_locals pars(dec_clock caller))).
{ eapply reached_child;[exact AtT|apply called_run with(rt:=sh);exists values;split;[exact A|split;[exact L|exact Ck]]]. }
cbn[extra.OPT_MMAP eval]in A.
assert(Nc:has_word caller(strlit "node")node)by(apply Wc;[discriminate..|exact Nd]).
assert(Kc:has_word caller(strlit "key")key)by(apply Wc;[discriminate..|exact K]).
assert(Klc:has_word caller(strlit "klen")klen)by(apply Wc;[discriminate..|exact Kl]).
assert(Lvc:has_word caller(strlit "level")level)by(apply Wc;[discriminate..|exact Lv]).
rewrite Nc,Kc,Klc,Lvc in A.
injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
assert(Cc:code caller=guest_table)by exact C.
unfold lookup_code in L;rewrite Cc,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Hw:has_word entry(strlit "node")node /\has_word entry(strlit "key")key /\has_word entry(strlit "klen")klen /\has_word entry(strlit "level")level).
{ unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N1 & K1 & Kl1 & Lv1).
destruct(witness_delete_body_framed start entry finish h hp out sec live kinds lo key klen level node rv M B Sites Visit Pool Paths Lo Ks Le N1 K1 Kl1 Lv1 Lc Inner)
as(hp2 & more & ks & r & -> & P & Q & Gh & Sm & Fr & Lr & Keep).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en) in *;destruct(returning_sequence a b done_ last ret eq_refl End) as(u & Release & Return) end.
assert(Cf:code done_=guest_table) by(change(code finish=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(released_other_globals done_ u _ Cf Release) as(Loc & Memory & Globals).
destruct(evaluate_invariants _ _ _ _ Release) as(Dom & _ & Endian & _).
assert(Res:has_word u(strlit "res")r) by(unfold has_word;rewrite Loc;unfold done_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return u _ (Var Local(strlit "res"))r ret Res Return) as(-> & ->).
destruct(pool_release done_ u h hp2 out sec more ks lo Memory Globals Dom Endian P Q)as(P' & Q').
exists hp2,more,ks,r;split;[reflexivity|split;[exact P'|split;[exact Q'|split;[exact Gh|split;[exact Sm|split;[exact Fr|split;[exact Lr|]]]]]]].
intros a Low Clear;change(memory u a=memory s a);rewrite Memory;exact(Keep a Low Clear).
Qed.
 


Theorem witness_delete_set_region_framed {F}(start s t:state 64 F) h hp out node sec live kinds key len region:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached QG.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->witness_path_graph_at s h hp out node sec live kinds ->
FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) ->
witness_paths s(w2n hp)region live kinds ->path_fresh_floor region<=w2n hp ->path_fresh_floor region<=w2n key ->aligned 3 key ->graph_key_buffer s(w2n hp)live kinds key len ->
evaluate(setter_delete,s)=(None,t) ->
exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\exists next more ks,witness_pool_at t h next out sec more ks /\witness_paths t(w2n next)region more ks /\ins_grown hp live kinds next more ks /\live_child more r /\(forall a,w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a).
Proof.
intros M B Sites At H Old G Pair Region LoH KLo KAl Buf E.
destruct G as(Hp & Out & Room & Low & Above & Apart & Blocks & Floor & Mem & Handle & Valid & SP & PA).
destruct Handle as(_ & Sec).
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0)]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Hw:has_word entry(strlit "node")node /\has_word entry(strlit "key")key /\has_word entry(strlit "klen")len /\has_word entry(strlit "level")(n2w 0)).
{ unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N & K & Kl & Lv).
assert(Fit:w2n key+w2n len<dimword 64).
{ destruct(proj1 Buf)as[->|(F1 & _)];[pose proof(w2n_lt key);change(w2n(@n2w 64 0))with 0;lia|pose proof(w2n_lt hp);lia]. }
assert(Pool:witness_pool_at entry h hp out sec live kinds)by exact(conj Hp(conj Out(conj Room(conj Low(conj Above(conj Apart(conj Blocks(conj Floor(conj Mem Sec))))))))).
assert(Ks:witness_key_slice entry(w2n hp)region live kinds key len)
by(split;[exact(proj1 Buf)|split;[exact(proj2 Buf)|intros a Ca;apply path_allowed_fresh;exact(nibble_cells_above key len _ a KAl KLo Fit Ca)]]).

destruct(witness_delete_wrapper_framed start entry z h hp out sec live kinds region key len(n2w 0)node v M B Sites Visit Pool Region LoH Ks
ltac:(change(w2n(@n2w 64 0))with 0;lia)N K Kl Lv Valid Run)as(hp2 & more & ks & r & -> & P2 & Q2 & Rise & Same & Born & L2 & Keep).
exists r;split;[apply bind_other;[discriminate|exact H]|split;[apply bind_same|]].
exists hp2,more,ks;exact(conj P2(conj Q2(conj(conj Rise(conj Same Born))(conj L2 Keep)))).
Qed.
End Q6g.

Module Qcvw.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QMX Qa73 Qs4 Qanf.
Import Qa6E.
Import QHf Qbrh Q2H.
Import alignment.
Import QOK QIk QQr QxZ.
Import Qaii Qad Qu6 Qats Qarb Qa4d Qbjv QaIy.
Theorem setter_binding_older_words {F}(start st before:state 64 F) handle hp out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
has_word st(strlit "m")handle ->heap_ptr_at st hp ->
FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+32<=w2n hp ->
child_run setter_body st setter_root_site before ->
forall a,key_workspace_end out<=w2n a ->w2n a+8<=w2n hp ->memory before a=memory st a.
Proof.
intros M B Site Hm Hp Out Room Edge.
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(setter_scratch_workspace start st setter_body M B eq_refl Site) as(Layout & o & _ & Output & x & X & Span).
rewrite Out in Output;injection Output as <-;rewrite Hp in X;injection X as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64) by(pose proof(w2n_lt hp);lia).
pose proof(key_conversion_frame entry z hp n val sponge_state_address sponge_pad_address sponge_frontier out) as Transfer.
assert(Window:forall a,key_workspace_end out<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory st a).
{ intros a Lo Hi;set(frame:=word_points_to a(memory st a)).
assert(Foot:owned_below frame hp) by(intros x0 ->;exact Hi).
assert(Safe:hash_permissions frame sponge_state_address sponge_pad_address out).
{ apply above_key_workspace;intros x0 ->;exact Lo. }
exact(Transfer frame C Hp Lim En Fit Layout Out OutBound Foot Safe eq_refl Exec). }
exact Window.
Qed.
End Qcvw.

Module QdcE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import Qaii Qb86 QakJ Qa1E Qb87 Qarb QJ Qaf QG QQ QvX Qms Qa0 QU QN QT QtF QOK Q2H QXl Qaja QaL Qat QaA QaT QaB QaY6 Qaez Qan QmP Qbq QeR Qma QaG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q6g Qa8h Qdk.
Import Qcvw QJZ QIk.
Theorem zero_setter_graph_and_words {F}(start s t:state 64 F)h hp out root sec live kinds end_ ret low:
key_workspace_end out<=low ->low<=w2n hp ->
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached QG.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")(n2w 0) ->has_word s(strlit "vlen")(n2w 0) ->
witness_path_graph_at s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths s(w2n hp)(OutsideInterval low (w2n h)end_)live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,witness_path_graph_at t h next out r sec more ks /\
witness_paths t(w2n next)(OutsideInterval low (w2n h)end_)more ks /\
ins_grown hp live kinds next more ks /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros FloorBound Below M B Sites At H P L Graph Gap Room Paths Run.
set(region:=OutsideInterval low (w2n h)end_)in *.
assert(Fit:path_fresh_floor region<=w2n hp).
{ unfold region;cbn[path_fresh_floor];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(returning_binding_route _ _ _ _ _ _ _ _ Run)as(en & last & Edge & Tail & ->).
pose proof Graph as(_ & Hash & _ & Above & _).
pose proof(setter_binding_older_words start s en h hp out M B At H (proj1 Graph) Hash ltac:(unfold key_workspace_end in Above;lia) Edge)as Older.
destruct(protected_key_binding start s en h hp out root sec live kinds (n2w 0) (n2w 0) region M B At H Graph (zero_setter hp h kinds live) Paths Fit Edge)
as(Hm & top & len & Data & Value & Key & Fresh & Al & Buf & Grow & Region).
assert(Locs:has_word en(strlit "vptr")(n2w 0) /\has_word en(strlit "vlen")(n2w 0)).
{ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path (path_code _ _ (proj1 M) _ _ At) Edge)as(pc & ls & rt & val & z & _ & _ & ->). unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr & Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & endstate & Read & Rest & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(setter_root_read en v Read)as(handle & old & Handle & Cell & ->).
unfold has_word in Handle;rewrite Hm in Handle;injection Handle as <-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (R & _) & _);exact R. }
rewrite Cell in Stored;injection Stored as <-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in *;destruct(returning_sequence p q caller endstate ret eq_refl Rest)as(before & Step & Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:has_word caller(strlit "m")h /\has_word caller(strlit "root")old /\has_word caller(strlit "vptr")(n2w 0) /\has_word caller(strlit "vlen")(n2w 0) /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,has_word;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah & Ar & Ap & An & Ak).
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 1)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(take_true _ _ _ _ G)in Step.
destruct(witness_delete_set_region_framed start caller before h top out old sec live kinds hp len region M B Sites Visit Ah Ar Data Ak Region ltac:(lia) Fresh Al Buf Step)
as(r & Hret & Rret & next & more & ks & Pool & New & (Rise & Same & Born) & Child & Outside).
destruct(publish_updated_floor_region before endstate h next out r sec more ks ret end_ low FloorBound Hret Rret Pool New Child Gap Store)as(Done & Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|split;[|]]].
2:{ intros w Lo Hi Away Clear;destruct(setter_store_trace before endstate h r ret Hret Rret Store)as(_ & _ & Writes).
change(memory endstate w=memory s w);rewrite Writes;destruct(decide(w=h));[contradiction|].
rewrite (Outside w ltac:(lia) Clear);exact(Older w Lo Hi). }
split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]].
Qed.
End QdcE.

Module Qbhp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QdcE Qdk Qaii QakJ Qa1E QjT Qarb QJ Qaf QG QQ Qan Qms Qa0 QU QN QT QtF.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Example setter_decl:FLOOKUP guest_table(strlit "mpt_set")=Some(
[(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(setter_body,One)).
Proof. vm_compute;reflexivity. Qed.

Import QIk.
Theorem returning_zero_setter_call_words {F}(start caller last:state 64 F) kind m address keylen body ls rt ret
h hp out root sec live kinds end_ low:
let args:=[Var Local m;address;keylen;panLang.Const(n2w 0);panLang.Const(n2w 0)] in
key_workspace_end out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
QJ.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
has_word caller m h ->
witness_path_graph_at caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths caller(w2n hp)(OutsideInterval low (w2n h)end_)live kinds ->
exists next r more ks,witness_path_graph_at last h next out r sec more ks /\
witness_paths last(w2n next)(OutsideInterval low (w2n h)end_)more ks /\
ins_grown hp live kinds next more ks /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory last w=memory caller w.
Proof.
intros args FloorBound Below M B Sites At Enter Run H Graph Gap Fit Paths.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(checked_scalar_call_argument caller _ args body ls rt _ _ _ 0%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(handle & -> & Handle & Hm).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(ptr & _ & Pointer & Vp).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(size & _ & Size & Vn).
change(FLOOKUP(locals caller)m=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as <-.
injection Pointer as <-. injection Size as <-.
refine(zero_setter_graph_and_words start (set_locals ls(dec_clock caller))last h hp out root sec live kinds end_ ret low FloorBound Below
M B Sites _ Hm Vp Vn Graph Gap Fit Paths Run).
exact(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)).
Qed.
Theorem returning_zero_setter_call_floor {F}(start caller last:state 64 F) kind m address keylen body ls rt ret
h hp out root sec live kinds end_ low:
let args:=[Var Local m;address;keylen;panLang.Const(n2w 0);panLang.Const(n2w 0)] in
key_workspace_end out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
QJ.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
has_word caller m h ->
witness_path_graph_at caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths caller(w2n hp)(OutsideInterval low (w2n h)end_)live kinds ->
exists next r more ks,witness_path_graph_at last h next out r sec more ks /\
witness_paths last(w2n next)(OutsideInterval low (w2n h)end_)more ks /\
ins_grown hp live kinds next more ks.
Proof.
intros args Floor Below M B Sites At Enter Run H Graph Gap Fit Paths.
destruct(returning_zero_setter_call_words start caller last kind m address keylen body ls rt ret h hp out root sec live kinds end_ low Floor Below M B Sites At Enter Run H Graph Gap Fit Paths)as(n & r & l & k & G & P & Growth & _).
exists n,r,l,k;auto.
Qed.
Theorem returning_zero_setter_call {F}(start caller last:state 64 F) kind m address keylen body ls rt ret
h hp out root sec live kinds end_:
let args:=[Var Local m;address;keylen;panLang.Const(n2w 0);panLang.Const(n2w 0)] in
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
QJ.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
has_word caller m h ->
witness_path_graph_at caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths caller(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)end_)live kinds ->
exists next r more ks,witness_path_graph_at last h next out r sec more ks /\
witness_paths last(w2n next)(OutsideInterval(key_workspace_end out)(w2n h)end_)more ks /\
ins_grown hp live kinds next more ks.
Proof.
intros args M B Sites At Enter Run H Graph.
pose proof Graph as(_ & _ & Room & Low & _).
exact(returning_zero_setter_call_floor start caller last kind m address keylen body ls rt ret h hp out root sec live kinds end_ _ (N.le_refl _) ltac:(lia) M B Sites At Enter Run H Graph).
Qed.
End Qbhp.

Module QciZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbBU Qa8f QaDL QaWt Qa6N Qa1D QbPs Qad QaSF QapZ Qa0r QbF3 QaEi QaQF QR1 Qa6O Qa8g Qa98 QVl QCt Qaii Qarb Qa8h QakJ QtF QaOP QaSE QbN Qai QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv Qcj QU Qdb Qae.
Import Qbhp Qdk Qf3 QnC.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem normal_account_deletion {F}(start en s:state 64 F)h out sec:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached QG.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
normal_region_phrase account_tail s(fun st=>account_loop_graph st h out sec)account_delete_site.
Proof.
intros M B Sites Outer Visit H caller t At(hp & root & live & kinds & Graph & Paths)Run.
destruct(call_none _ _ _ _ Run)as(body & ls & rt & ret & last & Enter & Exec & ->).
assert(Reached:reached QG.entry_call start account_delete_site caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply lreach_reached;[exact Visit|exact At]. }
assert(Handle:has_word caller(strlit "state_mpt")h).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 QaDL.account_checked)At);exact H. }
pose proof(proj1(proj2(proj2 Graph)))as Room.
destruct(returning_zero_setter_call start caller last (Some(None,None))(strlit "state_mpt")(Var Local(strlit "addr3"))(panLang.Const(n2w 20))
body ls rt ret h hp out root sec live kinds(w2n h+16)
M B Sites Reached Enter Exec Handle Graph ltac:(lia) Room Paths)
as(next & r & more & ks & End & Safe & _).
exists next,r,more,ks;exact(conj End Safe).
Qed.
End QciZ.

Module Qbdu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qajv QaB Qag Qaf QJ Qac QkD Qan0 Qaa QN Qa2V Qao.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Abbreviation cached_root:=(function_body guestFn_cache_get_root).

Local Definition read_cached_root:prog 64:=
DecCall(strlit "r")One(strlit "ws_storage_root_of")[loc "addr"](panLang.Return(loc "r")).
Local Definition cache_root_tail:prog 64:=
Seq(If(Cmp Equal(loc "has")(Const(n2w 0)))(panLang.Return(Var Global(strlit "empty_trie_root")))Skip)read_cached_root.

Local Example storage_root_frame_shape:
storage_root_body=DecCall(strlit "a")One(strlit "ws_get_account_optional")[loc "addr"]storage_root_tail.
Proof. reflexivity. Qed.

Local Example cache_root_frame_shape:
cached_root=DecCall(strlit "has")One(strlit "htab_has")[loc "cache";loc "addr"]cache_root_tail.
Proof. reflexivity. Qed.

Local Example storage_frame_decls:
FLOOKUP guest_table(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(optional_account_body,One)) /\
FLOOKUP guest_table(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(storage_root_body,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma pure_state_frame {F}(s t:state 64 F)p r:
read_only(fun _=>false)p=true ->code s=guest_table ->
evaluate(p,s)=(r,t) ->state_frame t=state_frame s.
Proof.
intros Checked Code Run.
exact(pure_frame p Checked s t r Code Run).
Qed.

Definition optional_account_frame {F}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop):Prop:=
forall en fin ret,reached root start optional_account_body en ->
evaluate(optional_account_body,en)=(Some(panSem.Return ret),fin) ->P en ->P fin.

Theorem storage_root_state_frame {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=guest_table ->
(forall a b,state_frame b=state_frame a ->P a ->P b) ->
optional_account_frame storage_root_body s P ->
P s ->evaluate(storage_root_body,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite storage_root_frame_shape in Run.
destruct(returning_binding_state _ _ _ _ _ storage_root_body s s t ret
ltac:(rewrite <-storage_root_frame_shape;apply reached_root) Run)
as(vs & body & ls & rt & value & mid & last & _ & Lookup & Enter & Body & Later & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code(proj1 storage_frame_decls)Lookup)as ->.
pose proof(Optional _ mid value Enter Body (Frame s (set_locals ls(dec_clock s)) eq_refl Own))as Keep.
pose proof(path_code _ _ Code _ _ Later)as C.
lazymatch type of Tail with evaluate(_,?next)=_=>set(z:=next)in * end.
pose proof(pure_state_frame z last storage_root_tail _ eq_refl C Tail)as Pure.
exact(Frame mid (leave_local s last(strlit "a")) Pure Keep).
Qed.

Theorem cache_root_state_frame {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=guest_table ->
(forall a b,state_frame b=state_frame a ->P a ->P b) ->
optional_account_frame cached_root s P ->
P s ->evaluate(cached_root,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite cache_root_frame_shape in Run.
destruct(returning_binding_state _ _ _ _ _ cached_root s s t ret
ltac:(rewrite <-cache_root_frame_shape;apply reached_root) Run)
as(vs & body & ls & rt & value & mid & last & _ & Lookup & Enter & Body & Later & Tail & ->).
set(z:=set_var(strlit "has")value(set_locals(locals s)mid))in *.
rewrite Code in Lookup.
pose proof(ProofBatch0063.Qan0.replay_readers_sound (strlit "htab_has") eq_refl vs body ls rt Lookup
(set_locals ls(dec_clock s)) mid (Some(panSem.Return value)) Code Body)as Read.
assert(OwnZ:P z)by(exact(Frame s z Read Own)).
assert(CodeZ:code z=guest_table)by exact(path_code _ _ Code _ _ Later).
unfold cache_root_tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(If ?guard ?left ?right,z)] =>
set(q:=If guard left right)in * end.
destruct(evaluate(q,z))as[[out|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(Frame z (leave_local s u(strlit "has"))
(pure_state_frame z u q _ eq_refl CodeZ Guard)OwnZ).
- assert(Next:reached cached_root s read_cached_root u).
{ change(reached cached_root s(Seq q read_cached_root)z)in Later.
exact(reached_child _ _ _ _ _ _ Later (seq_right_run _ _ _ _ Guard)). }
pose proof(pure_state_frame z u q _ eq_refl CodeZ Guard)as G.
pose proof(path_code _ _ Code _ _ Next)as CodeU.
unfold read_cached_root in Tail.
destruct(returning_binding_state _ _ _ _ _ cached_root s u last ret Next Tail)
as(vs' & callee & ls' & rt' & result & post & fin & _ & L & At & Body' & Later' & Tail' & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ CodeU(proj2 storage_frame_decls)L)as ->.
set(inner:=set_locals ls'(dec_clock u))in *.
assert(Inner:P inner)by exact(Frame z inner G OwnZ).
assert(Local:optional_account_frame storage_root_body inner P).
{ intros a b v Visit E OwnA;exact(Optional a b v (reached_trans _ _ _ _ _ _ At Visit)E OwnA). }
pose proof(storage_root_state_frame inner post result P CodeU Frame Local Inner Body')as Post.
lazymatch type of Tail' with evaluate(?phrase,?state)=_=>set(next:=state)in * end.
pose proof(path_code _ _ Code _ _ Later')as CodeNext.
exact(Frame post (leave_local s (leave_local u fin(strlit "r"))(strlit "has"))
(pure_state_frame next fin(panLang.Return(loc "r"))_ eq_refl CodeNext Tail')Post).
Qed.
End Qbdu.

Module QatJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbBU Qa8f QaDL QaWt Qa6N Qa1D QbPs Qad QaSF QapZ Qa0r QbF3 QaEi QaQF QR1 Qa6O Qa8g Qa98 QVl QCt Qaii Qarb Qa8h QakJ QtF QaOP QaSE QbN Qai QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv Qcj QU Qdb Qae.
Import Qbhp Qdk Qf3 QnC.
Import QciZ Qbdu Qer QIt Qao Qa2V Qac.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition account_table_site:=Call(Some(None,None))(strlit "htab_set")[loc "cache";RField 1(loc "s2");Const(n2w 1)].
Definition account_cache_site:=Call(Some(Some(Local,strlit "sr2"),None))(strlit "cache_get_root")[loc "cache";loc "addr3"].
Local Example cached_root_decl:FLOOKUP guest_table(strlit "cache_get_root")=
Some([(strlit "cache",One);(strlit "addr",One)],(function_body guestFn_cache_get_root,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example writers:List.filter QaDL.plain_writer(subs account_tail)=[account_table_site;account_delete_site;account_cache_site].
Proof. vm_compute;reflexivity. Qed.

Theorem account_replay_writers {F}(start en s:state 64 F)h out sec:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached QG.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
normal_region_phrase account_tail s(fun st=>account_loop_graph st h out sec)account_table_site ->
Qbdu.optional_account_frame account_tail s(fun st=>account_loop_graph st h out sec) ->
account_plain_frames s h out sec /\account_optional_frame s h out sec.
Proof.
intros M B Sites Outer Visit H Table Optional.
assert(Code:code s=guest_table)by exact(lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer)Visit).
split.
- intros p Mark caller t At Own Run.
assert(In:List.In p(List.filter QaDL.plain_writer(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite writers in In;destruct In as[<-|[<-|[<-|[]]]].
+ exact(Table caller t At Own Run).
+ exact(normal_account_deletion start en s h out sec M B Sites Outer Visit H caller t At Own Run).
+ destruct(assignment_call _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & Args & Lookup & Body & ->).
pose proof(lreach_code _ _ _ _ Code At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C cached_root_decl Lookup)as ->.
assert(R:reached account_tail s(function_body guestFn_cache_get_root)(set_locals ls(dec_clock caller))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ At)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Lookup|eapply assigned_call_clock;exact Run]]]. }
apply(cache_root_state_frame (set_locals ls(dec_clock caller))z val(fun st=>account_loop_graph st h out sec) C).
* intros a b Eq;exact(QaDL.account_frame a b h out sec Eq).
* intros a b v Reach;exact(Optional a b v(reached_trans _ _ _ _ _ _ R Reach)).
* exact Own.
* exact Body.
- intros key sh args tail caller u At Edge Own.
pose proof(lreach_code _ _ _ _ Code At)as C.
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _ |- _ =>pose proof Enter as(vs & _ & Lookup & _)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C(proj1 Qbdu.storage_frame_decls)Lookup)as Eq;subst.
match goal with Enter:QJ.entry_call caller _ _ _ _ ?rt |- _ =>
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ At)
(bound_run key (shape_of val) _ args tail caller _ ls rt Enter))as Inner end.
exact(Optional _ u0 val Inner H9 Own).
Qed.
End QatJ.

Module QbPt.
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
Import QU QN QT QZ Qac Qat Qdt QaD Qba Qkl QaT Qft.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import QavR.
Lemma item_result_fields {F}(s t:state 64 F)ret:
evaluate(function_body guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/exists key value,ret=panSem.RStruct[ValWord(n2w 1);key;value].
Proof.
change(evaluate(Seq(If item_guard_expr no_item Skip)item_leaf_tail,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key value,ret=panSem.RStruct[ValWord(n2w 1);key;value]).
intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body]in Run;destruct(eval s item_guard_expr)as[[[test]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body no_item eval extra.OPT_MMAP]in Run;injection Run as <- _;now left.
- rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
do 4(let v:=fresh "v" in let u:=fresh "u" in let R:=fresh "R" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & _ & R & ->);clear Run;rename R into Run).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in Run;rewrite !FLOOKUP_UPDATE in Run;cbn in Run.
destruct(_<=?_)in Run;[injection Run as <- _;right;do 2 eexists;reflexivity|discriminate Run].
Qed.
End QbPt.

Module Qaw4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import Qls QcMK QatJ QaDL Q15 Qdb Qcj QdR Qa9 Qdv QjT QJ QavR QbPt QaH Qar Qcvn Qb1l QaoD.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation args:=([Var Local(strlit "sw");Var Local(strlit "i")]:list(exp 64)).
Definition storage_cache_site:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "cache");Var Local(strlit "addr");Const(n2w 1)].
Local Definition writes_cache_addr(p:prog 64):=match p with Call _ f [_;Var Local k;_]=>bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "addr")|_=>false end.
Local Definition takes_address(p:prog 64):=match p with Dec k _ (RField 1(Var Local x)) _=>bool_decide(k=strlit "addr") &&bool_decide(x=strlit "s")|_=>false end.
Local Definition reads_storage_item(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "s") &&bool_decide(f=strlit "htab_item")|_=>false end.
Definition storage_cache_item:=Eval vm_compute in List.hd Skip(List.filter reads_storage_item(subs replay)).
Definition storage_cache_address:=Eval vm_compute in List.hd Skip(List.filter takes_address(subs replay)).
Definition storage_item_tail:=match storage_cache_item with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition storage_address_tail:=match storage_cache_address with Dec _ _ _ q=>q|_=>Skip end.
Local Example key_origin_checks:
inside_mark takes_address writes_cache_addr replay=true /\List.filter takes_address(subs replay)=[storage_cache_address] /\
inside_mark reads_storage_item takes_address replay=true /\List.filter reads_storage_item(subs replay)=[storage_cache_item] /\
keeps_local(strlit "s")storage_item_tail &&nobind(strlit "s")storage_item_tail=true /\
keeps_local(strlit "addr")storage_address_tail &&nobind(strlit "addr")storage_address_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example item_proto:FLOOKUP guest_table(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(function_body guestFn_htab_item,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition storage_root_write:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "new_roots");Var Local(strlit "addr");Var Local(strlit "root")].
Import QaP.
Theorem storage_replay_item_key_history (roots:bool){F}(en caller:state 64 F)fence key:
mapped en ->lreach replay en (if roots then storage_root_write else storage_cache_site) caller ->has_word caller(strlit "addr")key ->
(forall s,lreach replay en storage_cache_item s ->clock caller<=clock s ->exists row,has_word s(strlit "sw")(table_address row) /\reusable_instance_ready s fence row /\table_bytes row=20) ->
w2n key+20+7<=w2n fence.
Proof.
intros M Site Key Source;destruct key_origin_checks as(EncA & SitesA & EncI & SitesI & KeepS & KeepA).
destruct(lexical_enclosing_site takes_address writes_cache_addr replay en caller _ EncA Site ltac:(destruct roots;reflexivity))as(q & a & Mark & A & Path).
assert(In:List.In q(List.filter takes_address(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ A)|exact Mark]).
rewrite SitesA in In;destruct In as[<-|[]].
destruct(lreach_dec (strlit "addr")One(RField 1(Var Local(strlit "s")))storage_address_tail a _ caller Path)
as[(Bad & _)|(v & Read & Rest)];[destruct roots;discriminate Bad|].
unfold has_word in Key;rewrite(lreach_lkeep _ _ _ _ _ KeepA Rest)in Key;cbn[set_var set_locals locals]in Key;rewrite FLOOKUP_UPDATE in Key;injection Key as ->.
destruct(lexical_enclosing_site reads_storage_item takes_address replay en a storage_cache_address EncI A eq_refl)as(q & s & MarkI & At & PathI).
assert(In:List.In q(List.filter reads_storage_item(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact MarkI]).
rewrite SitesI in In;destruct In as[<-|[]].
destruct(Source s At ltac:(pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ PathI))as Earlier;pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Path))as Later;lia))as(row & R & Ready & Size);pose proof(lreach_code _ _ _ _ (proj1 M)At)as Code.
destruct(lreach_deccall (strlit "s")(Comb[One;One;One])(strlit "htab_item")args storage_item_tail s _ a PathI)
as[(Bad & _)|(body & ls & rt & val & z & Enter & Body & _ & Tail)];[discriminate Bad|].
destruct(checked_scalar_call_argument s _ args body ls rt _ _ _ 0%nat _ _ Code Enter item_proto eq_refl eq_refl)
as(tab & -> & Addr & T);change(has_word s(strlit "sw")tab)in Addr;unfold has_word in Addr,R;rewrite R in Addr;injection Addr as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 1%nat _ _ Code Enter item_proto eq_refl eq_refl)as(idx & _ & _ & I).
pose proof(lreach_lkeep _ _ _ _ _ KeepS Tail)as Same.
cbn[eval]in Read;rewrite Same in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(item_result_fields _ _ _ Body)as[->|(k & v & Eq)];subst.
- cbn[empty_item]in Read;injection Read as <-;destruct Ready as(Base & _ & _ & _ & _ & _ & _ & End & pos & nx & live & slots & ((Tn & No & Eo) & _) & _).
change sourceBase with 2701131776 in Base;change(w2n(n2w 0:word 64))with 0;lia.
- change(Some k=Some(ValWord key))in Read;injection Read as ->.
set(entry:=set_locals ls(dec_clock s));assert(Re:reusable_instance_ready entry fence row)by exact(ready_same_memory s entry fence row Ready eq_refl eq_refl eq_refl).
pose proof(earlier_item_key entry z fence row idx key v Re T I Body)as Bound;now rewrite Size in Bound.
Qed.
Theorem storage_replay_item_key (roots:bool){F}(en caller:state 64 F)fence key:
mapped en ->lreach replay en (if roots then storage_root_write else storage_cache_site) caller ->has_word caller(strlit "addr")key ->
(forall s,lreach replay en storage_cache_item s ->exists row,has_word s(strlit "sw")(table_address row) /\reusable_instance_ready s fence row /\table_bytes row=20) ->
w2n key+20+7<=w2n fence.
Proof. intros M At K Source;exact(storage_replay_item_key_history roots en caller fence key M At K(fun s Reach _=>Source s Reach)). Qed.
End Qaw4.

Module QavV.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QcMK QatJ QaDL Q15 Qdb Qcj QdR Qa9 Qdv QjT QJ QavR QbPt QaH Qar Qcvn Qb1l QaoD.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation args:=([Var Local(strlit "sw");Var Local(strlit "i")]:list(exp 64)).
Local Definition item_parent (p:prog 64):bool:=match p with DecCall key _ f _ _ =>
bool_decide(key=strlit "s2") &&bool_decide(f=strlit "htab_item")|_=>false end.
Local Definition cache_site (p:prog 64):bool:=match p with Call _ f [_;RField 1(Var Local k);_] =>
bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "s2")|_=>false end.
Definition account_cache_item:=Eval vm_compute in List.hd Skip(List.filter item_parent(subs replay)).
Definition account_item_tail:=match account_cache_item with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example item_encloses:inside_mark item_parent cache_site replay=true /\List.filter item_parent(subs replay)=[account_cache_item] /\
keeps_local(strlit "s2")account_item_tail &&nobind(strlit "s2")account_item_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example item_proto:FLOOKUP guest_table(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(function_body guestFn_htab_item,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QaP.
Theorem account_cache_item_key_history {F}(en caller:state 64 F)fence key:
mapped en ->lreach replay en account_table_site caller ->eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord key) ->
(forall s,lreach replay en account_cache_item s ->clock caller<=clock s ->exists row,has_word s(strlit "sw")(table_address row) /\reusable_instance_ready s fence row /\table_bytes row=20) ->
w2n key+20+7<=w2n fence.
Proof.
intros M Site Key Source.
destruct(lexical_enclosing_site item_parent cache_site replay en caller account_table_site(proj1 item_encloses)Site eq_refl)as(q & s & Mark & At & Path).
assert(In:List.In q(List.filter item_parent(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 item_encloses))in In;destruct In as[<-|[]].
destruct(Source s At ltac:(exact(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Path))))as(row & R & Ready & Size);pose proof(lreach_code _ _ _ _ (proj1 M)At)as Code.
destruct(lreach_deccall (strlit "s2")(Comb[One;One;One])(strlit "htab_item")args account_item_tail s _ caller Path)
as[(Bad & _)|(body & ls & rt & val & z & Enter & Body & _ & Tail)];[discriminate Bad|].
destruct(checked_scalar_call_argument s _ args body ls rt _ _ _ 0%nat _ _ Code Enter item_proto eq_refl eq_refl)
as(tab & -> & Addr & T);change(has_word s(strlit "sw")tab)in Addr;unfold has_word in Addr,R;rewrite R in Addr;injection Addr as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 1%nat _ _ Code Enter item_proto eq_refl eq_refl)as(idx & _ & _ & I).
pose proof(lreach_lkeep _ _ _ _ _ (proj2(proj2 item_encloses))Tail)as Same.
cbn[eval]in Key;rewrite Same in Key;cbn[set_var set_locals locals]in Key;rewrite FLOOKUP_UPDATE in Key.
destruct(item_result_fields _ _ _ Body)as[->|(k & v & Eq)];subst.
- cbn[empty_item]in Key;injection Key as <-;destruct Ready as(Base & _ & _ & _ & _ & _ & _ & End & pos & nx & live & slots & ((Tn & No & Eo) & _) & _).
change sourceBase with 2701131776 in Base;change(w2n(n2w 0:word 64))with 0;lia.
- change(Some k=Some(ValWord key))in Key;injection Key as ->.
set(entry:=set_locals ls(dec_clock s));assert(Re:reusable_instance_ready entry fence row)by exact(ready_same_memory s entry fence row Ready eq_refl eq_refl eq_refl).
pose proof(earlier_item_key entry z fence row idx key v Re T I Body)as Bound;now rewrite Size in Bound.
Qed.

Theorem account_cache_item_key {F}(en caller:state 64 F)fence key:
mapped en ->lreach replay en account_table_site caller ->eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord key) ->
(forall s,lreach replay en account_cache_item s ->exists row,has_word s(strlit "sw")(table_address row) /\reusable_instance_ready s fence row /\table_bytes row=20) ->
w2n key+20+7<=w2n fence.
Proof. intros M At K Source;exact(account_cache_item_key_history en caller fence key M At K(fun s Reach _=>Source s Reach)). Qed.
End QavV.

Module Qci0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbBU Qa8f QaDL QaWt Qa6N Qa1D QbPs Qad QaSF QapZ Qa0r QbF3 QaEi QaQF QR1 Qa6O Qa8g Qa98 QVl QCt Qaii Qarb Qa8h QakJ QtF QaOP QaSE QbN Qai QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv Qcj QU Qdb Qae.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition account_loop_frames {F}(start:state 64 F):Prop:=forall en s h out,
reached QG.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
account_plain_frames s h out(n2w 1) /\ account_optional_frame s h out(n2w 1).

Lemma account_mutation_graph {F}(start en caller:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->replay_path_registry start -> account_loop_frames start ->
reached QG.entry_call start replay en ->lreach replay en p caller ->account_mutation p=true ->
exists h out,has_word caller(strlit "state_mpt")h /\account_loop_graph caller h out(n2w 1).
Proof.
intros M B P S Registry Frames Outer At Target.
destruct(Registry en Outer)as(ws & hp & lo & hi & Floor & Space & Heap & Lim & Fit & Hi & Ws & Layout & Calls).
destruct(initialized_account_tail start en caller ws hp lo hi p M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Calls At Target)
as(s & h & out & Visit & Tail & H & Init).
destruct(Frames en s h out Outer Visit H)as(Plain & Optional).
exists h,out;split.
- unfold has_word;assert(K:keeps_local(strlit "state_mpt")account_tail && nobind(strlit "state_mpt")account_tail=true)by(vm_compute;reflexivity);rewrite(lreach_lkeep _ _ _ _ _ K Tail);exact H.
- exact(account_mutation_entry start en s caller h out(n2w 1)p M B Outer Visit H Plain Optional Init Tail Target).
Qed.

Local Definition state_set(p:prog 64):=match p with
|Call _ f (Var Local m::_)=>bool_decide(f=strlit "mpt_set") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Example actual_accounts:List.filter state_set(subs replay)=
[account_insert_site(RField 1(loc "s2"))(strlit "enc")(strlit "n");account_delete_site;account_insert_site(loc "addr3")(strlit "enc2")(strlit "n2")].
Proof. vm_compute;reflexivity. Qed.

Theorem account_publications_from_loop {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->replay_path_registry start ->account_loop_frames start ->
account_setter_publications start.
Proof.
intros M B P S Registry Frames en caller kind a b c d Outer At.
pose proof(lreach_sub _ _ _ _ At)as In.
match type of In with List.In ?p _=>assert(Seen:List.In p(List.filter state_set(subs replay)))by(apply filter_In;split;[exact In|reflexivity])end.
rewrite actual_accounts in Seen;destruct Seen as[Eq|[Eq|[Eq|[]]]];injection Eq as <- <- <- <- <-.
2:{ destruct(account_mutation_graph start en caller _ M B P S Registry Frames Outer At eq_refl)as(h & out & H & hp & root & live & kinds & G & _).
exists h;split;[exact H|apply witness_paths_publish_handle;do 6 eexists;exact G]. }
all:destruct(replay_account_insert_value start en caller _ _ _ M B Outer At)as(st & site & hp & Parent & Heap & Value);
destruct(account_mutation_graph start en st _ M B P S Registry Frames Outer Parent eq_refl)as(h & out & H & ptr & root & live & kinds & G & _);
pose proof(proj1 G)as Hp;unfold heap_ptr_at in Hp,Heap;rewrite Hp in Heap;injection Heap as <-;
destruct(Value h out root(n2w 1)live kinds H G)as(n & _ & _ & _ & Handle & End & _);
exists h;split;[exact Handle|apply witness_paths_publish_handle;do 6 eexists;exact End].
Qed.
End Qci0.

Module Qcvx.
Import Base.
Import words.
Import panSem.
Import QaIy Qaii Qats QaG Qma QQr QOK QHf QIk QaDJ Qat Qs4 QZ Qad Qu6 QtF.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QaWt QaHb QakJ QN QT Qaf.
Theorem account_graph_interval_frame {F}(s t:state 64 F)h hp out root sec live kinds next p r:
witness_path_graph_at s h hp out root sec live kinds ->
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
aligned 3 hp ->heap_ptr_at t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(r,t) ->
(forall a,key_workspace_end out<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
account_loop_graph t h out sec.
Proof.
intros Graph Paths Al Next Rise Hash Run Keep.
pose proof Graph as(_ & _ & Room & Low & Above & _ & Blocks & _ & _ & _ & _ & Stored & _).
set(writes:=fun a:word 64=>~(key_workspace_end out<=w2n a /\w2n a+8<=w2n hp)).
assert(Nodes:disjoint_cells(cells(witness_memory h hp kinds live))writes).
{ intros a(n & In & L & R)W;apply W;specialize(Above n In);pose proof(proj1 Blocks n In);lia. }
assert(Head:disjoint_cells(cells(trie_handle h root sec))writes).
{ intros a[->| ->]W;apply W;[lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Slices:disjoint_cells(witness_path_cells s live kinds)writes).
{ intros a At W;apply W;split;[exact(proj1(region_path_address _ _ _ _ _ _ _ _ Paths At))|].
destruct At as(n & key & len & In & K & P & L & Cell).
destruct(Stored n In K)as(k & l & P' & L' & Sl & _).
rewrite P in P';injection P' as <-;rewrite L in L';injection L' as <-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i & Bound & _);change(i<0)in Bound;lia|].
pose proof(nibble_cells_below key len _ a Fit(w2n_lt hp)Cell)as Small.
destruct Cell as(i & _ & ->);unfold byte_align in *;rewrite w2n_align in *.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(key+n2w i)%w/8*8+8<=w2n hp);change(w2n(key+n2w i)%w/8*8<w2n hp)in Small;lia. }
assert(Change:writes_within writes(memory s)(memory t)).
{ intros a Off;apply Keep;unfold writes in Off;lia. }
pose proof(witness_paths_frame_writes s t h hp next out root sec live kinds p r writes Graph Next Rise Hash Run Change Nodes Head Slices)as End.
exists next,root,live,kinds;split;[exact End|split;[destruct End as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _);exact E|]].
intros n In K key len P L a Cell.
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;refine(Nodes (n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;cbn[trie_block_bytes]in Fit|-*;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L.
exact(proj2 Paths n In K key len P L a Cell).
Qed.
End Qcvx.

Module QdcF.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB4 QaW Qa1.
Import QaM3 QhY ProtectedGlobal Qah Qay Qce Qjr Qdx QaN QcK Qcl.
Import Qcb.
Theorem initializer_nibble_hash_order {F}(s t:state 64 F)hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists buf hash,FLOOKUP(globals t)nibble_key=Some(ValWord buf) /\ FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord hash) /\w2n buf+64<=w2n hash /\allocated_through(w2n buf+64)(globals t).
Proof.
intros C H Hi E;change(evaluate(allocation_prefix nibble_first(Seq(allocate_global_bytes nibble_key 64)nibble_suffix),s)=(Some(panSem.Return ret),t))in E.
pose proof(returned_allocation_prefix nibble_first _ s t hp ret eq_refl C H Hi E) as First.
destruct(allocation_result nibble_first hp(globals s))as[buf gs].
destruct First as(u & Gu & Ptr & (Low & Upper) & Cu & Tail).
destruct(returning_sequence (allocate_global_bytes nibble_key 64) nibble_suffix u t ret eq_refl Tail)as(b & Alloc & Rest).
destruct(allocate_global_layout u b nibble_key 64 buf Cu Ptr Upper eq_refl Alloc)as(Room & High & Al & Gb).
set(nh:=heap_next buf(n2w 64))in *.
assert(Hb:heap_ptr_at b nh)by(unfold heap_ptr_at;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) Cu)as Cb.
destruct(returning_sequence mpt_hash_allocation _ b t ret eq_refl Rest)as(v & Hash & Next).
destruct(allocate_global_layout b v _ 40 nh Cb Hb High eq_refl Hash)as(Rh & Vh & _ & Gv).
set(kh:=heap_next nh(n2w 40))in *.
assert(Hv:heap_ptr_at v kh)by(unfold heap_ptr_at;rewrite Gv,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash) Cb)as Cv.
destruct(returning_sequence mpt_key_allocation _ v t ret eq_refl Next)as(z & Key & End).
destruct(allocate_global_layout v z _ 16 kh Cv Hv Vh eq_refl Key)as(Rk & Zk & _ & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key) Cv)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)mpt_after_allocations=true ->
FLOOKUP(globals t)k=FLOOKUP(globals z)k)by(intros k Q;exact(full_globals_sound k _ (preserves_key_sound k 6) _ Q z t _ Cz End)).
exists buf,nh;split;[rewrite(G _ eq_refl),Gz,Gv,Gb,!FLOOKUP_UPDATE;reflexivity|].
split;[rewrite(G _ eq_refl),Gz,Gv,!FLOOKUP_UPDATE;reflexivity|split;[exact Room|]].
exists(heap_next kh(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End QdcF.

Module Qcvy.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB4 QaW Qa1.
Import list.
Import QaM3 QJ Qah Qie Qay Qjr Qce Qcx Qne QcB QaN QbR QcX Qan Qao ProtectedGlobal QbG QaL Qau.
Import extra.
Import Parameters.
Import QhY Qiu Qkt QbV Qax Qp1 Qbc QG Qa1 Qlm Qao.
Import QcJ Qcb QcL Qbh Qch QcK Qcl Qaf.
Import QdcF QU.

Import Qa2V Qq4 QhL QgZ.
Local Definition leaf_call(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_account_leaf")|_=>false end.
Local Example leaf_heap_checks:forallb(excluded_entry leaf_call writer_family)(functions guestAst)=true /\
forallb(excluded_entry leaf_call init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem optional_entry_heap {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start optional_account_body s ->heap_in_range s.
Proof. intros M B At;destruct leaf_heap_checks as(W & I);exact(source_selected_heap leaf_call W I eq_refl eq_refl eq_refl start s optional_account_body M B eq_refl At). Qed.
Lemma before_optional {F} a b(s u:state 64 F):List.forallb(excluded_entry leaf_call before_database_calls)(functions guestAst)=true ->code s=guest_table ->
leaf_call(Seq a b)=false ->excludes_site leaf_call before_database_calls a=true ->
reached(Seq a b)s optional_account_body u ->exists t,evaluate(a,s)=(None,t) /\reached b t optional_account_body u.
Proof.
intros Early C Off Clean Path;assert(Mark:leaf_call optional_account_body=true)by reflexivity.
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem optional_scratch_order {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start optional_account_body u ->
forall out,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) ->
forall nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n out.
Proof.
intros M Base Path.
assert(Early:List.forallb(excluded_entry leaf_call before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry optional_account_body u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_optional first_initializer _ entry u Early (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_optional sha_start _ a u Early (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_optional sponge_start _ b u Early (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_optional mpt_ssz_start _ c u Early (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_optional mpt_start _ d u Early (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).

pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf hash,FLOOKUP(globals e)nibble_key=Some(ValWord buf) /\FLOOKUP(globals e)(strlit "mpt_hash_scratch")=Some(ValWord hash) /\w2n buf+64<=w2n hash).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
destruct(initializer_nibble_hash_order (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Eval)as(buf & hash & N & H & Order & _).
exists buf,hash;auto. }
destruct Init as(buf & hash & Nib & Hash & Order).
intros out Out nib N;destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce Safe T5)),Hash in Out;injection Out as <-.
unfold startup_mpt_state in N;cbn[List.fold_left]in N;fold entry in N;rewrite Mem in N;cbn[snd]in N;rewrite Sha in N;cbn[snd]in N;
rewrite Sponge in N;cbn[snd]in N;rewrite SSZ in N;cbn[snd]in N;rewrite Mpt in N;cbn[snd]in N;rewrite Nib in N;injection N as <-;exact Order.
Qed.
End Qcvy.

Module QdO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QG QJ Qaf Qaa Qan Q8t QbG Qj4 QmT Qg1 Qbf Qaj.

Open Scope N_scope.

 
Inductive ep_lchild {F}:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
| ep_l_dec x sh e p s val:eval s e=Some val ->sh=shape_of val ->ep_lchild(Dec x sh e p)s p(set_var x val s)
| ep_l_seql p q s:ep_lchild(Seq p q)s p s
| ep_l_seqr p q s u:evaluate(p,s)=(None,u) ->ep_lchild(Seq p q)s q u
| ep_l_branch g p q s w:eval s g=Some(ValWord w) ->ep_lchild(If g p q)s(if negb(bool_decide(w=n2w 0))then p else q)s
| ep_l_wbody g p s w:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->ep_lchild(While g p)s p(dec_clock s)
| ep_l_wnext g p s w r u:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
ep_lchild(While g p)s(While g p)u
| ep_l_handler dst tag key h f args s body ls rt exn u sh:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(Exception tag exn),u) ->FLOOKUP(eshapes s)tag=Some sh ->shape_of exn=sh ->
is_valid_value s Local key exn=true ->ep_lchild(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s h(set_var key exn(set_locals(locals s)u))
| ep_l_cont key sh f args q s body ls rt val u:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->shape_of val=sh ->shape_of val=rt ->
ep_lchild(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).


Lemma ep_child_cases {F} p(s:state 64 F) q u:child_run p s q u ->
ep_lchild p s q u \/exists f args ls rt,calls_here p f args /\entry_call s f args q ls rt /\u=set_locals ls(dec_clock s).
Proof.
destruct 1;try(left;econstructor;eassumption).
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
Qed.
Inductive ep_lreach {F}(root:prog 64)(start:state 64 F):prog 64 ->state 64 F ->Prop:=
| ep_lr0:ep_lreach root start root start
| ep_lrs p s q u:ep_lreach root start p s ->ep_lchild p s q u ->ep_lreach root start q u.


Fixpoint ep_subs(p:prog 64):list(prog 64):=p::match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>ep_subs b
| Seq a b|If _ a b=>ep_subs a++ep_subs b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>ep_subs h
| _=>[] end.
Lemma ep_subs_refl p:In p(ep_subs p).
Proof. destruct p;left;reflexivity. Qed.
Lemma ep_subs_trans:forall p q r,In q(ep_subs p) ->In r(ep_subs q) ->In r(ep_subs p).
Proof.
fix IH 1;intros p q r Iq Ir;destruct p;cbn[ep_subs]in Iq|-*;destruct Iq as[<-|Iq];try exact Ir;right;
try match goal with o:option _ |- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-* end;
first[exact(IH _ _ _ Iq Ir)|destruct Iq|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ Iq Ir))].
Qed.
Lemma ep_lchild_sub {F} p(s:state 64 F) q u:ep_lchild p s q u ->In q(ep_subs p).
Proof.
destruct 1;cbn[ep_subs];try(right;apply ep_subs_refl);try(right;apply in_app_iff;left;apply ep_subs_refl);try(right;apply in_app_iff;right;apply ep_subs_refl).
- destruct(negb _);right;apply in_app_iff;[left|right];apply ep_subs_refl.
- left;reflexivity.
Qed.


Fixpoint ep_callees(p:prog 64):list funname:=match p with
| Dec _ _ _ b|While _ b=>ep_callees b
| Seq a b|If _ a b=>ep_callees a++ep_callees b
| DecCall _ _ g _ b=>g::ep_callees b
| panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>ep_callees h |_=>[] end
| _=>[] end.
Lemma ep_calls_callees:forall p q f args,In q(ep_subs p) ->calls_here q f args ->In f(ep_callees p).
Proof.
fix IH 1;intros p q f args Iq Here;destruct p;cbn[ep_subs]in Iq;cbn[ep_callees];destruct Iq as[<-|Iq];
try(cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];left;reflexivity);
try match goal with o:option _ |- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-* end;
first[exact(IH _ _ _ _ Iq Here)|(right;exact(IH _ _ _ _ Iq Here))|destruct Iq
|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ _ Iq Here))].
Qed.
Definition ep_bodyof(f:funname):prog 64:=match FLOOKUP guest_table f with Some(_,(b,_))=>b |None=>panLang.Skip end.
Lemma ep_entry_body {F}(s:state 64 F) f args b ls rt:code s=guest_table ->entry_call s f args b ls rt ->b=ep_bodyof f.
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L;unfold ep_bodyof.
destruct(FLOOKUP guest_table f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_ && _)%bool;[injection L as <- _ _;reflexivity|discriminate L].
Qed.



 
Theorem reached_split {F} root(start:state 64 F) q u:reached root start q u ->
ep_lreach root start q u \/exists p x f args body ls rt,ep_lreach root start p x /\calls_here p f args /\
QJ.entry_call x f args body ls rt /\reached body(set_locals ls(dec_clock x))q u.
Proof.
induction 1 as[|p s q u R IH Step];[left;apply ep_lr0|].
destruct IH as[A|(p0 & x & f & args & body & ls & rt & A & Here & En & Rb)].
- destruct(ep_child_cases p s q u Step)as[L|(f & args & ls & rt & Here & En & ->)].
+ left;exact(ep_lrs _ _ _ _ _ _ A L).
+ right;exists p,s,f,args,q,ls,rt;split;[exact A|split;[exact Here|split;[exact En|apply reached_root]]].
- right;exists p0,x,f,args,body,ls,rt;split;[exact A|split;[exact Here|split;[exact En|exact(reached_child _ _ _ _ _ _ Rb Step)]]].
Qed.

Lemma entry_reached {F} root(s:state 64 F) p x f args body ls rt:reached root s p x ->calls_here p f args ->
QJ.entry_call x f args body ls rt ->reached root s body(set_locals ls(dec_clock x)).
Proof.
intros R H E;destruct p;try contradiction H;destruct H as[-> ->];
(eapply reached_child;[exact R|econstructor;exact E]).
Qed.

 










Local Opaque guest_table evaluate ep_bodyof.

 






 
End QdO.

Module Qau6.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa9 Qcj QY QJ Qaf QN QT QU QaN Qae Qat Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition is_fixed_alloc span f (args:list(exp 64)):bool:=
bool_decide(f=strlit "alloc") &&
match args with [Const n]=>bool_decide(w2n n=span)|_=>false end.

Fixpoint retains_allocated_buffer (key:varname) span (target:prog 64->bool) live (p:prog 64):bool:=
(negb(target p) || live) &&
match p with
| Seq a b|If _ a b=>retains_allocated_buffer key span target live a && retains_allocated_buffer key span target live b
| While _ b=>retains_allocated_buffer key span target live b
| Dec k _ _ b=>negb(bool_decide(k=key)) && retains_allocated_buffer key span target live b
| DecCall k _ f args b=>
if bool_decide(k=key) then retains_allocated_buffer key span target (is_fixed_alloc span f args) b
else retains_allocated_buffer key span target live b
| Call(Some(_,Some(_,(k,b)))) _ _=>negb(bool_decide(k=key)) && retains_allocated_buffer key span target live b
| _=>true
end.

Definition placed_lexical_buffer {F}(s:state 64 F) key span floor:Prop:=
exists addr,has_word s key addr /\floor<=w2n addr /\w2n addr+span<=w2n heap_limit.

Local Lemma fixed_alloc_places_buffer {F}(s t:state 64 F) floor span f args body ls sh ret key:
code s=guest_table ->allocated_through floor(globals s) ->is_fixed_alloc span f args=true ->
entry_call s f args body ls sh ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
placed_lexical_buffer (set_var key ret(set_locals(locals s)t)) key span floor.
Proof.
intros Code (hp & Heap & Fit & Limit) Check (vs & Args & Lookup & _) Run.
apply andb_true_iff in Check as(Name & Size);apply bool_decide_spec in Name;subst f.
destruct args as[|a rest];[discriminate Size|destruct rest;[|destruct a;discriminate Size]].
destruct a;try discriminate Size;apply bool_decide_spec in Size.
cbn[OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,alloc_lookup_fields in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct(heap_alloc_return entry t w ret Code eq_refl Run)as(old & Old & Grow & Max & -> & _ & _).
change(heap_ptr_at s old)in Old;unfold heap_ptr_at in Old;rewrite Heap in Old;injection Old as <-.
exists hp;split.
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact Fit|specialize(Grow Limit);lia].
Qed.

Theorem lexical_allocated_buffer {F}(root:prog 64)(start:state 64 F)
key span floor target p s:
code start=guest_table ->keeps_local key root=true ->
retains_allocated_buffer key span target false root=true ->
(forall p' s',lreach root start p' s' ->
match p' with DecCall k _ f args _=>k=key ->is_fixed_alloc span f args=true ->
allocated_through floor(globals s')|_=>True end) ->
lreach root start p s ->target p=true ->
placed_lexical_buffer s key span floor.
Proof.
intros Code Safe Check Heaps At Target.
assert(Track:exists live,retains_allocated_buffer key span target live p=true /\
keeps_local key p=true /\(live=true ->placed_lexical_buffer s key span floor)).
{ clear Target;induction At as[|p0 s0 p1 s1 At (live & Q & Keep & Buffer) Edge].
- exists false;split;[exact Check|split;[exact Safe|discriminate]].
- pose proof(lreach_code root start p0 s0 Code At)as C.
assert(Frame:forall (u:state 64 F),FLOOKUP(locals u)key=FLOOKUP(locals s0)key ->
live=true ->placed_lexical_buffer u key span floor).
{ intros u Eq Live;destruct(Buffer Live)as(addr & Val & Lo & Hi).
exists addr;split;[unfold has_word;rewrite Eq;exact Val|exact(conj Lo Hi)]. }
pose proof(Heaps p0 s0 At)as Bounded.
destruct Edge;cbn[retains_allocated_buffer keeps_local]in Q,Keep;
apply andb_true_iff in Q as[Watch Q];
repeat rewrite andb_true_iff in Q;repeat rewrite andb_true_iff in Keep.
+ destruct Q as[Ne Next];exists live;split;[exact Next|split;[exact Keep|]].
apply Frame;apply set_var_key;intro Eq;apply(neq_of_negb x key Ne);symmetry;exact Eq.
+ exists live;exact(conj(proj1 Q)(conj(proj1 Keep)Buffer)).
+ exists live;split;[exact(proj2 Q)|split;[exact(proj2 Keep)|]].
apply Frame;exact(keeps_local_sound key (p,s) (proj1 Keep) _ _ H(or_introl eq_refl)).
+ destruct(negb(bool_decide(w=n2w 0)));exists live;[exact(conj(proj1 Q)(conj(proj1 Keep)Buffer))|
exact(conj(proj2 Q)(conj(proj2 Keep)Buffer))].
+ exists live;split;[exact Q|split;[exact Keep|exact(Frame (dec_clock s) eq_refl)]].
+ exists live;split.
* cbn[retains_allocated_buffer];apply andb_true_iff;exact(conj Watch Q).
* split;[exact Keep|].
apply Frame;apply(keeps_local_sound key (p,dec_clock s) Keep _ _ H2).
destruct H3 as[L|R];[now left|right;now right].
+ destruct Q as[Ne Next];exists live;split;[exact Next|split;[tauto|]].
apply Frame;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key0=key))as[Eq|Other];[exfalso;apply(neq_of_negb key0 key Ne);symmetry;exact Eq|reflexivity].
+ destruct(bool_decide(key0=key))eqn:Is.
* apply bool_decide_spec in Is;subst key0.
destruct(is_fixed_alloc span f args)eqn:Allocation.
-- exists true;split;[exact Q|split;[exact Keep|intros _]].
exact(fixed_alloc_places_buffer s u floor span f args body ls rt val key C
(Bounded eq_refl eq_refl)Allocation H H0).
-- exists false;split;[exact Q|split;[exact Keep|discriminate]].
* exists live;split;[exact Q|split;[exact Keep|]].
apply Frame;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key0=key))as[Eq|Other];[rewrite(proj2(bool_decide_spec _)Eq)in Is;discriminate Is|reflexivity]. }
destruct Track as(live & Q & _ & Owned).
destruct p;cbn[retains_allocated_buffer]in Q;apply andb_true_iff in Q as[Needed _];
rewrite Target in Needed;exact(Owned Needed).
Qed.
End Qau6.

Module QaCE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qay Qce Qcx Qjr QbR Qgh QgV Qan QaN QJ Qaf QN QT QcU.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_writes_destination(p:prog 64):=
List.existsb(fun f=>invokes_name(strlit f)p)
["alloc";"htab_new";"htab_copy";"mpt_from_witness";"htab_set";"ws_storage_root_of";
"ws_get_account_optional";"cache_get_root";"mpt_set";"mpt_root";
"u256_to_be_min";"rlp_encode_bytes";"memcpy";"encode_account"].

Local Example replay_heap_observers_checked:
check_marks [] replay_body=true /\writes_other_heap replay_body=true /\
excludes_site mem_init_mark after_memory_init replay_body=true /\
List.forallb(excluded_entry replay_writes_destination writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem replay_heap_floor_at_destination {F}(en s:state 64 F) floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached replay_body en p s ->replay_writes_destination p=true ->
allocated_through floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct replay_heap_observers_checked as(Marks & Pure & NoInit & Table).
assert(NoReset:forall q y args,reached replay_body en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(runtime_heap_floor replay_body en floor Code NoReset replay_writes_destination
Table Marks Pure Alloc p s Site Observer).
Qed.
End QaCE.

Module QcMY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QrF Qs1 QT Qcj Qau6 Qaf QJ QaN QaCE Qaa QN Qa9.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Local Lemma replay_local_output_buffer {F}(en entry caller:state 64 F)root p floor span key target:
code en=guest_table ->allocated_through floor(globals en) ->
reached replay_body en root entry ->
keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->
lreach root entry p caller ->target p=true ->
placed_lexical_buffer caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(path_code _ _ Code _ _ From)as EntryCode.
refine(lexical_allocated_buffer root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _);apply bool_decide_spec in Name;subst m0.
refine(replay_heap_floor_at_destination en state floor _ Code Alloc
(reached_trans _ _ _ _ _ _ From(lreach_reached _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.

Theorem replay_witness_hash_buffer {F}(en entry caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached replay_body en (function_body guestFn_ws_account_leaf)entry ->
lreach(function_body guestFn_ws_account_leaf)entry p caller ->hash_site p=true ->
placed_lexical_buffer caller(strlit "h")32 floor.
Proof.
intros Code Alloc From Here Mark.
exact(replay_local_output_buffer en entry caller _ p floor 32 (strlit "h")hash_site
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) Here Mark).
Qed.

Theorem replay_witness_decoder_buffer {F}(en entry caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached replay_body en (function_body guestFn_ws_get_account_optional)entry ->
lreach(function_body guestFn_ws_get_account_optional)entry p caller ->decode_site p=true ->
placed_lexical_buffer caller(strlit "a")56 floor.
Proof.
intros Code Alloc From Here Mark.
exact(replay_local_output_buffer en entry caller _ p floor 56 (strlit "a")decode_site
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.
End QcMY.

Module Qcvz.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QrF Qs1 QT Qcj Qau6 Qaf QJ QaN QaCE Qaa QN Qa9.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation optional_body:=(function_body guestFn_ws_get_account_optional).
Import Qay Qce Qcx Qjr QbR Qgh QgV Qan QcU.
Local Example optional_checks:
check_marks [] optional_body=true /\writes_other_heap optional_body=true /\
excludes_site mem_init_mark after_memory_init optional_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem optional_heap_floor_at_destination {F}(en s:state 64 F) floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached optional_body en p s ->replay_writes_destination p=true ->
allocated_through floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct optional_checks as(Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached optional_body en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(runtime_heap_floor optional_body en floor Code NoReset replay_writes_destination
(proj2(proj2(proj2 QaCE.replay_heap_observers_checked))) Marks Pure Alloc p s Site Observer).
Qed.

Local Lemma optional_local_output_buffer {F}(en entry caller:state 64 F)root p floor span key target:
code en=guest_table ->allocated_through floor(globals en) ->
reached optional_body en root entry ->
keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->
lreach root entry p caller ->target p=true ->
placed_lexical_buffer caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(path_code _ _ Code _ _ From)as EntryCode.
refine(lexical_allocated_buffer root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _);apply bool_decide_spec in Name;subst m0.
refine(optional_heap_floor_at_destination en state floor _ Code Alloc
(reached_trans _ _ _ _ _ _ From(lreach_reached _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.

Theorem optional_hash_buffer {F}(en entry caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached optional_body en (function_body guestFn_ws_account_leaf)entry ->
lreach(function_body guestFn_ws_account_leaf)entry p caller ->hash_site p=true ->
placed_lexical_buffer caller(strlit "h")32 floor.
Proof.
intros Code Alloc From Here Mark.
exact(optional_local_output_buffer en entry caller _ p floor 32 (strlit "h")hash_site
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) Here Mark).
Qed.

Theorem optional_decoder_buffer {F}(en entry caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached optional_body en (function_body guestFn_ws_get_account_optional)entry ->
lreach(function_body guestFn_ws_get_account_optional)entry p caller ->decode_site p=true ->
placed_lexical_buffer caller(strlit "a")56 floor.
Proof.
intros Code Alloc From Here Mark.
exact(optional_local_output_buffer en entry caller _ p floor 56 (strlit "a")decode_site
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.
End Qcvz.

Module QdcG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qs1 QjT QT QaW Qap QaG Qa1 QdD QeE QbU Qau6 QQ Qaf QJ QaN QajU QcMY Qaa QN Qa9 QG Qae QsM.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Abbreviation account_leaf_body:=(function_body guestFn_ws_account_leaf).

Local Example replay_leaf_keccak_decl:
FLOOKUP guest_table(strlit "keccak256")=
Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)).
Proof. vm_compute;reflexivity. Qed.

Import Qb1m Qcvz.
Theorem scoped_returning_replay_leaf_hash {F}(local:bool)(start en entry caller fin:state 64 F) ws hi body ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start (lookup_scope local) en ->
allocated_through(w2n ws)(globals en) ->reached (lookup_scope local) en account_leaf_body entry ->
lreach account_leaf_body entry account_hash caller ->
w2n sponge_frontier<=hi ->
QJ.entry_call caller(strlit "keccak256")account_hash_args body ls rt ->
replay_registry_interval en ws hi caller ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),fin) ->
replay_registry_interval en ws hi fin.
Proof.
intros Map Base From Alloc Scope Visit Low Enter ((hp & Heap & Ws & Limit) & Keep) Run.
pose proof(path_code _ _ (proj1 Map) _ _ From)as Code.
pose proof(reached_trans _ _ _ _ _ _ From
(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _ Visit)))as Actual.
pose proof(path_code _ _ (proj1 Map) _ _ Actual)as CallerCode.
assert(Placed:placed_lexical_buffer caller(strlit "h")32(w2n ws)).
{ destruct local;[exact(optional_hash_buffer en entry caller _ _ Code Alloc Scope Visit eq_refl)|
exact(replay_witness_hash_buffer en entry caller _ _ Code Alloc Scope Visit eq_refl)]. }
destruct Placed as(out & At & Fresh & Extent).
destruct(source_account_hash_workspace start caller account_hash Map Base eq_refl Actual)
as(St & Pad & AlignedSt & AlignedPad & StRoom & PadRoom).
destruct(checked_scalar_call_argument caller(strlit "keccak256")account_hash_args body ls rt _ _ _
2%nat(strlit "out")(Var Local(strlit "h"))CallerCode Enter replay_leaf_keccak_decl eq_refl eq_refl)
as(dst & -> & Addr & Destination).
change(eval caller(Var Local(strlit "h"))=Some(ValWord out))in At.
rewrite At in Addr;injection Addr as <-.
destruct(checked_scalar_call_argument caller(strlit "keccak256")account_hash_args _ ls rt _ _ _
1%nat(strlit "n")(Const(n2w 20))CallerCode Enter replay_leaf_keccak_decl eq_refl eq_refl)
as(n & _ & [= <-] & Len).
set(z:=set_locals ls(dec_clock caller))in *.
assert(Width:w2n sponge_frontier<dimword 64)by apply w2n_lt.
split.
- exists hp;split;[|lia].
rewrite(full_globals_sound (strlit "heap_ptr") _ (@preserves_key_sound F _ 6) hash_body
ltac:(vm_compute;reflexivity) z fin _ CallerCode Run).
exact Heap.
- intros a Above Below.
set(frame:=word_points_to a (memory en a)).
assert(Own:holds frame(memory z))by exact(Keep a Above Below).
refine(word_keccak256_preserves_frame z fin sponge_state_address sponge_pad_address out 20 ret
CallerCode St Pad Destination Len ltac:(vm_compute;reflexivity) AlignedSt AlignedPad
ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt heap_limit);lia) Run frame _ Own).
unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros cell Member Over;
change(cell=a)in Member;subst cell;lia.
Qed.
End QdcG.

Module Qb9a.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qp1 QT Qah Qay Qbc QcJ QcH QQ QcU Qan QJ Qie QhY QN QG Qiu.

Local Opaque evaluate guest_table.
Local Definition mpt_workspace_use(p:prog 64):=
invokes_name(strlit "encode_account")p || invokes_name(strlit "key_to_nibbles")p.
Local Definition mpt_start_stages:=[first_initializer;sha_start;sponge_start;mpt_ssz_start;mpt_start].
Local Definition followed_by stages tail:=List.fold_right (@Seq 64) tail stages.

Local Example workspace_use_after_initializers:
forallb(excluded_entry mpt_workspace_use before_database_calls)(functions guestAst)=true /\
forallb(excludes_site mpt_workspace_use before_database_calls)mpt_start_stages=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma workspace_use_after_stages {F}(en caller:state 64 F) stages tail p:
code en=guest_table ->
forallb(excludes_site mpt_workspace_use before_database_calls)stages=true ->
mpt_workspace_use p=true ->
reached(followed_by stages tail)en p caller ->
let ready:=List.fold_left(fun s q=>snd(evaluate(q,s)))stages en in
code ready=guest_table /\reached tail ready p caller.
Proof.
revert en;induction stages as[|q rest IH];[auto|].
intros en Code Checks Mark At;cbn[forallb]in Checks;apply andb_true_iff in Checks as(Q & Rest).
change(reached(Seq q(followed_by rest tail))en p caller)in At.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(body & u & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 workspace_use_after_initializers) _ _ _ _ Code Q Within)as Impossible.
rewrite Mark in Impossible;discriminate Impossible.
- cbn[List.fold_left];lazymatch goal with H:evaluate(q,en)=(None,u)|-_=>rewrite H;
exact(IH u (eq_trans(evaluate_code_invariant _ _ _ _ H)Code)Rest Mark Within)end.
Qed.

Local Lemma installed_mpt_workspace_use {F}(start caller:state 64 F)p:
mapped start ->reached QG.entry_call start p caller ->
mpt_workspace_use p=true ->
code(startup_mpt_state start)=guest_table /\
reached after_mpt_startup(startup_mpt_state start)p caller.
Proof.
intros Map At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(body & entry & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Map),entry_declaration in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
change(reached(followed_by mpt_start_stages after_mpt_startup)(set_locals FEMPTY(dec_clock start))p caller)in Within.
destruct(workspace_use_after_stages (set_locals FEMPTY(dec_clock start)) caller mpt_start_stages after_mpt_startup p
(proj1 Map)(proj2 workspace_use_after_initializers)Mark Within)as(Code & Rest).
change(reached after_mpt_startup(startup_mpt_state start)p caller)in Rest.
change(code(startup_mpt_state start)=guest_table)in Code.
exact(conj Code Rest).
Qed.

Theorem account_encoder_installed_scratch {F}(start caller:state 64 F)p args:
mapped start ->reached QG.entry_call start p caller ->
calls_here p(strlit "encode_account")args ->
FLOOKUP(globals caller)(strlit "mpt_hash_scratch")=
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch").
Proof.
intros Map At Here.
assert(Mark:mpt_workspace_use p=true).
{ unfold mpt_workspace_use;apply orb_true_iff;left.
unfold invokes_name;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> _];reflexivity. }
destruct(installed_mpt_workspace_use start caller p Map At Mark)as(Code & Rest).
destruct mpt_scratch_checks as(Closed & Safe & _).
exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ Code Safe Rest)).
Qed.

Local Example nibble_workspace_kept:
forallb(entry_ok(strlit "mpt_nib_scratch")after_mpt_calls)(functions guestAst)=true /\
keeps_key(strlit "mpt_nib_scratch")after_mpt_calls after_mpt_startup=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem key_to_nibbles_installed_scratch {F}(start caller:state 64 F)p args:
mapped start ->reached QG.entry_call start p caller ->
calls_here p(strlit "key_to_nibbles")args ->
FLOOKUP(globals caller)(strlit "mpt_nib_scratch")=
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch").
Proof.
intros Map At Here.
assert(Mark:mpt_workspace_use p=true).
{ unfold mpt_workspace_use;apply orb_true_iff;right.
unfold invokes_name;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> _];reflexivity. }
destruct(installed_mpt_workspace_use start caller p Map At Mark)as(Code & Rest).
destruct nibble_workspace_kept as(Closed & Safe).
exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ Code Safe Rest)).
Qed.
End Qb9a.

Module QdcH.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QjT QT QU Qf3 QcJ QQ Qcb Qa8 Qaf Qan QJ Qac QaN Qb9a QajU Qaa QN QG Qao QOx Qae.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition nibble_out:=Var Global(strlit "mpt_nib_scratch"):exp 64.
Local Definition nibble_args:=[loc "key_hash32";Const(n2w 32);nibble_out].
Local Definition fill_nibbles:=Call(Some(None,None))(strlit "key_to_nibbles")nibble_args.
Local Definition follow_trie:=Call None(strlit "trie_walk")[loc "root";nibble_out;Const(n2w 64)].

Local Example replay_lookup_checked:
function_body guestFn_trie_lookup=Seq fill_nibbles follow_trie.
Proof. reflexivity. Qed.

Local Example replay_nibble_decl:
FLOOKUP guest_table(strlit "key_to_nibbles")=
Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],
(function_body guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.

Local Definition follow_trie_calls f:=bool_decide(f=strlit "trie_walk").
Local Lemma follow_trie_readonly {F}:@observed_env F _ (fun s=>s) follow_trie_calls.
Proof.
unfold follow_trie_calls;intros f Name;apply bool_decide_spec in Name;subst f.
eapply(obs_decl _ [(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)]
(function_body guestFn_trie_walk)(Comb[One;One;One])).
- vm_compute;reflexivity.
- exact(@read_only_observation F _ (fun s=>s) walk_reads walk_read_env
(function_body guestFn_trie_walk) ltac:(vm_compute;reflexivity)).
Qed.

Local Lemma follow_trie_frame {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(follow_trie,s)=(Some(panSem.Return ret),t) ->
state_frame t=state_frame s.
Proof.
intros Code Run;unfold follow_trie in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]in Run;[|discriminate Run].
rewrite Code in Run;destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[r|]mid]eqn:E in Run;
[destruct r|];try discriminate Run.
destruct(negb _)in Run;[discriminate Run|].
injection Run as _ <-.
exact(@follow_trie_readonly F(strlit "trie_walk")eq_refl vs body ls rt Lookup
(set_locals ls(dec_clock s))mid (Some(panSem.Return v)) Code E).
Qed.

Theorem returning_replay_trie_lookup_frame {F}(start en s t:state 64 F) ws hi ret:
mapped start ->reached QG.entry_call start (function_body guestFn_trie_lookup)s ->
(forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->
w2n p+64<=hi) ->
hi<=w2n ws ->replay_registry_interval en ws hi s ->
evaluate(function_body guestFn_trie_lookup,s)=(Some(panSem.Return ret),t) ->
replay_registry_interval en ws hi t.
Proof.
intros Map Scope Workspace Hi ((hp & Heap & Ws & Limit) & Keep) Run.
pose proof(path_code _ _ (proj1 Map) _ _ Scope)as Code.
rewrite replay_lookup_checked in Scope,Run.
destruct(returning_sequence fill_nibbles follow_trie s t ret eq_refl Run)as(u & Fill & Walk).
assert(Here:calls_here fill_nibbles(strlit "key_to_nibbles")nibble_args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Scope(seq_left_run _ _ _))as Site.
pose proof(key_to_nibbles_installed_scratch start s fill_nibbles nibble_args Map Site Here)as Binding.
destruct(call_none _ _ _ _ Fill)as(body & ls & rt & value & mid & Enter & Body & ->).
destruct(checked_scalar_call_argument s(strlit "key_to_nibbles")nibble_args
body ls rt _ _ _ 2%nat(strlit "out")nibble_out Code Enter replay_nibble_decl eq_refl eq_refl)
as(dst & -> & Addr & Dst).
change(FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord dst))in Addr.
rewrite Binding in Addr;pose proof(Workspace dst Addr)as End.
destruct(checked_scalar_call_argument s(strlit "key_to_nibbles")nibble_args
_ ls rt _ _ _ 1%nat(strlit "n")(Const(n2w 32))Code Enter replay_nibble_decl eq_refl eq_refl)
as(n & _ & [= <-] & Len).
assert(Room:w2n dst+64<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
destruct(nibble_output_range _ mid dst(n2w 32)value Dst Len
ltac:(vm_compute;reflexivity)ltac:(change(w2n dst+64<=dimword 64);exact Room)Body)
as(Globals & Outside).
pose proof(path_code _ _ (proj1 Map) _ _
(reached_child _ _ _ _ _ _ Scope(seq_right_run _ _ _ _ Fill)))as MidCode.
pose proof(follow_trie_frame (set_locals(locals s)mid)t ret MidCode Walk)as Data.
assert(G:globals t=globals mid)by exact(f_equal (@globals 64 F)Data).
assert(M:memory t=memory mid)by exact(f_equal (@memory 64 F)Data).
split;[exists hp;rewrite G,Globals;auto|].
intros a L U;rewrite M,Outside;[exact(Keep a L U)|right;change(w2n dst+64<=w2n a);lia].
Qed.
End QdcH.

Module Q8y.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qs1 QEB QaA QT QU QdO Qf3 Qap QcX QcJ QQ Qab QaB Qaqa Qaf Qan QJ Qag QaN Qauu QdcG QajU QdcH Qaa QN Qa9 QG Qao.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Abbreviation leaf_body:=(function_body guestFn_ws_account_leaf).
Local Abbreviation lookup_body:=(function_body guestFn_trie_lookup).
Local Definition loc x:=Var Local(strlit x):exp 64.

Local Definition release_leaf_heap:prog 64:=Seq release_payload_mark(panLang.Return(loc "r")).
Local Definition leaf_trie_read:prog 64:=
DecCall(strlit "r")(Comb[One;One;One])(strlit "trie_lookup")
[panLang.Load One(Op Add[Var Global(strlit "ws");Const(n2w 24)]);loc "h"]release_leaf_heap.
Local Definition leaf_allocate:prog 64:=
DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)](Seq account_hash leaf_trie_read).
Local Definition leaf_open:prog 64:=
DecCall(strlit "mark")One(strlit "heap_mark")[]leaf_allocate.

Local Example replay_leaf_shape:leaf_body=leaf_open.
Proof. reflexivity. Qed.

Local Example replay_leaf_trie_decl:
FLOOKUP guest_table(strlit "trie_lookup")=
Some([(strlit "root",One);(strlit "key_hash32",One)],(lookup_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Lemma returning_local_binding {F} key shape f args tail(s t:state 64 F)ret:
evaluate(DecCall key shape f args tail,s)=(Some(panSem.Return ret),t) ->
exists body ls rt value mid last,QJ.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) /\
let next:=set_var key value(set_locals(locals s)mid)in
lchild(DecCall key shape f args tail)s tail next /\
evaluate(tail,next)=(Some(panSem.Return ret),last) /\t=leave_local s last key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:S;[|discriminate];apply andb_true_iff in S as(X & Y);apply bool_decide_spec in X,Y.
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact R|]].
split;[exact(l_cont key shape f args tail s b ls rt v z Enter R X Y)|auto].
Qed.

Local Lemma heap_mark_keeps_memory_globals {F}(s t:state 64 F)ret:
code s=guest_table ->
evaluate(function_body guestFn_heap_mark,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s.
Proof.
exact(read_only_sound (fun _=>false)ltac:(intros f No;discriminate No)
(function_body guestFn_heap_mark)eq_refl s t _).
Qed.

Import Qb1m.
Theorem scoped_returning_replay_account_leaf_frame {F}(local:bool)(start en s t:state 64 F)ws hi ret:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start (lookup_scope local) en ->reached (lookup_scope local) en leaf_body s ->
allocated_through(w2n ws)(globals en) ->w2n sponge_frontier<=hi ->hi<=w2n ws ->
(forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->
w2n p+64<=hi) ->
replay_registry_interval en ws hi s ->
evaluate(leaf_body,s)=(Some(panSem.Return ret),t) ->
replay_registry_interval en ws hi t.
Proof.
intros Map Base From Scope Alloc Sponge Hi Nibbles P0 Total.
pose proof(path_mapped _ _ _ _ Map From)as EntryMap.
pose proof(path_code _ _ (proj1 EntryMap) _ _ Scope)as Code.
assert(Preserve:forall a b:state 64 F,memory_globals b=memory_globals a ->
replay_registry_interval en ws hi a ->replay_registry_interval en ws hi b)
by(intros a b Frame Own;exact(replay_registry_interval_frame en a b ws hi Frame Own)).
pose proof Total as Run;rewrite replay_leaf_shape in Run.
destruct(returning_local_binding _ _ _ _ _ s t ret Run)
as(body & ls & rt & value & mid & last & Enter & Mark & AllocEdge & AllocRun & Output).
pose proof Enter as(vs & Args & Look & Time).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code heap_mark_entry Look)as ->.
lazymatch type of AllocRun with evaluate(_,?state)=_=>set(pre:=state)in * end.
assert(AtAlloc:lreach leaf_body s leaf_allocate pre).
{ rewrite replay_leaf_shape;exact(lrs _ _ _ _ _ _ (lr0 _ _)AllocEdge). }
pose proof(heap_mark_keeps_memory_globals (set_locals ls(dec_clock s))mid value Code Mark)as Same.
assert(Ppre:replay_registry_interval en ws hi pre)by exact(Preserve s pre Same P0).
destruct(returning_local_binding _ _ _ _ _ pre last ret AllocRun)
as(callee & ls2 & rt2 & ptr & malloc & last2 & Enter2 & AllocBody & HashEdge & HashRun & Exit).
pose proof(scoped_replay_allocator_keeps_registry local en ws hi leaf_allocate(strlit "alloc")[Const(n2w 32)]
EntryMap eq_refl pre callee ls2 rt2 _ malloc
(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _ AtAlloc))Ppre Enter2 AllocBody Logic.I)as Palloc.
lazymatch type of HashRun with evaluate(_,?state)=_=>set(h:=state)in * end.
assert(HashPrefix:lreach leaf_body s(Seq account_hash leaf_trie_read)h)
by exact(lrs _ _ _ _ _ _ AtAlloc HashEdge).
destruct(returning_sequence account_hash leaf_trie_read h last2 ret eq_refl HashRun)
as(read & Hash & TrieRun).
assert(HashSite:lreach leaf_body s account_hash h)
by exact(lrs _ _ _ _ _ _ HashPrefix(l_seql account_hash leaf_trie_read h)).
destruct(call_none _ _ _ _ Hash)as(hashfn & hls & hrt & hval & hashed & EntHash & HashBody & ->).
pose proof(scoped_returning_replay_leaf_hash local start en s h hashed ws hi hashfn hls hrt hval
Map Base From Alloc Scope HashSite Sponge EntHash Palloc HashBody)as Phash.
set(lookup:=set_locals(locals h)hashed)in *.
assert(LookScope:reached (lookup_scope local) en leaf_trie_read lookup).
{ apply(reached_trans _ _ _ _ _ _ Scope),lreach_reached.
exact(lrs _ _ _ _ _ _ HashPrefix(l_seqr account_hash leaf_trie_read h lookup Hash)). }
destruct(returning_local_binding _ _ _ _ _ lookup last2 ret TrieRun)
as(trie & tls & trt & result & walked & last3 & EntTrie & Walk & DropEdge & Drop & Return).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ LookScope (conj eq_refl eq_refl) EntTrie)as TrieAt.
pose proof(path_code _ _ (proj1 EntryMap) _ _ LookScope)as LookupCode.
pose proof EntTrie as(av & A & L & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ LookupCode replay_leaf_trie_decl L)as ->.
pose proof(returning_replay_trie_lookup_frame start en (set_locals tls(dec_clock lookup))walked ws hi result
Map(reached_trans _ _ _ _ _ _ From TrieAt)Nibbles Hi Phash Walk)as(_ & Words).
lazymatch type of Drop with evaluate(_,?state)=_=>set(done:=state)in * end.
assert(Done:reached (lookup_scope local) en release_leaf_heap done).
{ exact(reached_child _ _ _ _ _ _ LookScope(lchild_child _ _ _ _ DropEdge)). }
destruct(returning_sequence release_payload_mark (panLang.Return(loc "r")) done last3 ret eq_refl Drop)
as(after & Release & End).
pose proof(release_mark_memory done after(path_code _ _ (proj1 EntryMap) _ _ Done)Release)as Memory.
pose proof(returned_empty_locals _ _ _ _ End)as Final.
destruct(P0)as((old & Heap & Room) & _).
split.
- exists old;split;[exact(account_leaf_restores_heap s t old ret Code Heap Total)|exact Room].
- intros a Above Below;rewrite Output,Exit,Return,Final.
change(memory after a=memory en a);rewrite Memory;exact(Words a Above Below).
Qed.
End Q8y.

Module QdcI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qay Qce Qcx Qjr QbR Qgh QgV Qan QaN QJ Qaf QN QT QcU.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QcK Qcl QhL QaP.
Local Abbreviation decoder:=(function_body guestFn_decode_account_from_leaf).
Theorem decoder_return_floor {F}(s t:state 64 F) low ret:
code s=guest_table ->allocated_through low(globals s) ->
evaluate(decoder,s)=(Some(panSem.Return ret),t) ->allocated_through low(globals t).
Proof.
intros C Init Run.
assert(Marks:check_marks [] decoder=true)by(vm_compute;reflexivity).
assert(Pure:writes_other_heap decoder=true)by(vm_compute;reflexivity).
assert(NoInit:forall q y args,reached decoder s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed decoder s _ _ C eq_refl Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from decoder s low 0).
{ apply(all_saved_floors decoder s low C Marks);intros lower Old k sh tail u Site Bound.
exact(reached_pointer_property decoder s lower (above_floor low) C
(reachable_floor_writer decoder s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(pointer_run_post decoder s 0 (above_floor low) C (reachable_floor_writer decoder s low C NoInit 0 Saved)
(decoder,s)(reached_root _ _)Pure _ _ Run Logic.I (N.le_0_l _) Init).
Qed.
End QdcI.

Module QcMZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QrF QiC QjT QT QU Qay QpG QbS QcH QQ Qwf Qai Qdy QgZ Qaf QfE Qan QJ QaN QajU QcMY QbN Qaa QN Qa9 QG Qiu Qax Qae.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Abbreviation optional_body:=(function_body guestFn_ws_get_account_optional).

Local Example replay_decode_observer_checked:
forallb(excluded_entry decode_site arena_family)(functions guestAst)=true /\
forallb(excluded_entry decode_site init_only)(functions guestAst)=true /\
excludes_site decode_site init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example replay_decoder_decl:
FLOOKUP guest_table(strlit "decode_account_from_leaf")=
Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],
(function_body guestFn_decode_account_from_leaf,One)).
Proof. vm_compute;reflexivity. Qed.

Import Qb1m Qcvz QdcI.
Theorem scoped_returning_replay_decoder_keeps_registry {F}(local:bool)(start en entry caller t final:state 64 F)
ws hi lower args body ls rt ret outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (lookup_scope local) en ->
evaluate(lookup_scope local,en)=(outcome,final) ->lower<=clock final ->
allocated_through(w2n ws)(globals en) ->8<=w2n ws ->
reached (lookup_scope local) en optional_body entry ->
lreach optional_body entry decode_call caller ->
QJ.entry_call caller(strlit "decode_account_from_leaf")args body ls rt ->
args=decode_args ->
replay_registry_interval en ws hi caller ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
replay_registry_interval en ws hi t.
Proof.
intros Map Base Constants Standalone Saved From Whole Low Alloc Ws Scope Visit Enter -> (Live & Keep) Run.
pose proof(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _ Visit))as Replay.
pose proof(reached_trans _ _ _ _ _ _ From Replay)as Actual.
pose proof(path_code _ _ (proj1 Map) _ _ From)as Code.
pose proof(path_code _ _ (proj1 Map) _ _ Actual)as CallerCode.
pose proof(reached_exit_clock _ _ _ _ Replay)as Seen;rewrite Whole in Seen.
destruct replay_decode_observer_checked as(ArenaTable & InitTable & First).
destruct(paired_source_arena decode_site start caller decode_call lower
ArenaTable InitTable eq_refl eq_refl First ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)
Map Base Standalone Saved eq_refl Actual (N.le_trans _ _ _ Low Seen))as(hp & fp & sp & Ptr & Arenas).
destruct Live as(actual & Heap & Live).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord actual))in Heap.
rewrite(proj1 Ptr)in Heap;injection Heap as <-.
assert(Placed:Qau6.placed_lexical_buffer caller(strlit "a")56(w2n ws)).
{ destruct local;[exact(optional_decoder_buffer en entry caller _ _ Code Alloc Scope Visit eq_refl)|
exact(replay_witness_decoder_buffer en entry caller _ _ Code Alloc Scope Visit eq_refl)]. }
destruct Placed as(out & Out & Fresh & Extent).
destruct(checked_scalar_call_argument caller(strlit "decode_account_from_leaf")decode_args body ls rt _ _ _
2%nat(strlit "acct_out")(Var Local(strlit "a"))CallerCode Enter replay_decoder_decl eq_refl eq_refl)
as(dst & _ & Address & Destination).
change(eval caller(Var Local(strlit "a"))=Some(ValWord out))in Out.
rewrite Out in Address;injection Address as <-.
assert(Here:calls_here decode_call(strlit "decode_account_from_leaf")decode_args)by(split;reflexivity).
assert(Fit:w2n out+56<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
set(z:=set_locals ls(dec_clock caller))in *.
assert(Decl:body=function_body guestFn_decode_account_from_leaf).
{ pose proof Enter as(vs & _ & Lookup & _).
exact(Qao.mapped_body _ _ _ _ _ _ _ _ _ CallerCode replay_decoder_decl Lookup). }
split.
- subst body;refine(decoder_return_floor z t (w2n ws) ret CallerCode _ Run).
exists hp;split;[exact(proj1 Ptr)|exact Live].
- intros a Above Below;rewrite <-(Keep a Above Below).
refine(older_decoder_cell start caller t decode_call decode_args body ls rt ret a out Map Base Actual Here Enter Constants
Destination ltac:(lia) Fit _ Run).
exists hp,fp,sp;split;[exact Ptr|split;[exact Arenas|]];lia.
Qed.
End QcMZ.

Module QbUZ.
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
Import QrF QEB QaA QT QU QdO Qf3 Qap QpG QbS QcJ QQ Qcb Qab Qai QaB Qaf Qan QJ Qag QaN Q8y Qauu Qbdu QcMZ QajU QbN Qaa QN Qa9 QG Qa2V Qao.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Abbreviation leaf_body:=(function_body guestFn_ws_account_leaf).
Local Definition loc x:=Var Local(strlit x):exp 64.

Local Definition no_account_branch:prog 64:=
If(Cmp Equal(RField 0(loc "leaf"))(Const(n2w 0)))(panLang.Return(Const(n2w 1)))Skip.

Local Definition optional_allocate:prog 64:=
DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]
(Seq decode_call(panLang.Return(loc "a"))).

Local Definition optional_after_leaf:=Seq no_account_branch optional_allocate.

Local Example replay_optional_shape:optional_account_body=
DecCall(strlit "leaf")(Comb[One;One;One])(strlit "ws_account_leaf")[loc "addr"]optional_after_leaf.
Proof. reflexivity. Qed.

Local Example replay_account_leaf_decl:
FLOOKUP guest_table(strlit "ws_account_leaf")=
Some([(strlit "addr",One)],(leaf_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Local Lemma no_account_branch_frame {F}(en s t:state 64 F) ws hi r:
code s=guest_table ->replay_registry_interval en ws hi s ->
evaluate(no_account_branch,s)=(r,t) ->replay_registry_interval en ws hi t.
Proof.
intros Code Own Run;apply(replay_registry_interval_frame en s t ws hi);[|exact Own].
exact(read_only_sound (fun _=>false)ltac:(intros f NotRead;discriminate NotRead)no_account_branch
eq_refl s t r Code Run).
Qed.

Import Qb1m.
Theorem scoped_optional_account_frame_on_return {F}(local:bool)(start en final:state 64 F)ws hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (lookup_scope local) en ->
evaluate(lookup_scope local,en)=(outcome,final) ->lower<=clock final ->
w2n sponge_frontier<=hi ->
(forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=hi) ->hi<=w2n ws ->
allocated_through(w2n ws)(globals en) ->
optional_account_frame (lookup_scope local) en (replay_registry_interval en ws hi).
Proof.
intros Map Base Constants Standalone Saved From Whole Low Sponge Nibble Hi Alloc s t ret Scope Run Prior.
pose proof(path_mapped _ _ _ _ Map From)as EntryMap.
pose proof(path_code _ _ (proj1 EntryMap) _ _ Scope)as Code.
assert(Eight:8<=w2n sponge_frontier)by(change(8<=2701132496);lia).
assert(Ws:8<=w2n ws)by lia.
rewrite replay_optional_shape in Run.
destruct(returning_local_binding _ _ _ _ _ s t ret Run)
as(body & ls & rt & value & mid & last & Enter & Leaf & Edge & Tail & ->).
pose proof Enter as(vs & Args & Lookup & Time).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code replay_account_leaf_decl Lookup)as ->.
assert(LeafAt:reached (lookup_scope local) en leaf_body(set_locals ls(dec_clock s))).
{ refine(entry_reached _ _ _ _ _ _ _ _ _ Scope _ Enter).
rewrite replay_optional_shape;split;reflexivity. }
assert(Nib:forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->
w2n p+64<=hi)by exact Nibble.
pose proof(scoped_returning_replay_account_leaf_frame local start en (set_locals ls(dec_clock s))mid ws hi value
Map Base From LeafAt Alloc Sponge Hi Nib Prior Leaf)as AfterLeaf.
lazymatch type of Tail with evaluate(_,?state)=_=>set(z:=state)in * end.
assert(Later:lreach optional_account_body s optional_after_leaf z).
{ rewrite replay_optional_shape;exact(lrs _ _ _ _ _ _ (lr0 _ _)Edge). }
pose proof(path_code _ _ Code _ _ (lreach_reached _ _ _ _ Later))as CodeZ.
change(evaluate(Seq no_account_branch optional_allocate,z)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(no_account_branch,z))as[[r|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(no_account_branch_frame en z u ws hi _ CodeZ AfterLeaf Guard).
- assert(AtAlloc:lreach optional_account_body s optional_allocate u)
by exact(lrs _ _ _ _ _ _ Later(l_seqr no_account_branch optional_allocate z u Guard)).
pose proof(no_account_branch_frame en z u ws hi _ CodeZ AfterLeaf Guard)as PriorAlloc.
unfold optional_allocate in Tail.
destruct(returning_local_binding _ _ _ _ _ u last ret Tail)
as(alloc & als & art & record & allocated & last' & AllocEnter & Allocate & AllocEdge & Rest & ->).
pose proof(scoped_replay_allocator_keeps_registry local en ws hi optional_allocate(strlit "alloc")[Const(n2w 56)]
EntryMap eq_refl u alloc als art _ allocated
(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _ AtAlloc))
PriorAlloc AllocEnter Allocate Logic.I)as AfterAlloc.
lazymatch type of Rest with evaluate(_,?state)=_=>set(d:=state)in * end.
assert(DecodePrefix:lreach optional_account_body s(Seq decode_call(panLang.Return(loc "a")))d)
by exact(lrs _ _ _ _ _ _ AtAlloc AllocEdge).
assert(DecodeSite:lreach optional_account_body s decode_call d)
by exact(lrs _ _ _ _ _ _ DecodePrefix(l_seql decode_call _ d)).
destruct(returning_sequence decode_call (panLang.Return(loc "a")) d last' ret eq_refl Rest)
as(w & Decode & End).
destruct(call_none _ _ _ _ Decode)as(decoder & dls & drt & dval & decoded & DecoderEnter & Decoder & ->).
pose proof(scoped_returning_replay_decoder_keeps_registry local start en s d decoded final ws hi lower decode_args decoder dls drt dval outcome
Map Base Constants Standalone Saved From Whole Low Alloc Ws Scope DecodeSite DecoderEnter eq_refl AfterAlloc Decoder)as P.
pose proof(returned_empty_locals _ _ _ _ End)as Final;subst last'.
exact P.
Qed.
End QbUZ.

Module Qci1.
Import Base.
Import words.
Import panSem.
Import QaIy Qaii Qats QaG Qma QQr QOK QHf QIk QaDJ Qat Qs4 QZ Qad Qu6 QtF.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QaWt QaHb QakJ QN QT Qaf.
Import finite_map.
Import Parameters.
Import Qcvx Qcvy QbUZ QcJ Qbdu QpG QbS QbN Qai Qa2V QcX QcB Qae QajU QaN QJ QQ QG QU QaW Qah ProtectedGlobal Qap QhY Qb1m Qaa Qan.
Theorem optional_account_graph_on_return {F}(start s t:state 64 F)h out sec ret:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start optional_account_body s ->account_loop_graph s h out sec ->
evaluate(optional_account_body,s)=(Some(panSem.Return ret),t) ->account_loop_graph t h out sec.
Proof.
intros M B Constants P S At (hp & root & live & kinds & Graph & Paths) Run.
pose proof(proj1 Graph)as Hp;pose proof(proj1(proj2 Graph))as Hash.
destruct(optional_entry_heap start s M B At)as(old & Old & _ & Lim & Al).
unfold heap_ptr_at in Hp;rewrite Hp in Old;injection Old as <-.
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact Hp|split;[lia|exact Lim]]).
set(lo:=key_workspace_end out).
assert(Front:w2n sponge_frontier<=lo)by(unfold lo,key_workspace_end;apply N.le_max_l).
assert(Nib:forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p N;pose proof(optional_scratch_order start s M B At out Hash p N);
unfold lo,key_workspace_end;pose proof(N.le_max_r(w2n sponge_frontier)(w2n out+40));lia. }
assert(Fit:lo<=w2n hp)by(destruct Graph as(_ & _ & Size & Low & _);unfold lo;lia).
assert(Prior:replay_registry_interval s hp lo s)by(split;[exact Alloc|intros;reflexivity]).
pose proof(scoped_optional_account_frame_on_return true start s t hp lo 0 (Some(panSem.Return ret))
M B Constants P S At Run (N.le_0_l _) Front Nib Fit Alloc s t ret(reached_root _ _)Run
Prior)as((next & Next & Rise & _) & Words).
refine(account_graph_interval_frame s t h hp out root sec live kinds next optional_account_body _ Graph Paths Al Next Rise _ Run Words).
exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(optional_account_body,s)(path_code _ _ (proj1 M) _ _ At)eq_refl _ _ Run).
Qed.
End Qci1.

Module QaJb.
Import Base Classical.
Import words.
Import panSem.
Import QaIy Qaii Qats QaG Qma QQr QOK QHf QIk QaDJ Qat Qs4 QZ Qad Qu6 QtF.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QaWt QaHb QakJ QN QT Qaf.
Import Ast.
Import QsA Qar QaH Qg2 QhY QU QaN QQ QJ ProtectedGlobal Qah QaW Qae.
Definition replay_trie_cells {F}(s:state 64 F)h hp root sec live kinds a:Prop:=
cells(witness_memory h hp kinds live)a \/cells(trie_handle h root sec)a \/witness_path_cells s live kinds a.
End QaJb.

Module QaoQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbBU Qa8f QaDL QaWt Qa6N Qa1D QbPs Qad QaSF QapZ Qa0r QbF3 QaEi QaQF QR1 Qa6O Qa8g Qa98 QVl QCt Qaii Qarb Qa8h QakJ QtF QaOP QaSE QbN Qai QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv Qcj QU Qdb Qae.
Import Qbhp Qdk Qf3 QnC.
Import QciZ Qbdu Qer QIt Qao Qa2V Qac.
Import QatJ Qci0 Qci1 QaJb Qjd QaH QsA Qar QjT QpG QbS Qab Qq4 QhL QgZ Qiu Qay.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).


Local Definition cache_write(p:prog 64):=match p with Call _ f(Var Local m::_)=>bool_decide(f=strlit "htab_set") &&bool_decide(m=strlit "cache")|_=>false end.
Local Example cache_heap_checked:forallb(excluded_entry cache_write writer_family)(functions guestAst)=true /\
forallb(excluded_entry cache_write init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example table_decl:FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
End QaoQ.

Module QawH.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad QaA Qac Qat.
Import QR1 Qan QJ Qaf Qa9 Qer Qf3 QIt QbQ QdR.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition normal_call_leaf (family:funname->bool)(p:prog 64):bool:=
match p with Skip|Assign Local _ _|panLang.Return _=>true
|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>family f |_=>false end.
Definition returning_site_frame {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop) p f args:=
forall s body ls rt ret t,lreach root en p s ->P s ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->P t.
Theorem checked_returning_calls {F} root(en:state 64 F)(P:state 64 F->Prop) family:
normal_region_check(normal_call_leaf family)family root=true ->
(forall s t,state_frame t=state_frame s ->P s ->P t) ->
(forall p f args,family f=true ->calls_here p f args ->returning_site_frame root en P p f args) ->
P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Same Calls Initial q s Site.
assert(Atom:forall p,normal_call_leaf family p=true ->normal_region_phrase root en P p).
{ intros p Mark u t At Own Run;destruct p;cbn[normal_call_leaf]in Mark;try discriminate.
- rewrite evaluate_eqn in Run;injection Run as <-;exact Own.
- destruct v;try discriminate;destruct(assignment_state _ _ _ _ Run)as(x & _ & ->);eapply (Same u);[reflexivity|exact Own].
- destruct o as[[dst handler]|];try discriminate;destruct dst as[[scope key]|];[destruct scope|];destruct handler;try discriminate.
+ destruct(assignment_call _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & Args & Lookup & Body & ->).
eapply (Same z);[reflexivity|];eapply(Calls (Call(Some(Some(Local,key),None))m l) m l Mark (conj eq_refl eq_refl) u body ls rt val z At Own);[exists vs;exact(conj Args(conj Lookup(assigned_call_clock _ _ _ _ _ Run)))|exact Body].
+ destruct(call_none _ _ _ _ Run)as(body & ls & rt & val & z & Enter & Body & ->).
eapply (Same z);[reflexivity|];exact(Calls (Call(Some(None,None))m l) m l Mark(conj eq_refl eq_refl) u body ls rt val z At Own Enter Body).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
assert(Bind:forall key sh f args tail (st u:state 64 F),family f=true ->lreach root en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Name At Edge Own;inversion Edge;subst.
match goal with Body:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>eapply(Same z);[reflexivity|]end;eapply(Calls (DecCall key (shape_of val) f args tail) f args Name(conj eq_refl eq_refl));eassumption. }
destruct(normal_region_at_site root en P (normal_call_leaf family)family Same Atom Bind q s Check Initial Site)as[(_ & Done)|(p & u & Leaf & At & Own & Last)];[exact Done|].
destruct(lreach_first _ _ _ _ Last)as[(_ & ->)|(? & ? & Edge & _)];[exact Own|].
inversion Edge;subst;cbn[normal_call_leaf]in Leaf;try discriminate.
match type of Leaf with context[match ?dst with _=>_ end]=>destruct dst as[[sc k]|];[destruct sc|];discriminate end.
Qed.
End QawH.

Module Qauh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Qbhn QbFT QlK Qb0 QsA Qam QaX QaH Qar QaN Qg2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition replay_table_pair {F} primary secondary (protect:word 64->Prop)(s:state 64 F):=
exists hp r peer,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\table_address r=primary /\table_address peer=secondary /\
table_bytes r=20 /\table_bytes peer=20 /\truncate_row s hp r /\truncate_row s hp peer /\apart_from(instance_segments peer)r /\
forall a,protect a ->separated_row_word hp r a /\separated_row_word hp peer a.
Lemma replay_pair_swap {F} primary secondary protect(s:state 64 F):
replay_table_pair primary secondary protect s ->replay_table_pair secondary primary protect s.
Proof.
intros(hp & r & peer & H & L & A & B & X & Y & R & Q & Apart & P).
exists hp,peer,r;split;[exact H|split;[exact L|split;[exact B|split;[exact A|split;[exact Y|split;[exact X|split;[exact Q|split;[exact R|split;[exact(apart_instances _ _ Apart)|]]]]]]]]].
intros a Hit;destruct(P a Hit);auto.
Qed.
Lemma separated_word_later (hp stop:word 64)row a:
w2n hp<=w2n stop ->separated_row_word hp row a ->separated_row_word stop row a.
Proof.
intros Grow(b & n & Low & Sz & Top & Apart & Own);exists b,n;split;[exact Low|split;[exact Sz|split;[lia|exact(conj Apart Own)]]].
Qed.
Theorem replay_pair_set {F}(s t:state 64 F)primary secondary protect key value ret:
replay_table_pair primary secondary protect s ->(forall hp,heap_ptr_at s hp ->aligned 3 hp) ->
w2n key+20+7<=w2n primary ->mapped s ->has_word s(strlit "t")primary ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
replay_table_pair primary secondary protect t /\forall a,protect a ->memory t a=memory s a.
Proof.
intros(hp & r & peer & H & Lim & <- & <- & Size & Bytes & Row & Peer & Apart & Protect) A Fit M T K V Run.
rewrite <-Size in Fit.
split;[|intros a Hit;exact(separated_row_set_word s t hp r key value ret a(proj1 Row)H Lim M T K V Run(proj1(Protect a Hit)))].
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(setter_keeps_frontier (w2n hp)s t _ M Alloc Run Logic.I)as(top & Ptr & Grow & Limit).
destruct(older_set_with_peer s t hp r peer key value ret Row Peer Apart H (A hp H) Lim Fit M T K V Run)as(P & [Same|(nodes & ord & stop & S & Al & New & Siblings)]).
- exists top,r,peer;split;[exact Ptr|split;[exact Limit|split;[reflexivity|split;[reflexivity|split;[exact Size|split;[exact Bytes|split;[exact(cache_heap_advance _ hp top _ Same Grow)|split;[exact(cache_heap_advance _ hp top _ P Grow)|split;[exact Apart|]]]]]]]]].
intros a Hit;destruct(Protect a Hit)as(X & Y);split;apply(separated_word_later hp top);assumption.
- unfold heap_ptr_at in S;rewrite Ptr in S;injection S as <-.
exists top,(relocated_row r hp nodes ord),peer;split;[exact Ptr|split;[exact Limit|split;[reflexivity|split;[reflexivity|split;[exact Size|split;[exact Bytes|split;[exact New|split;[exact(cache_heap_advance _ hp top _ P Grow)|split;[exact Siblings|]]]]]]]]].
intros a Hit;destruct(Protect a Hit)as(X & Y);split;[exact(moved_cache_separation t hp top r nodes ord a(proj1 New)Grow X)|exact(separated_word_later hp top peer a Grow Y)].
Qed.
End Qauh.

Module Qauv.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QaoD QawG Qbhn Qbw Qa2 Qa3 QaJ Qef QaX QaH Qar Qb0 Qlw Qcf Qam Qbi QjT QJ Qa9 Qauu Qan.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_root_table:prog 64:=match after_cache_copy with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example new_decl:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem replay_root_table_entry {F}(en caller:state 64 F)hp cache target:
mapped en ->heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->truncate_row en hp cache ->
target<>after_cache_copy ->lreach after_cache_copy en target caller ->
exists u last roots,table_address roots=hp /\table_bytes roots=20 /\has_word u(strlit "new_roots")hp /\
mapped u /\heap_ptr_at u last /\aligned 3 last /\w2n hp+88<=w2n last<=w2n heap_limit /\
truncate_row u last cache /\truncate_row u last roots /\apart_from(instance_segments cache)roots /\
lreach after_cache_copy en after_root_table u /\lreach after_root_table u target caller.
Proof.
intros M H Al L Cache Diff At.
destruct(ProofBatch0063.QaoD.binding_path _ _ _ _ after_root_table en caller target Diff At)as(pc & ls & rt & val & z & Enter & Body & Step & Tail).
set(args:=[Const(n2w 20);Const(n2w 64)]:list(exp 64)).
destruct(checked_scalar_call_argument en _ args pc ls rt _ _ _ 0%nat _ _ (proj1 M)Enter new_decl eq_refl eq_refl)
as(size & -> & Sz & K);change(Some(ValWord(n2w 20:word 64))=Some(ValWord size))in Sz;injection Sz as <-.
destruct(checked_scalar_call_argument en _ args _ ls rt _ _ _ 1%nat _ _ (proj1 M)Enter new_decl eq_refl eq_refl)
as(cap & _ & Cp & C);change(Some(ValWord(n2w 64:word 64))=Some(ValWord cap))in Cp;injection Cp as <-.
pose proof(proj1 Cache)as(Base & Width & Wide & Content).
assert(Top:w2n(table_address cache)+88<=w2n hp).
{ pose proof(reusable_table_contents_segments en hp _ _ _ _ Content Base Wide (table_address cache)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit);exact Fit. }
set(entry:=set_locals ls(dec_clock en))in *.
destruct(returned_record_constructor entry z hp 20 24 32 val M H ltac:(lia) L Al ltac:(vm_compute;reflexivity) K C Body)
as(-> & stop & Ptr & Az & Ext & Empty).
destruct(empty_row_instance z hp stop account_index_table ltac:(lia) ltac:(apply block_row_compatible;apply in_or_app;right;left;reflexivity) Empty)
as(row & Addr & Bytes & Stride & BaseR & WidthR & WideR & ContentsR).
assert(New:truncate_row z stop row).
{ split;[exact(conj BaseR(conj WidthR(conj WideR(fresh_contents_reusable _ _ _ _ _ _ ContentsR))))|].
left;rewrite Addr;destruct Empty as(ks & ns & ord & half & _ & _ & E & _);exact E. }
destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 M)in Lookup.
destruct(returning_replay_allocation en z (strlit "htab_new")vs _ ls rt hp (ValWord hp)eq_refl M H L Lookup Body)as(_ & Old).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).
assert(Updated:truncate_row z stop cache)by exact(replay_older_cache_frame en z hp cache stop Cache ltac:(lia) D Byte Old).
set(u:=set_var(strlit "new_roots")(ValWord hp)(set_locals(locals en)z))in *.
exists u,stop,row;split;[exact Addr|split;[exact Bytes|split]].
- unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact(mapped_preserved _ _ _ _ Body M)|split;[exact Ptr|split;[exact Az|split;[exact Ext|split;[exact(truncate_row_data z u stop cache eq_refl eq_refl eq_refl Updated)|split;[exact(truncate_row_data z u stop row eq_refl eq_refl eq_refl New)|split;[|exact(conj Step Tail)]]]]]]].
intros b len d n Seg Target;pose proof(reusable_table_contents_segments en hp _ _ _ _ Content Base Wide b len Seg)as(_ & _ & Bound).
destruct (proj1 New) as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _).
destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;rewrite <-Addr in Bound;lia.
Qed.
End Qauv.

Module Qavz.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Qauv QaoD Qauh QawG Qb0 QaH Qar Qam QsA Qa9 Qdv.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition old_cache_words (fence a:word 64):Prop:=exists b n,88<=w2n b /\24<=n /\w2n b+n<=w2n fence /\contained_word b n a.
Lemma root_table_local {F}(en caller:state 64 F)roots target:
has_word en(strlit "new_roots")roots ->lreach after_root_table en target caller ->has_word caller(strlit "new_roots")roots.
Proof.
intros R S;unfold has_word;rewrite(lreach_lkeep (strlit "new_roots") after_root_table en target caller ltac:(vm_compute;reflexivity) S);exact R.
Qed.
Theorem initialized_replay_pair {F}(en caller:state 64 F)hp row bs target:
mapped en ->heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->truncate_row en hp row ->table_bytes row=20 ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->
target<>replay ->target<>after_cache_copy ->lreach replay en target caller ->
exists copied u roots,lreach replay en after_cache_copy copied /\lreach after_cache_copy copied after_root_table u /\
has_word copied(strlit "cache")hp /\has_word u(strlit "new_roots")roots /\w2n hp+88<=w2n roots /\
mapped u /\replay_table_pair hp roots (old_cache_words hp)u /\lreach after_root_table u target caller.
Proof.
intros M H Al L Row Size Bs Slot Diff D2 Visit.
destruct(reached_cache_ownership true en caller hp row bs target(proj2 Row)M H Al L(proj1 Row)Bs Slot Diff Visit)
as(copied & c & next & Addr & Bytes & Cache & Mc & Hc & Ac & Lc & Rc & Jc & Old & Step & Rest).
pose proof Rc as(_ & _ & _ & _ & _ & _ & _ & End & pos & nx & live & slots & ((Tn & No & Eo) & _) & _).
assert(Edge:w2n hp+88<=w2n next)by(rewrite <-Addr;lia).
destruct(replay_root_table_entry copied caller next c target Mc Hc Ac Lc (conj Rc Jc) D2 Rest)
as(u & stop & roots & RootAddr & RootSize & Root & Mu & Hu & Au & Cap & C & R & Apart & Route & Tail).
exists copied,u,next;split;[exact Step|split;[exact Route|split;[exact Cache|split;[exact Root|split;[exact Edge|split;[exact Mu|split;[|exact Tail]]]]]]].
exists stop,c,roots;split;[exact Hu|split;[exact(proj2 Cap)|split;[exact Addr|split;[exact RootAddr|split;[congruence|split;[exact RootSize|split;[exact C|split;[exact R|split;[apply apart_instances;exact Apart|]]]]]]]]].
intros a (b & n & Low & Sz & Top & Own);split.
- eapply(earlier_region_separated_from_cache u stop c b n a(proj1 C)Low Sz);[now rewrite Addr|exact Own].
- eapply(earlier_region_separated_from_cache u stop roots b n a(proj1 R)Low Sz);[rewrite RootAddr;lia|exact Own].
Qed.
End Qavz.

Module QajA.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition cache_site:=QaoQ.cache_write.


Definition replay_item_inputs {F}(en:state 64 F)cache:Prop:=
forall p s,(p=account_cache_item \/p=storage_cache_item) ->lreach replay en p s ->
exists row,has_word s(strlit "sw")(table_address row) /\reusable_instance_ready s cache row /\table_bytes row=20.


Local Lemma lexical_compose {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros A B;induction B;[exact A|eapply lrs;eassumption]. Qed.
End QajA.

Module QbF4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qau6 QaCE QcU Qa9 Qcj QT QN QJ Qaf QaN.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_value_encoding(p:prog 64):=
invokes_name(strlit "u256_to_be_min")p || invokes_name(strlit "rlp_encode_bytes")p.

Definition replay_copy_encoding:=invokes_name(strlit "memcpy").

Definition replay_account_encoding key(p:prog 64):=
match p with
| DecCall _ _ name [_;_;_;_;Var Local output] _=>
bool_decide(name=strlit "encode_account") && bool_decide(output=key)
| _=>false
end.

Local Lemma replay_output_allocations {F}(en:state 64 F) floor key span p s:
code en=guest_table ->allocated_through floor(globals en) ->
lreach replay_body en p s ->
match p with
| DecCall k _ f args _=>k=key ->is_fixed_alloc span f args=true ->
allocated_through floor(globals s)
| _=>True
end.
Proof.
intros Code Alloc Site;destruct p;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _).
apply bool_decide_spec in Name;subst m0.
refine(replay_heap_floor_at_destination en s floor _ Code Alloc(lreach_reached _ _ _ _ Site) _).
vm_compute;reflexivity.
Qed.

Theorem replay_output_slot {F}(en s:state 64 F) key span floor p target:
code en=guest_table ->allocated_through floor(globals en) ->
keeps_local key replay_body=true ->
retains_allocated_buffer key span target false replay_body=true ->
lreach replay_body en p s ->target p=true ->
placed_lexical_buffer s key span floor.
Proof.
intros Code Alloc Keep Check Site Mark.
exact(lexical_allocated_buffer replay_body en key span floor target p s Code Keep Check
(fun p0 s0 At=>replay_output_allocations en floor key span p0 s0 Code Alloc At)Site Mark).
Qed.

Theorem replay_value_buffer {F}(en s:state 64 F) floor p:
code en=guest_table ->allocated_through floor(globals en) ->
lreach replay_body en p s ->replay_value_encoding p=true ->
placed_lexical_buffer s(strlit "vbuf")96 floor.
Proof.
intros Code Alloc At Site.
exact(replay_output_slot en s (strlit "vbuf")96 floor p replay_value_encoding Code Alloc
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Site).
Qed.

Theorem replay_copy_buffer {F}(en s:state 64 F) floor p:
code en=guest_table ->allocated_through floor(globals en) ->
lreach replay_body en p s ->replay_copy_encoding p=true ->
placed_lexical_buffer s(strlit "enc")40 floor.
Proof.
intros Code Alloc At Site.
exact(replay_output_slot en s (strlit "enc")40 floor p replay_copy_encoding Code Alloc
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Site).
Qed.

Theorem replay_account_buffer {F}(en s:state 64 F) floor p key:
code en=guest_table ->allocated_through floor(globals en) ->
lreach replay_body en p s ->(key=strlit "enc" \/key=strlit "enc2") ->
replay_account_encoding key p=true ->
placed_lexical_buffer s key 128 floor.
Proof.
intros Code Alloc At [First|Second] Site;subst key.
- exact(replay_output_slot en s (strlit "enc") 128 floor p (replay_account_encoding(strlit "enc")) Code Alloc
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Site).
- exact(replay_output_slot en s (strlit "enc2") 128 floor p (replay_account_encoding(strlit "enc2")) Code Alloc
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Site).
Qed.
End QbF4.

Module Qbjx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdv Qjr QjT QT QU Qay Qcj Qcx QbR Qce Qau6 QcU Qgh QgV Qan QJ QaN QbF4 QN Qa9 Qae.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation block_body:=(function_body guestFn_execute_block).
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).



Local Definition block_root_allocation (p:prog 64):=
match p with DecCall k _ f args _=>bool_decide(k=strlit "root") && is_fixed_alloc 32 f args|_=>false end.







Local Example replay_output_decl:
FLOOKUP guest_table(strlit "compute_state_root")=
Some([(strlit "out",One)],(replay_body,One)).
Proof. vm_compute;reflexivity. Qed.




Local Definition storage_root_output(p:prog 64):=
match p with
| panLang.Call _ f [Var Local k;Var Local dst]
| DecCall _ _ f [Var Local k;Var Local dst] _=>
bool_decide(f=strlit "mpt_root") && bool_decide(k=strlit "mpt") && bool_decide(dst=strlit "root")
| _=>false
end.

Local Example root_output_routes:
keeps_local(strlit "root")replay_body=true /\
retains_allocated_buffer(strlit "root")32 storage_root_output false replay_body=true /\
keeps_local(strlit "out")replay_body && nobind(strlit "out")replay_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem replay_root_buffer {F}(en caller:state 64 F) floor p args:
code en=guest_table ->allocated_through floor(globals en) ->
placed_lexical_buffer en(strlit "out")32 floor ->
lreach replay_body en p caller ->calls_here p(strlit "mpt_root")args ->
exists out expr,List.nth_error args 1=Some expr /\eval caller expr=Some(ValWord out) /\
floor<=w2n out /\w2n out+32<=w2n heap_limit.
Proof.
intros Code Alloc External At Here.
destruct root_output_routes as(Keep & Track & Output).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Shape.
change(In args [[Var Local(strlit "mpt");Var Local(strlit "root")];
[Var Local(strlit "state_mpt");Var Local(strlit "out")]])in Shape.
destruct Shape as[<-|[<-|[]]].
- assert(Mark:storage_root_output p=true).
{ unfold storage_root_output;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[Name Arguments];subst;reflexivity. }
destruct(replay_output_slot en caller (strlit "root")32 floor p storage_root_output
Code Alloc Keep Track At Mark)as(out & Val & Low & High).
exists out,(Var Local(strlit "root"));auto.
- destruct External as(out & Val & Low & High).
assert(OutWord:has_word caller(strlit "out")out).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Output At);exact Val. }
exists out,(Var Local(strlit "out"));auto.
Qed.
End Qbjx.

Module QgS.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac Qgt Qag Qcc QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import QeT.
Import QdK Qan Qa9.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F -> Prop).
Definition lexical_frame p := forall s t r,lreach root start p s ->
evaluate(p,s)=(r,t) ->normal_control r ->P(state_frame s) ->P(state_frame t).
Definition lexical_frame_calls (allow:mlstring->bool) := forall site caller f args body ls rt,
lreach root start site caller ->calls_here site f args ->allow f=true ->entry_call caller f args body ls rt ->
forall z v,evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->
P(state_frame caller) ->P(state_frame z).
Hypothesis Code:code start=guest_table.
Lemma lexical_frame_loop g b:lexical_frame b -> lexical_frame (While g b).
Proof.
intros Body s;remember (clock s) as n;revert s Heqn;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r R E Good Initial;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;exact Initial].
destruct (negb _) eqn:Z;[|injection E as <- <-;exact Initial].
apply Bool.negb_true_iff in Z;assert (Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct (clock s=?0) eqn:C;[injection E as <- <-;exact Initial|apply N.eqb_neq in C].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B.
pose proof (Body _ _ _ (lrs _ _ _ _ _ _ R (l_wbody _ _ _ _ G Nz C)) B) as D.
pose proof (evaluate_clock _ _ _ _ B) as L;change (clock u<=clock s-1) in L.
destruct o as [[]|];try solve [injection E as <- <-;first [exact(D I Initial)|exact(D Good Initial)]].
all:refine (IH (clock u) ltac:(lia) u eq_refl t r _ E Good (D I Initial));eapply lrs;[exact R|eapply l_wnext;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma checked_lexical_frame_control special allow:lexical_frame_calls allow ->
(forall p,special p=true -> lexical_frame p) ->
forall p,checked_frame_control special allow p=true -> lexical_frame p.
Proof.
intros Env Special p;induction p;cbn [checked_frame_control];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct (special cmd) eqn:Sp;[exact (Special cmd Sp)|] end;try discriminate Q;
try solve [apply lexical_frame_loop,IHp,Q].
all:intros st t r R E Good Initial;pose proof (lreach_code _ _ _ _ Code R) as C;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;exact Initial.
- destruct (eval st e) as [v|] eqn:V;[|injection E as <- <-;exact Initial];destruct (bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;exact Initial].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (IHp Q _ _ _ (lrs _ _ _ _ _ _ R (l_dec _ _ _ _ _ _ V S)) B Good Initial).
- destruct v;try discriminate Q;destruct (eval st e);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact Initial.
- apply Bool.andb_true_iff in Q as [A B];destruct (evaluate(p1,st)) as [o u] eqn:L.
pose proof (IHp1 A _ _ _ (lrs _ _ _ _ _ _ R (l_seql _ _ _)) L) as D.
destruct o;[injection E as <- <-;exact(D Good Initial)|];apply (IHp2 B _ _ _ (lrs _ _ _ _ _ _ R (l_seqr _ _ _ _ L)) E Good);exact(D I Initial).
- apply Bool.andb_true_iff in Q as [A B];destruct (eval st e) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;exact Initial].
pose proof (lrs _ _ _ _ _ _ R (l_branch _ p1 p2 _ _ G)) as BR.
destruct (negb _);[exact (IHp1 A _ _ _ BR E Good Initial)|exact (IHp2 B _ _ _ BR E Good Initial)].
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;exact Initial].
all:destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact Initial].
all:destruct (clock st=?0) eqn:Cl;[injection E as <- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert (Entry:entry_call st m l pc ls sh) by (exists vs;auto).
all:rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:B.
all:destruct o as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
all:pose proof (Env _ _ _ _ _ _ _ R (conj eq_refl eq_refl) Q Entry _ v B) as D.
all:destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact (D Initial).
- apply Bool.andb_true_iff in Q as [A B].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:V;[|injection E as <- <-;exact Initial].
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact Initial].
destruct (clock st=?0) eqn:Cl;[injection E as <- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert (Entry:entry_call st m0 l pc ls sh) by (exists vs;auto).
rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:Run.
destruct o as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
pose proof (Env _ _ _ _ _ _ _ R (conj eq_refl eq_refl) A Entry _ v Run) as D.
destruct (_ && _)%bool eqn:Sh;[|injection E as <- <-;exact (D Initial)];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [o z] eqn:Body;injection E as <- <-.
exact (IHp B _ _ _ (lrs _ _ _ _ _ _ R (l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Run S T)) Body Good (D Initial)).
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;exact Initial];destruct (_ && _)%bool;injection E as <- <-;exact Initial.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;exact Initial.
Qed.
End NormalEffects.

Import Qkj.
Lemma frame_at_lexical_site {F} root(start:state 64 F) P p:normal_frame root start P p ->lexical_frame root start P p.
Proof. intros All s t r Site;exact(All s t r(lreach_reached _ _ _ _ Site)). Qed.
Lemma call_at_lexical_site {F} root(start:state 64 F)P allow site u f args body ls rt:
code start=guest_table ->returning_frame_calls root start P allow ->
lreach root start site u ->calls_here site f args ->allow f=true ->entry_call u f args body ls rt ->
forall z v,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P(state_frame u) ->P(state_frame z).
Proof.
intros C All Visit Here A Entry;pose proof(lreach_reached _ _ _ _ Visit)as At.
pose proof(enter_observed_call root start site u f args body ls rt At Here Entry)as Body.
destruct Entry as(vs & _ & L & _);rewrite(lreach_code _ _ _ _ C Visit)in L.
intros z v E;exact(All _ _ _ _ _ A L _ _ _ Body E).
Qed.
Import QKr QaL QaG.
Theorem lexical_prefix_frame {F} root(start:state 64 F)frame special mark allow q u p s:
code start=guest_table ->(forall p,special p=true ->lexical_frame root start (fun st=>holds frame(memory st))p) ->lexical_frame_calls root start (fun st=>holds frame(memory st))allow ->
caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->
lreach root start p s ->holds frame(memory s) ->holds frame(memory u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply lrs;[exact At|apply l_dec;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head & Rest);apply(IHTrail Rest);[eapply lrs;[exact At|apply l_seqr;assumption]|].
exact(checked_lexical_frame_control root start _ C special allow Calls Special
a Head s mid None (lrs _ _ _ _ _ _ At (l_seql _ _ _)) H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+ eapply lrs;[exact At|eapply l_cont;eassumption].
+ exact(Calls _ _ _ _ _ _ _ At (conj eq_refl eq_refl) Allowed H0 mid v H1 Held).
Qed.
End QgS.

Module QaKt.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac Qgt Qag Qcc QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import QeT.
Import QdK Qan Qa9.
Import string.
Import Ast.
Import QgS QKr QaL Qub QkI QaGH Qb1 QL3 Qaj.
Theorem lexical_prefix_state_frame {F} root(start:state 64 F)(P:state 64 F->Prop) special mark allow q u p s:
code start=guest_table ->(forall p,special p=true ->lexical_frame root start P p) ->lexical_frame_calls root start P allow ->
caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->
lreach root start p s ->P(state_frame s) ->P(state_frame u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply lrs;[exact At|apply l_dec;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head & Rest);apply(IHTrail Rest);[eapply lrs;[exact At|apply l_seqr;assumption]|].
exact(checked_lexical_frame_control root start _ C special allow Calls Special
a Head s mid None (lrs _ _ _ _ _ _ At (l_seql _ _ _)) H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+ eapply lrs;[exact At|eapply l_cont;eassumption].
+ exact(Calls _ _ _ _ _ _ _ At (conj eq_refl eq_refl) Allowed H0 mid v H1 Held).
Qed.

Definition replay_block_calls f:= List.existsb(fun n=>bool_decide(f=n))
(List.map strlit ["process_unchecked_system_transaction";"state_fresh_tx";"track_ancestor_access";"decode_transaction";
"process_transaction";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit"]).
Definition block_index_assignment(p:prog 64):=match p with Assign Global key _=>bool_decide(key=strlit "bal_index")|_=>false end.
Definition root_alloc_mark:=bind_key(strlit "root").


Definition replay_output_phrase:=Eval vm_compute in match first_mark_before_call root_alloc_mark (strlit "compute_state_root")beacon_call_site with Some p=>p|None=>Skip end.
End QaKt.

Module Qbfl.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac Qgt Qag Qcc QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import QeT.
Import QdK Qan Qa9.
Import string.
Import Ast.
Import QgS QKr QaL Qub QkI QaGH Qb1 QL3 Qaj.
Import QaKt Qc4 QJK Qcz Qau Qao Qab QQ.
Local Abbreviation block:=(function_body guestFn_execute_block).
Local Abbreviation system:=(function_body guestFn_process_unchecked_system_transaction).
Theorem block_replay_beacon_prefix {F}(en caller:state 64 F)site args:
mapped en ->lreach block en site caller ->calls_here site(strlit "compute_state_root")args ->
exists b sys before,
reached block en beacon_call_site b /\reached beacon_call_site b system sys /\
caller_path root_alloc_mark replay_output_phrase before beacon_call_site b /\lreach replay_output_phrase before site caller.
Proof.
intros M At Here.
destruct(first_mark_run beacon_site_mark(strlit "compute_state_root")block beacon_call_site en caller site args eq_refl At Here)as(b & Prefix & Rest).
pose proof(lreach_reached _ _ _ _ (caller_path_lexical _ _ _ _ _ Prefix))as Beacon.
destruct(first_mark_run root_alloc_mark(strlit "compute_state_root")beacon_call_site replay_output_phrase b caller site args eq_refl Rest Here)as(before & Trail & End).
pose proof Trail as Copy;rewrite(proj1 beacon_call_shape)in Copy.
inversion Copy;subst;try discriminate.
match goal with Run:evaluate(beacon_call,b)=(None,?mid) |- _=>rewrite(proj2 beacon_call_shape)in Run;
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & z & Args & Look & Body & _) end.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(system,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M)_ _ Beacon) Fn Look)as ->.
exists b,(set_locals ls(dec_clock b)),before;split;[exact Beacon|split;[|exact(conj Trail End)]].
rewrite(proj1 beacon_call_shape);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
rewrite(proj2 beacon_call_shape);apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;eassumption]].
Qed.
End Qbfl.

Module QbbP.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qbjx Q15 Qau6 QdR Qdv Qmp Qcj QaQF QbR QQ Qlw QbP.
Import QcU.
Local Abbreviation block:=(function_body guestFn_execute_block).
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation mark:=Qbjx.block_root_allocation.
Local Abbreviation target:=(invokes_name(strlit "compute_state_root")).
Definition output_alloc_site:=Eval vm_compute in List.hd Skip(List.filter mark(subs block)).
Local Definition following:=match output_alloc_site with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Local Definition replay_call:prog 64:=Call(Some(None,None))(strlit "compute_state_root")[Var Local(strlit "root")].
Local Example allocation_scan:inside_mark mark target block=true /\List.filter mark(subs block)=[output_alloc_site] /\
allcalls(strlit "compute_state_root")following=[].
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem replay_allocation_transfer {F}(before caller:state 64 F)p args body ls rt:
mapped before ->lreach output_alloc_site before p caller ->calls_here p(strlit "compute_state_root")args ->
QJ.entry_call caller(strlit "compute_state_root")args body ls rt ->
exists upper,heap_ptr_at before upper /\
let entry:=set_locals ls(dec_clock caller)in
body=replay /\has_word entry(strlit "out")upper /\heap_ptr_at entry(heap_next upper(n2w 32)) /\
memory entry=memory before /\memaddrs entry=memaddrs before /\be entry=be before /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n heap_limit ->w2n upper+32<=w2n(heap_next upper(n2w 32))) /\w2n(heap_next upper(n2w 32))<=w2n heap_limit.
Proof.
intros M Path Here Enter.
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq replay_call following))before p caller)in Path.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(-> & _)|(pc & al & ar & value & last & Allocation & Run & _ & Tail)];[discriminate(proj1 Here)|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> & _)|[Direct|(mid & _ & After)]];[contradiction Here| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ After Here)as Bad;rewrite(proj2(proj2 allocation_scan))in Bad;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(-> & ->)|(q & u & E & _)];[|inversion E].
destruct Here as[_ <-].
pose proof(proj1 M)as Code.
destruct(checked_scalar_call_argument before _ _ pc al ar _ _ _ 0%nat _ _ Code Allocation QaQF.alloc_decl eq_refl eq_refl)
as(bytes & -> & Eq & Narg).
change(Some(ValWord(n2w 32))=Some(ValWord bytes))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals al(dec_clock before))last _ value Code Narg Run)
as(upper & Hp & Grow & Lim & -> & Mem & G).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
match type of Enter with QJ.entry_call ?st _ _ _ _ _=>set(callstate:=st)in * end.
assert(C:code callstate=guest_table)by(exact(proj1(mapped_preserved _ _ _ _ Run M))).
destruct(checked_scalar_call_argument callstate _ _ body ls rt _ _ _ 0%nat _ _ C Enter Qbjx.replay_output_decl eq_refl eq_refl)
as(ptr & -> & Local & Out).
change(FLOOKUP(locals callstate)(strlit "root")=Some(ValWord ptr))in Local;unfold callstate in Local;cbn[set_var set_locals locals]in Local;try rewrite FLOOKUP_UPDATE in Local;injection Local as <-.
exists upper;split;[exact Hp|split;[reflexivity|split;[exact Out|split;[|split;[exact Mem|split;[exact D|split;[exact Byte|split;[|exact(conj Grow Lim)]]]]]]]].
- unfold heap_ptr_at;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(heap_next upper(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intros k Diff;change(FLOOKUP(globals last)k=FLOOKUP(globals before)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.
End QbbP.
