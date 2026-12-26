From Candidate Require Import ProofBatch0053 ProofBatch0097 ProofBatch0098 ProofBatch0000 ProofBatch0033 ProofBatch0001 ProofBatch0075 ProofBatch0012 ProofBatch0045 ProofBatch0023 ProofBatch0039 ProofBatch0003 ProofBatch0002 ProofBatch0056 ProofBatch0079 ProofBatch0091 ProofBatch0013 ProofBatch0062 ProofBatch0046 ProofBatch0011 ProofBatch0055 ProofBatch0084 ProofBatch0096 ProofBatch0095 ProofBatch0061 ProofBatch0057 ProofBatch0047 ProofBatch0048 ProofBatch0054 ProofBatch0072 ProofBatch0089 ProofBatch0035 ProofBatch0073 ProofBatch0082 ProofBatch0088 ProofBatch0021 ProofBatch0004 ProofBatch0026 ProofBatch0083 ProofBatch0006 ProofBatch0007 ProofBatch0066 ProofBatch0022 ProofBatch0094 ProofBatch0014 ProofBatch0077 ProofBatch0040 ProofBatch0044 ProofBatch0059 ProofBatch0010 ProofBatch0034 ProofBatch0036 ProofBatch0063 ProofBatch0024 ProofBatch0025 ProofBatch0020 ProofBatch0043 ProofBatch0058 ProofBatch0018 ProofBatch0064 ProofBatch0074 ProofBatch0019 ProofBatch0028 ProofBatch0008 ProofBatch0005 ProofBatch0031 ProofBatch0076 ProofBatch0067 ProofBatch0081 ProofBatch0071 ProofBatch0038 ProofBatch0042 ProofBatch0051 ProofBatch0032 ProofBatch0029 ProofBatch0068 ProofBatch0009 ProofBatch0030 ProofBatch0052 ProofBatch0069 ProofBatch0070 ProofBatch0049 ProofBatch0037 ProofBatch0050 ProofBatch0027 ProofBatch0041 ProofBatch0060 ProofBatch0080 ProofBatch0087 ProofBatch0086 ProofBatch0085 ProofBatch0092 ProofBatch0078 ProofBatch0090.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz2400.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qzd6b Qz2333 Qz23ff Qz3 Qz1 Qz436 Qz22 Qz186f Qz183 Qz17 Qz946 Qz2ff Qz60f Qz7e Qz51 Qzefa Qz1a5a Qz2041 Qz1a3 Qz1183 Qz67b Qz1181 Qz9fd Qz1d Qz162 Qze1d.
Open Scope N_scope.

Local Abbreviation optional := (function_body guestFn_get_account_optional).


Lemma resident_from_slot {F}(s:state 64 F)base off bytes key hp row:
table_resident_key_at s base off bytes key ->heap_ptr_at s hp ->leaf_table_slot s base off(table_address row) ->
truncate_row s hp row ->table_bytes row=bytes ->resident_read_key hp row key.
Proof.
intros(h & other & H & A & T & _ & Q) P B R _.
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
assert(Same:row=other)by(apply(reusable_address_unique s hp hp row other(proj1 R)(proj1 T));pose proof(proj2 A);pose proof(proj2 B);congruence).
now subst row.
Qed.

Theorem resident_indexed_optional input ctxt initial k s t ret lower
bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start optional s ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
R s ->w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")addr ->
table_resident_key_at s tx 8 20 addr ->table_resident_key_at s bs 72 20 addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
R t /\forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
set(P:=fun x=>R x /\forall a,contained_word msg 176 a ->memory x a=memory s a).
assert(Step:forall x y,P x ->R y ->
(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory y a=memory x a) ->P y).
{ intros x y (Ready & Old) New Keep;split;[exact New|].
intros a Cell;rewrite <-Old by exact Cell.
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & _).
apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold contained_word in *;lia]. }
refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first optional s Ms P
_ _ _ _ s t addr ret (reached_root _ _)(proj1 Live) TxKey BlockKey Key Run (conj Live(fun _ _=>eq_refl)))).
- intros x y _ Eq (L & Start);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Eq)(f_equal memaddrs Eq)(f_equal be Eq)L).
+ intros a In;rewrite(f_equal memory Eq:memory y=memory x);now apply Start.
- intros x y key _ _ M Q A Mark I.
destruct(resident_transaction_mark_frame x y bs pl rows n bo arr tx log builder msg fence first key
M (proj1 I) A (fun hp row=>resident_from_slot x tx 8 20 key hp row Q) Mark)as(New & Frame).
exact(Step x y I New Frame).
- intros x y key val _ _ M Q A Mark I.
destruct(resident_block_mark_frame x y bs pl rows n bo arr tx log builder msg fence first key val
M (proj1 I) A (fun hp row=>resident_from_slot x bs 72 20 key hp row Q) Mark)as(New & Frame).
exact(Step x y I New Frame).
- intros u v value Witness _ Read (Ready & Old).
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other & nib & B & Nib & Before).
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & First & Block & _).
rewrite Block in B;injection B as <-.
destruct(returning_witness_keeps_indexed_tables_and_message input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first
nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read)as(New & Keep).
split;[exact(proj1 New)|split;[exact New|intros a In;rewrite Keep by exact In;now apply Old]].
Qed.
End Qz2400.

Module Qz2401.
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
Import Qz1cb5 Qz22b1 Qz2400 Qz2222 Qz1a59 Qz233a Qz3 Qz1 Qz436 Qz1176 Qz946 Qz60f Qz7e Qz51 Qz1a3 Qz5 Qz67b Qz1181 Qz1d Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_account input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call boot getter s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
Tables s ->has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\preserves_reservations s t bs tx msg fence first /\
forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u /\preserves_reservations s u bs tx msg fence first /\
forall a,contained_word msg 176 a ->memory u a=memory s a).
refine(returning_account_frame_k input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I(conj(fun _ V=>V)(fun _ _=>eq_refl))) _ _ _ _ Call).
- intros u w Frame (L & Own & Msg).
split;[exact(indexed_transfer_tables_same_data u w bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
split;[intros X H;exact(preserve_reservations_frame u w _ _ _ _ _ Frame X(Own X H))|].
intros q In;rewrite(f_equal memory Frame:memory w=memory u);exact(Msg q In).
- intros u (((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next ((Live & Indexes & Ord & Links) & Own & Msg) F.
split;[exact(indexed_table_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)|].
split;[intros X H;exact(proj1(relocation_heap u w bs tx msg fence first hp next F X(Own X H)))|].
intros a In;rewrite <-Msg by exact In.
destruct Live as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Fits & Top & _).
destruct F as[Before _ _ _ _ _ _ _ Keep].
unfold heap_ptr_at in Ptr,Before;rewrite Before in Ptr;injection Ptr as <-.
apply Keep;unfold contained_word in In;lia.
- intros en last rv At Fr Ad (L & Own & Msg) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(created_key_reads en bs tx msg fence first ca (created_key_keep s en _ _ _ _ _ _ Own Key)
(proj1(proj2 L)))as(Tx & Bl).
destruct(resident_indexed_optional input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia) L Floor (Ad ca Addr) Tx Bl Opt)as(New & Words).
split;[exact New|split].
+ intros X H;exact(resident_reservations input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor ca Tx Bl (Ad ca Addr)(proj1 L) X(Own X H)).
+ intros a In;rewrite Words by exact In;exact(Msg a In).
Qed.
End Qz2401.

Module Qz2402.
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
Import Qz1cb5 Qz2f9 Qz2337 Qz3 Qz1 Qz946 Qz195 Qz60f Qz19d Qzeb5 Qz7e Qzf17 Qza12 Qz2041 Qz1a3 Qzd6c Qz5 Qzae9 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem creation_account_high input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall key,table_resident_key_at s tx 8 20 key ->has_word s(strlit "addr")key ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Cs.
destruct(reached_optional_return_high input ctxt s0 k s t ret D Root Run)as(args & ls & result & z & A & L & Get & HighK).
pose proof Run as Run1;rewrite get_account_shape in Run1.
assert(R0:reached(function_body guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If empty_sender_test empty_sender_call panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-get_account_shape;exact(reached_root _ _)).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs & b & ls1 & rt & v & mid & last & A1 & L1 & Visit & Get1 & _ & _ & _).
rewrite A in A1;injection A1 as <-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0 & -> & Lm & _).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(table_resident_key_frame s en tx 8 20 key eq_refl Kp)as Phase.
assert(Key:has_word en(strlit "addr")key)by(unfold has_word,en;cbn[set_locals locals];exact Lm).
assert(Ren:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(resident_high input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.
End Qz2402.

Module Qz2403.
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
Import Qz22b1 Qz2401 Qz2222 Qz1a59 Qz3 Qz1 Qz436 Qz1176 Qz17 Qz946 Qz1c87 Qz60f Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz67b Qz1181 Qz1d Qz162.
Import Qz2402 Qz2345 Qz23f2 Qz1cb4 Qz2ff Qz1cb1 Qzde9 Qz16f4.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Theorem creation_commit_entry input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call boot nonce s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last v,reached nonce s commit u /\has_word u(strlit "addr")ca /\
Tables u /\created_key u bs tx msg fence first ca /\preserves_reservations s u bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory u a=memory s a) /\
(forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k) /\
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory u a=memory s a) /\
evaluate(commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D boot Tables Site U P M I Addr Key Floor Call Time.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\preserves_reservations s z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory s a) /\
forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory s a).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(preserve_reservations_frame s g bs tx msg fence first E)as Pass.
pose proof(created_key_keep s g _ _ _ _ _ _ Pass Key)as K.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P L Arg K Floor Get ltac:(lia))as(New & Keep & Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|split]].
- intros a In;rewrite Words by exact In;now rewrite(f_equal memory E:memory g=memory s).
- intros sp Sp.
assert(G:FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp))by(now rewrite(f_equal globals E:globals g=globals s)).
pose proof(path_mapped _ _ _ _ M At)as Mg.
split.
+ intros key In;rewrite <-(f_equal globals E:globals g=globals s).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply(get_account_frame_keys g z _ (proj1 Mg)Get);auto].
rewrite G;exact(get_account_returns_scratch g z sp val Mg G Get).
+ intros a H Fit;rewrite <-(f_equal memory E:memory g=memory s).
exact(creation_account_high input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first
D Root (proj1 L) ca (proj1(created_key_reads g bs tx msg fence first ca K (proj1(proj2 L))))
Arg G Fit H U P Get ltac:(lia)). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own & Msg & Scratch).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:preserves_reservations s u bs tx msg fence first)by
(intros X H;exact(proj1(relocation_heap z u bs tx msg fence first hp top Frame X(Own X H)))).
exists u,last,v.
refine(conj At(conj A(conj New(conj (created_key_keep s u _ _ _ _ _ _ Pass Key)
(conj Pass(conj _(conj _(conj Body End)))))))).
- intros a In;rewrite <-Msg by exact In.
destruct Live as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Fits & Top & _).
pose proof(heap_fold z hp h (fresh_old _ _ _ _ Fresh) Ptr)as Eq;subst h.
apply(table_older_words _ _ _ _ Frame);unfold contained_word in In;lia.
- intros sp Sp;destruct(Scratch sp Sp)as(Names & High);split.
+ intros key In;rewrite <-Names by exact In;apply(fresh_globals _ _ _ _ Fresh).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+ intros a H Fit;rewrite(fresh_high _ _ _ _ Fresh a H);exact(High a H Fit).
Qed.
End Qz2403.

Module Qz2404.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2276 Qz22b1 Qz1f41 Qz2272 Qzd59 Qzd62 Qz3 Qz2f5 Qz1bf Qz46b Qz1702 Qz1baa Qzd57 Qz99b Qz17 Qzdfe Qz19d Qz7e Qz50 Qz1eb4 Qz1a3 Qz5 Qz67b Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import SourceSemantics Parameters.

Lemma dispatch_journal input ctxt s0 k d p u key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d p u ->fixed_journal_global key ->
FLOOKUP(globals u)key=FLOOKUP(globals d)key.
Proof.
intros D start Site Later (Stable & Checks).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
rewrite(proj2(reached_keeps_key _ _ Checks _ _ _ _ Cs Stable Full)).
symmetry;exact(proj2(reached_keeps_key _ _ Checks _ _ _ _ Cs Stable From)).
Qed.

Theorem creation_destroy input ctxt s0 k d s en t bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_destroy_storage)en ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped en ->indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
evaluate(function_body guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\
created_key t bs tx msg fence first ca /\transfer_step en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros D start builder Site Path Eq (ws & item & L & _ & _ & _ & _ & _ & _ & Seed)
M (R & Ix & Order & Links) Key SK Before After Run.
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj1 journal_globals_fixed)) in J.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj2 journal_globals_fixed)) in Cap.
pose proof(covered_destroy_storage en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(returning_indexed_storage_clear_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as(T & I & F & A & High & Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(created_key_keep en t bs tx msg fence first ca (fun owns H=>proj1(proj2 Step owns H)) Key).
Qed.
End Qz2404.

Module Qz2405.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23f7 Qz2b9 Qz3 Qz1 Qz90 Qz353 Qz7e Qz50 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.



Import Qz235d Qz1c39 Qz1cad.

Definition creation_exit (t:S) r (stop:S) (o:option(result 64)):Prop:=
forall (fin:S) (child:option(result 64)),state_frame stop=state_frame fin ->
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists v,child=Some(panSem.Return v)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\child=o) ->
state_frame t=state_frame fin /\
((exists v w,child=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,child=Some(Exception(strlit "EvmErr")ex) /\r=child).

Lemma started_exit (s t:S) r:
has_word s(strlit "started")(n2w 1) ->evaluate(Qz1c39.after_started,s)=(r,t) ->
state_frame t=state_frame s /\exists v,r=Some(panSem.Return v).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[Qz1c39.after_started evaluate_body]in E.
rewrite ?fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold has_word in H;rewrite H in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as <- <-;split;[reflexivity|eexists;reflexivity].
Qed.

Lemma creation_exit_run (t u en mid stop:S) r o:
creation_outcome u en mid t r ->evaluate(gc_body,en)=(o,mid) ->
state_frame mid=state_frame stop ->creation_exit t r stop o.
Proof.
intros Outcome Run Eq fin child End Flow.
destruct Outcome as[(ex & R & G & F)|(v & w & G & Tail & F)];rewrite Run in G;injection G as E.
- rewrite R in E;subst o;split;[exact(eq_trans F(eq_trans Eq End))|].
destruct Flow as[(Bad & _)|(x & X & C)];[discriminate|right;exists x;now rewrite C,R].
- subst o;destruct Flow as[(A & x & X)|(ex & Bad & _)];[|discriminate].
injection A as ->.
destruct(started_exit (set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)mid)) _ _ ltac:(unfold has_word,set_var;cbn;try rewrite FLOOKUP_UPDATE;reflexivity) Tail)
as(H & y & Y).
split;[refine(eq_trans F(eq_trans H _));exact(eq_trans Eq End)|left;exists x,y;auto].
Qed.
End Qz2405.

Module Qz2406.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz239f Qz2388 Qz225a Qz1a59 Qz2397 Qz23c6 Qz2387 Qzdb Qz46 Qze5 Qz5.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.


Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma saves_nonce (s pre u a:S) ev rec tail:
frame_record ev ->w2n rec+104<=w2n ev ->log_between pre ev rec ->
upper_switch s pre ev rec ->
(forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell s msg i) ->
saves_on_push bs tx msg fence first ev rec tail s ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w u ->
(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory pre q) ->
(forall i,i=168 \/i=176 \/i=88 ->gas_cell u ev i=gas_cell pre ev i) ->
(forall q,w2n rec<=w2n q ->memory a q=memory u q) ->
switch_heap u a bs tx msg fence first ->
saves_on_push bs tx msg fence first ev rec tail a.
Proof.
intros Fr Gap Between Up Handles Save
((_ & (_ & ap & bp & Lp) & _ & _ & _) & _)
(((Reg & _ & _ & Field) & (_ & au & bu & Lu) & _ & Msg & High) & _)
Band Slots After (Keep & Words & _).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Ev:forall i,i<=176 ->gas_cell a ev i=gas_cell u ev i).
{ intros i I;apply After;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(saves_prefix bs tx msg fence first ev rec tail s a Save _
(preserve_reservations_trans _ _ _ _ _ _ _ _ (regions_to_reserved _ _ _ _ _ _ _ Reg) Keep) _).
- destruct Up as(_ & Records & Logs & Old).
split;[intros q B;exact(eq_trans(After q ltac:(lia))(High q B))|].
assert(Inside:forall q,w2n rec<=w2n q<w2n ev ->memory a q=memory pre q).
{ intros q I;exact(eq_trans(After q (proj1 I))(Band q I)). }
split.
+ intros i I;refine(eq_trans _ (Records i I));apply Inside.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
+ split.
* intros l L i I;refine(eq_trans _ (Logs l L i I)).
destruct(Between l (eq_trans(Old 88 (or_introl eq_refl)) L))as(B & T).
apply Inside;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
* intros i I;rewrite Ev by(cbn in I;lia).
destruct I as[<-|[<-|I]].
-- rewrite Slots by lia;apply Old;now left.
-- exact Field.
-- rewrite Slots by(cbn in I;lia);apply Old;right;right;exact I.
- intros i I;refine(eq_trans(Words i I)_).
destruct I as[<-|I];[exact Msg|].
refine(eq_trans(saved_handles pre u ev msg (proj2(proj2 Lp)) (proj2(proj2 Lu))
(fun j J=>Slots j ltac:(lia)) i ltac:(cbn in I;lia)) (Handles i(or_intror I))).
Qed.
End Setup.
End Qz2406.

Module Qz2407.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23f6 Qz235d Qz22b1 Qz23ef Qz225a Qzd62 Qz1 Qz13ce Qze5 Qz1ebf Qz7e Qz2041 Qz1a3 Qz5 Qz1181.
Import Qz2405.
Import Qz2315 Qz2388 Qzdb Qz13cd Qz46 Qz2e3 Qzd8a Qz13a3 Qz2db.
Import Qz239f Qz1a59.
Import Qz23c6 Qz2406.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).



Definition creation_parent (a:S) ev rec:Prop:=
(forall y,executing_stack_state y ev rec ->
(forall q,w2n rec<=w2n q ->memory y q=memory a q) ->
switch_heap a y bs tx msg fence first ->launcher_state bs tx msg fence first y) /\
launcher_state bs tx msg fence first a /\log_between a ev rec /\
gas_cell a ev 216=panSem.Word(n2w 0) /\
exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
saves_on_push bs tx msg fence first ev rec tail a.

(* The address is neither a block input nor a scratch pointer. In the
   child it must be handled using the reservation that survives commit. *)
Theorem address_after_nonce h t second r:
after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after stop o ev rec ca sender,creation_exit t r stop o /\
reached(creation_body second)h (nonce_tail false)after /\
evaluate(nonce_tail false,after)=(o,stop) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
has_word after(strlit "sender_address")sender /\separated_block_account_key bs sender /\
has_word after(strlit "contract_address")ca /\created_key after bs tx msg fence first ca /\
~separated_block_account_key bs ca /\
(table_resident_key_at after tx 8 20 ca /\table_resident_key_at after bs 72 20 ca) /\
creation_parent after ev rec.
Proof.
intros(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
_ & _ & _ & _ & At & Out & Setup & Generic & Flow & _ & Fr & Gap & Pre & _ & _ & _ & Post & _ & Back & (LivePost & Rec & _ & _ & Log & Zero) &
prior & ca & _ & LiveP & Hp & Al & _ & _ & _ & _ & _ & _ &
entry & after & stop & sender & LiveU & Record & Fields & R & Tables & Stack & High & Heap & CA & Sender & Key & Next & Run & Final).
pose proof LiveP as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(creation_exit_run _ _ _ _ _ _ _ Out Generic (eq_trans Back Final))|].
split;[exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
split;[exact(created_key_in_heap after bs tx msg fence first ca Owner)|].
split;[exact(created_key_reads after bs tx msg fence first ca Owner (proj1(proj2 Tables)))|].
destruct Setup as(p & c & _ & _ & _ & Old & _ & _ & _ & _ & _ & Between &
(tail & root & stack & (_ & _ & Chain) & Nest & hp & _ & _ & _ & _ & _ & Up & Handles & Save) & LivePre & _ & _ & Commit & _).
pose proof(proj1 Pre)as(E & C & _);pose proof(proj1 Old)as(E' & C' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite C in C';injection C' as <-.
assert(Band:forall q,w2n rec<=w2n q<w2n ev ->memory entry q=memory pre q).
{ intros i I;exact(eq_trans(Record i I)(Rec i I)). }
assert(Keep:forall i,i<=96 ->gas_cell entry rec i=gas_cell pre rec i).
{ intros i I;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
assert(Resume:=Commit entry).
assert(Fixed:forall i,i=168 \/i=176 ->gas_cell entry ev i=gas_cell pre ev i).
{ intros i I;exact(eq_trans(Fields i(or_introl I))(Log i(or_introl I))). }
split.
{ intros y Sy Hy (Ky & My & Links).
destruct Heap as(Ka & Ma & _).
refine(Resume y LiveU Keep Fixed Sy (fun q B=>eq_trans(Hy q B)(High q B)) _).
exact(conj (preserve_reservations_trans _ _ _ _ _ _ _ _ Ka Ky)
(conj (fun i I=>eq_trans(My i I)(Ma i I)) Links)). }
split.
- exact(Resume after LiveU Keep Fixed Stack High Heap).
- assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+ intros l L;rewrite Hi,Fields,(Log 88 (or_intror eq_refl)) in L by lia;exact(Between l L).
+ split;[rewrite Hi,Fields by lia;exact Zero|].
exists tail,root,stack;split.
2:{ split;[exact Nest|].
refine(saves_nonce bs pl rows n bo arr tx log buf address msg fence first lo
s pre entry after ev rec tail Fr Gap Between Up Handles Save LivePre LiveU Band _ High Heap).
intros i I;exact(eq_trans(Fields i ltac:(lia))(Log i ltac:(lia))). }
pose proof(proj1 Stack)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(transport_spill_links pre after ev rec _ _ Chain (proj1(nested_link_cells _ _ _ _ _ Nest)) _).
intros q ([(i & Small & ->)|Above] & _).
* rewrite High;[apply Keep;lia|rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia].
* rewrite High by lia.
destruct LivePre as((_ & _ & _ & _ & Hpre) & _).
destruct LiveU as((_ & _ & _ & _ & Hu) & _).
exact(eq_trans(Hu q Above)(eq_sym(Hpre q Above))).
Qed.
End Loss.
End Qz2407.

Module Qz2408.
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
Import Qz21bb Qz23f7 Qzdf4 Qzdf2 Qzdf0 Qzdb Qz3 Qz1 Qz17 Qz63 Qz90 Qz7e Qz50 Qz5 Qzdf1.
Open Scope N_scope.


Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Lemma creation_formals (x:S) vs ls rt sender ca:
extra.OPT_MMAP(eval x)creation_actuals=Some vs ->
lookup_code guest_table(strlit "child_message")vs=Some(function_body guestFn_child_message,(ls,rt)) ->
has_word x(strlit "sender_address")sender ->has_word x(strlit "contract_address")ca ->
has_word(set_locals ls(dec_clock x))(strlit "caller")sender /\
has_word(set_locals ls(dec_clock x))(strlit "current_target")ca.
Proof.
intros Args Look Caller To.
cbn [creation_actuals extra.OPT_MMAP eval]in Args.
rewrite Caller,To in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
split;reflexivity.
Qed.

Theorem creation_message_run (x z:S) ev sp fp ca sender r:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->
has_word x(strlit "contract_address")ca ->has_word x(strlit "sender_address")sender ->
has_word x(strlit "child_mark")sp ->has_word x(strlit "child_mem_mark")fp ->
create_flow r ->evaluate(creation_message,x)=(r,z) ->
exists m site last,reached creation_message x creation_begin site /\
has_word site(strlit "cm")m /\has_word site(strlit "contract_address")ca /\
has_word site(strlit "child_mark")sp /\has_word site(strlit "child_mem_mark")fp /\
memaddrs x m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals site=globals x |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 16=panSem.Word sender /\gas_cell site m 32=panSem.Word ca /\
gas_cell site m 152=gas_cell x ev 168 /\gas_cell site m 160=gas_cell x ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory x a) /\
evaluate(creation_begin,site)=(r,last) /\state_frame z=state_frame last.
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark Flow Run.
destruct(quiet_binding_run x z _ _ (strlit "child_message") creation_actuals creation_begin r (proj1 M)
ltac:(vm_compute;reflexivity) Flow Run)as(b & ls & rt & t & val & last & Entry & Body & Shape & Ty & Tail & End).
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(child_entry_arguments(dec_clock x) vs b ls rt Fn)as(-> & gas & bank & Typed).
destruct(creation_formals x vs ls rt sender ca Args Fn Sender Ca)as(Caller & To).
set(en:=set_locals ls(dec_clock x))in *.
destruct(child_message_inherits_access en t ev fp sp gas bank val (proj1 M) E Sp Fp Ord Parent Roof Typed Body)
as(m & -> & Valid & Low & High & A & B).
destruct(constructed_child_addresses en t fp sp gas bank sender ca (ValWord m)
(proj1 M) Sp Fp Ord Typed Caller To Body)as(m' & [= <-] & From & Dest).
destruct(child_message_globals en t fp sp (ValWord m) (proj1 M) Sp Fp Ord Body)as(m' & [= <-] & _ & _ & Globals).
destruct(constructed_child_message_footprint en t fp sp gas bank (ValWord m)
(proj1 M) Sp Fp Ord Typed Body)as(region & Above & Limit & Outside).
exists m,(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)),last.
split;[exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Body Shape Ty))|].
split;[|split;[|split;[|split]]].
1-4:unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B(conj _(conj Tail End)))))))))).
intros a H;apply Outside;unfold outside_allocation;lia.
Qed.
End Qz2408.

Module Qz2409.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23f6 Qz235d Qz22b1 Qz23ef Qz225a Qzd62 Qz1 Qz13ce Qze5 Qz1ebf Qz7e Qz2041 Qz1a3 Qz5 Qz1181.
Import Qz1c8 Qz2407 Qz23f7 Qz2408 Qz1a59 Qz1a51 Qz1957 Qzdf8 Qz17 Qz50 Qzdb Qz46 Qz3 Qz2ff.
Import Qz2405.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Theorem begin_from_loss h t second r:
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m site last o,creation_exit t r last o /\
reached(creation_body second)h (nonce_tail false)after /\
reached(nonce_tail false)after creation_begin site /\
create_flow o /\evaluate(creation_begin,site)=(o,last) /\
has_word site(strlit "cm")m /\has_word site(strlit "contract_address")ca /\
has_word site(strlit "child_mark")sp /\has_word site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals site=globals after |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 16=panSem.Word sender /\gas_cell site m 32=panSem.Word ca /\
gas_cell site m 152=gas_cell after ev 168 /\gas_cell site m 160=gas_cell after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
separated_block_account_key bs sender /\created_key site bs tx msg fence first ca /\
~separated_block_account_key bs ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
creation_parent bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(address_after_nonce s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Loss)
as(a & stop & o & ev & rec & ca & sender & Return & Path & Run & Flow & Fr & Gap & Stack & Tables & Sender & Key & Ca & New & NotLow & _ & Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
destruct(creation_marks a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(creation_message_run x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)
ltac:(rewrite G;exact Sp) ltac:(rewrite G;exact Fp) Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold gas_cell in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ (conj NotLow (conj Sp (conj Fp Family)))))))))).
refine(created_key_keep a site bs tx msg fence first ca _ New).
intros owns R.
refine(runtime_tables_heap_frame a site bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Loss.
End Qz2409.

Module Qz240a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23f7 Qz2b9 Qz3 Qz1 Qz90 Qz353 Qz7e Qz50 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Definition create_args:list(exp 64):=[
Var Local(strlit "cm");panLang.Const(n2w 2);Var Local(strlit "child_mark");
Var Local(strlit "child_mem_mark");Var Local(strlit "new_account_charged");panLang.Const(n2w 0);
panLang.Const(n2w 0);Var Local(strlit "contract_address")].
Local Example create_call:creation_begin=
Seq(panLang.Call(Some(None,None))(strlit "start_child")create_args)(panLang.Return(panLang.Const(n2w 1))).
Proof. reflexivity. Qed.

Theorem creation_kind (s t:S) m sp fp ca r:
code s=guest_table ->has_word s(strlit "cm")m ->has_word s(strlit "child_mark")sp ->
has_word s(strlit "child_mem_mark")fp ->has_word s(strlit "contract_address")ca ->
create_flow r ->evaluate(creation_begin,s)=(r,t) ->
exists en fin o,reached creation_begin s(function_body guestFn_start_child)en /\
state_frame en=state_frame s /\has_word en(strlit "cm")m /\has_word en(strlit "kind")(n2w 2) /\
has_word en(strlit "child_mark")sp /\has_word en(strlit "child_mem_mark")fp /\
has_word en(strlit "out_start")(n2w 0) /\has_word en(strlit "out_size")(n2w 0) /\
has_word en(strlit "contract_address")ca /\scalar_locals en resume_args /\
evaluate(function_body guestFn_start_child,en)=(o,fin) /\state_frame t=state_frame fin /\
((r=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,o=Some(panSem.Return rv)) \/
exists ex,r=Some(Exception(strlit "EvmErr")ex) /\o=r).
Proof.
intros C Cm Sp Fp Ca Flow E.
rewrite create_call in E|-*.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in E.
cbn[evaluate_body]in E.
assert(Good:forall e,r=Some e ->(exists v,e=panSem.Return v) \/exists ex,e=Exception(strlit "EvmErr")ex).
{ intros e Eq;destruct Flow as[(v & H)|(ex & H)];rewrite Eq in H;injection H as ->;eauto. }
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as H _;destruct(Good _ (eq_sym H))as[[? Bad]|[? Bad]];discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|injection E as H _;destruct(Good _ (eq_sym H))as[[? Bad]|[? Bad]];discriminate].
destruct(clock s=?0)eqn:Tick;[injection E as H _;destruct(Good _ (eq_sym H))as[[? Bad]|[? Bad]];discriminate|].
apply N.eqb_neq in Tick.
assert(Entry:Qz7e.entry_call s(strlit "start_child")create_args p ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[o z]eqn:Body.
pose proof(start_scalar_inputs s vs p ls rt C L)as Keys.
cbn[create_args extra.OPT_MMAP eval]in A;rewrite Cm,Sp,Fp,Ca in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))eqn:Charged in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C,start_decl in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
eexists;exists z,o;split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)]. }
do 8 (split;[reflexivity|]).
split;[exact Keys|split;[exact Body|]].
destruct Flow as[(value & ->)|(ex & ->)].
- destruct o as[res|];[destruct res|];try discriminate E.
destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as <- <-;split;[reflexivity|left;split;[reflexivity|eauto]].
- destruct o as[res|];[destruct res|];try discriminate E.
+ destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;discriminate E.
+ injection E as -> -> <-;split;[reflexivity|right;exists ex;auto].
Qed.
End Qz240a.

Module Qz240b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23f6 Qz235d Qz22b1 Qz23ef Qz225a Qzd62 Qz1 Qz13ce Qze5 Qz1ebf Qz7e Qz2041 Qz1a3 Qz5 Qz1181.
Import Qz1c8 Qz2407 Qz23f7 Qz2408 Qz1a59 Qz1a51 Qz1957 Qzdf8 Qz17 Qz50 Qzdb Qz46 Qz3 Qz2ff.
Import Qz2409 Qz240a Qz353 Qz2b9 Qzf5b.
Import Qz2405.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).





Theorem kind_from_loss h t second r:
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m en fin o,
state_frame t=state_frame fin /\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h (nonce_tail false)after /\
reached(nonce_tail false)after (function_body guestFn_start_child)en /\
create_flow o /\evaluate(function_body guestFn_start_child,en)=(o,fin) /\
has_word en(strlit "cm")m /\has_word en(strlit "kind")(n2w 2) /\
has_word en(strlit "contract_address")ca /\has_word en(strlit "child_mark")sp /\
has_word en(strlit "child_mem_mark")fp /\has_word en(strlit "out_start")(n2w 0) /\
has_word en(strlit "out_size")(n2w 0) /\scalar_locals en resume_args /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals after |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell en m 16=panSem.Word sender /\gas_cell en m 32=panSem.Word ca /\
gas_cell en m 152=gas_cell after ev 168 /\gas_cell en m 160=gas_cell after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
separated_block_account_key bs sender /\created_key en bs tx msg fence first ca /\
~separated_block_account_key bs ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
creation_parent bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(begin_from_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)
as(a & ev & rec & ca & sender & sp & fp & m & site & last & v & Return & Path & Next & Flow & Tail &
Cm & Ca & Ms & Fs & Low & Bound & Room & Parent & G & From & To & A & B & Outside & Fr & Gap &
Stack & Tables & Key & New & Bad & Ptr).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Path) Next)as Msite.
destruct(creation_kind site last m sp fp ca v (proj1 Msite) Cm Ms Fs Ca Flow Tail)
as(en & fin & o & At & Eq & Msg & Kind & Mark & Mem & Start & Size & Contract & Scalar & Run & End & Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back & Exit).
split;[exact Back|split;[exact Exit|]].
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_ & V)|(ex & -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal (@memory 64 _) Eq:memory en=memory site)as W.
unfold gas_cell;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ (conj Bad Ptr))))))).
exact(created_key_keep site en bs tx msg fence first ca (preserve_reservations_frame site en _ _ _ _ _ Eq) New).
Qed.
End Loss.
End Qz240b.

Module Qz240c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd6b Qz6b5 Qz11f5 Qzdf8 Qz1174 Qz7e Qzdea Qz5 Qz1181 Qze5f Qz6b0 Qz162 Qz1175 Qz1c8 Qz889.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Parameters.
Import ListNotations.

Lemma creation_tables {F}(x t:state 64 F) root site bs pl rows n bo arr tx log builder msg fence first (m fp sp:word 64):
reached root x site t ->
indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first ->
globals t=globals x |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory t a=memory x a) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Path (R & Ix & Order & Links) Gl Low Outside.
pose proof(reached_domain _ _ _ _ Path)as Dom.
pose proof(Qzdf8.reached_byte_order _ _ _ _ Path)as Byte.
assert(Keys:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k K;rewrite Gl,FLOOKUP_UPDATE;destruct K as[<-|[<-|[<-|[]]]];reflexivity. }
pose proof R as(hp & _ & _ & _ & H & Al & Hi & BT & _).
assert(P:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact H).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory x a).
{ intros;apply Outside;left;change(w2n hp<=scratchStart)in Hi;lia. }
split.
- apply(runtime_message_frame x t bs pl rows n bo arr tx log builder msg fence first hp hp R H P Al (conj(N.le_refl _)Hi));try assumption;apply Keys;cbn;auto.
- split.
+ destruct Ix as((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb).
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(bounded_message_index_field x t bs pl rows n bo arr tx log builder msg fence first hp hp false (Build_record_table 8 20 24 32) a R H (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra (N.le_refl _) Dom Byte (fun a L _=>Keep a L))as(As & Ar).
destruct(bounded_message_index_field x t bs pl rows n bo arr tx log builder msg fence first hp hp true _ b R H Bin ltac:(change(72+8<=80);lia) Sb Rb (N.le_refl _) Dom Byte (fun a L _=>Keep a L))as(Bs & Br).
split;[exists hp,a;exact(conj P(conj As(conj Ar Wa)))|exists hp,b;exact(conj P(conj Bs(conj Br Wb)))].
+ assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields x t bs pl rows n bo arr tx log builder msg fence first
hp hp bs 80 R H P (N.le_refl _) Own BT Dom Byte (fun a Lo _=>Keep a Lo))as(Cells & Transfer).
split.
* apply(transaction_field_floor_frame x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
* intros spec Member;exact(Transfer spec Member (Links spec Member)).
Qed.
End Qz240c.

Module Qz240d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.


Import Qz1e9e Qz1ea1 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz47f Qz487 Qz2bc Qz485 Qz120d Qzdb Qzd9 Qze5 Qzd8a Qz31f Qzedb Qzed7 Qz17 Qzef9 Qz2b2 Qz162 Qz5 Qz3 Qz7e Qz324 Qz1 Qz2ff Qz1a3 Qz29f Qz843 Qz1197 Qz50 Qz51 Qz942 Qz2f5 Qz8c Qz123d.
Import Qz96 Qz52 Qz72.
Import Qz1e9f Qz201d Qz1c51.

Import Qz2033 Qzfc5 Qzfd1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* push_site also keeping the parent's capacity cell +232. *)
Theorem message_push_cap {F}(e u:state 64 F) q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
gas_cell e parent 144=panSem.Word rd ->gas_cell e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16 /\gas_cell u parent 232=gas_cell e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(finish_push_message e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':placed_stack ds parent)
by(apply(placed_stack_frame e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:gas_cell ds parent 144=panSem.Word rd)by(unfold gas_cell;rewrite Mem;exact R144).
assert(R216d:gas_cell ds parent 216=panSem.Word cp)by(unfold gas_cell;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(failed_push_entry_gen ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea) Acc Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evds)|split;unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa & hp' & Hp' & Hpl').
destruct(returned_push_entry_gen ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evds)|split;unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Mem;reflexivity]].
Qed.

Theorem creation_push_cap {F}(e u:state 64 F) q args(rec parent prev ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->state_frame sn=state_frame e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell e parent 16 /\gas_cell mid parent 232=gas_cell e parent 232) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16 /\gas_cell u parent 232=gas_cell e parent 232.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(finish_push_creation e u q args Site Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid & Room & (hp & Hp & Hpl) & Hmid & Hcap).
set(x:=set_var(strlit "empty")v ds)in *.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:active_child x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:placed_stack x parent)
by(apply(placed_stack_frame mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:return_room x parent prev)by exact(room_memory mid x parent prev Memx Room).
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(creation_empty_kept sn mid None Csn F4);change(FLOOKUP(globals(state_frame sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:heap_ptr_at x hp)by(unfold heap_ptr_at;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & y & cargs & body & ls & rt & val & z & Ea & Ey & En & Run & ->)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(failed_push_entry_room x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea) Acc Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evx)|split;unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Memx;exact Hcap]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys incorporate_success_call _ _ _(proj1 Mx) ltac:(cbn;tauto) Ea)as Ka.
pose proof(mapped_preserved _ _ _ _ Ea Mx)as Ma.
destruct(creation_retdata_words a y parent ew(proj1 Ma)(kept_active _ _ _ Ka Evx) Fr(kept_empty _ _ _ Ka Empx) Ey)as(Wy & Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(address_call_data y z cargs body ls rt val Cy En Run)as(Mz & Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:parent_words x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(words_trans _ _ _ _(words_of_fields _ _ _ Pa) Wy a0 H0). }
assert(K:keys_kept x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(keys_trans _ _ _ Ka Ky k I). }
split;[exact(kept_active _ _ _ K Evx)|split;unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Memx;exact Hcap]].
Qed.

Theorem push_site2 {F}(e u:state 64 F) q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
gas_cell e parent 144=panSem.Word rd ->gas_cell e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->state_frame sn=state_frame e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell e parent 16 /\gas_cell mid parent 232=gas_cell e parent 232) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16 /\gas_cell u parent 232=gas_cell e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(message_push_cap e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)
as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;
exact(creation_push_cap e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Qz240d.

Module Qz240e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import Qz2f9 Qzd8a Qz7e Qz19d Qz5 Qz3 Qz1958 Qz1957 Qze5 Qz46 Qz2bf Qz17 ProtectedGlobal Qz2f5 Qz944 Qz945 Qz12c7 Qz464 Qz51 Qz12dd Qz65a Qz659 Qz1242 Qz13ac Qzee1 Qz16b2 Qz942 Qz352 Qz100d Qz31f Qz1a3 Qz461 Qz2b7 Qz123d Qz45b Qzdb Qz347.
Import panSem.
Import Qz1242 Qz1240 Qz93e.
Import Qzdff Qze00 Qz17b8 Qz466 Qz1d.
Import Qz1233 Qz195d Qzdf8.
Import Qz1733 Qz17b7 Qz17ba Qz17bb Qz17b9 Qz1959 Qz191f Qz461 Qz45f Qz45b Qzd8a Qz2b2 Qz1 Qz5 Qz3 Qz19d Qz2ff Qz17 Qz13e8 Qze5f Qzd57 Qz260 Qzdb Qz1bf ProtectedGlobal Qz1958 Qz1957 Qz31f Qzd6b Qzd62 Qz2bf Qzed4 Qzee1 Qz123d Qz2f0 Qz464 Qz162 Qz4b Qz183 Qz50 Qze5.
Import Qz195c Qz196c Qz196b Qz177c Qz39b Qz153 Qzd7e Qzdbc Qz843 Qz195f Qz196d Qz196e Qz1709 Qz1964 Qz7f.
Import Qz29f Qz191 Qz51 Qz1c27 Qz944 Qz2f4 Qz2f5 Qz942 Qz1247 Qz454 Qz12c7 Qz195b Qz7e.
Import Qz100d Qz1c2a Qz1a3 Qz1c28 Qz151 Qz44f Qz3e Qz1c29 Qz16dc.
Import lemmas.
Import Qz3 Qz5 Qz1 Qz90 Qz9df Qzd89 Qze5 Qzd8a Qzd8d Qz251 Qz2a3 Qz1c5 Qz7e Qz50.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9.
Import alignment.
Import alist.
Import Qz1d Qz3 Qz5 Qz17 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz9d3 Qz1c6 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz2f0 Qz1969 Qz2020 Qz195b Qz1959 Qz2bf Qz2b7 Qzed4 Qzee1 Qz123d Qz12c7 Qz17b9 Qz1912 Qz195a Qz1958 Qz1957 Qz2ff Qz31f Qz461 Qz45f Qz1965 Qzdf8.

Import Qz1964 Qz1b3a Qz202a Qz202b Qz1960 Qz1709 Qz945.
Import extra.
Import Qz1b3b Qz1b3f.
Import Qz195e Qzee1 Qz13cd Qz17b9 Qz1233.
Import Qz16b2 Qz13cc Qzee4 Qz2cb.

Import Qz202d Qz1ea0 Qz202c Qz1959 Qz347 Qz1c2b.


Import Qz1e9e Qz1ea1 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz47f Qz487 Qz2bc Qz485 Qz120d Qzdb Qzd9 Qze5 Qzd8a Qz31f Qzedb Qzed7 Qz17 Qzef9 Qz2b2 Qz162 Qz5 Qz3 Qz7e Qz324 Qz1 Qz2ff Qz1a3 Qz29f Qz843 Qz1197 Qz50 Qz51 Qz942 Qz2f5 Qz8c Qz123d Qzfc5.
Import Qz96 Qz52 Qz72.
Import Qz1e9f Qz201d Qz1c51 Qzfd1.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.

Import Qzdd6 Qz93 Qz17e Qz1686 Qz45.

Import Qz400 Qz401 Qz436.
Import Qz16f4.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz3a5 Qz16f2 Qzdfe Qz6b7 Qzd57.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qzf80 Qzf11 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz161f Qz1614.
Import Qz16f0.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz15b9 Qz1604 Qz15c4 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7.
Import Qz1720 Qzdee Qze15 Qzdeb.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1733 Qz17b7 Qz17b6 Qz1735 Qz17ba Qz461.
Import Qz12c7 Qz466 Qzdff Qze00.
Import Qz16db Qzde9.
Import Qzed4 Qzed9 Qzeda Qz4f4.
Import Qz1009.
Import Qzed3 Qz4f8 Qzed7 Qz17bb.
Import Qz4eb.
Import Qz2bf Qz90 Qz9df Qzd89 Qzd8d.


Import Qz4c Qz15f Qz172 Qz2a5 Qz4d.
Import Qz11 Qz11ef Qz95d Qz15e Qz8f Qz16f.
Import Qz11f2 Qz170 Qz1a7 Qz120f Qz485 Qz18a.
Import Qz613 Qz131 Qz29f.
Import Qz1c81.
Import Qz1c7e.
Import Qz1210 Qz1c82 Qz2030 Qz484 Qz1918.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz5f Qz63 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz101c Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1242 Qz124f Qz1243 Qz1244 Qz13a5.
Import Qz16ae Qz16af Qz1245 Qz16a2 Qz16a3 Qz16a4 LinDom LinRel Qz16a7 Qz3ac Qzcb0 Qz16b0.
Import Qz202f Qz16b1.
Import Qz1e9e Qz195c Qz2be Qzd9 Qz100d Qz2019 Qz843 Qzd91 Qz152 Qz487 ProtectedGlobal.
Import Qz39b.
Import Qz201a Qz1217 Qz113c.
Import Qz2033 Qz2034 Qz2035 Qz2036.
Import Qz201e Qz2037 Qz2038 Qz1c2b Qz1c51.
Import Qz2039 Qz203a Qz47e Qz47f.
Import Qz2f9 Qz203b Qz203d Qz2bc Qz1adc Qz1ae6.
Import Qz203e Qz202c Qz202e Qz1ea2.
Import Qzf38 Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2.
Import Qzf44.
Import Qz2f4 Qzf45 Qz34e.
Import Qzf48 Qzefc Qze5e.

Import Qzf4b Qz65a Qz659 Qz5f7.
Import Qz48c Qz1c8.
Import Qz865 Qz869 Qz442 Qz437.



Import Qz203f Qz13c6 Qzdf8 Qz45f Qz1a6d.
Import Qz1e86 Qz162 Qz1e87 Qz1e89 Qz1ecb Qz1e3b Qz2040.
Import Qz13bd Qz2043 Qz4ac Qz9ff.
Import Qz2044 Qz2046 Qz201d Qz2031.
Import Qz13a1 Qzf4c Qz2ff Qz4b Qz1bf Qz46 Qz4d1 Qz516 Qzf43 Qz2c4 Qzf Qz22 Qzf46 Qz13a2 Qz2f5 Qz352 Qzf4e Qz1a3 Qz2a3.
Import Qz13a3 Qz2e3 Qz2dc Qz850 Qz2cd Qz84e Qz2ce Qzd8a Qz2e4.
Import Qz60f.
Import Qzf4d.
Import Qz1.
Import Qz315.
Import Qz3e.
Import Qz316.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51.
Import Qz17 Qz355 Qz449 Qz2b2.

Import Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Import Qz44b.
Import Qz44e Qz450 Qz44f Qz44a.
Import Qzf39 Qz45b Qz44d Qz2f0.
Import Qz1c5 Qz1c6 Qz8c Qzdb Qz1c1 Qz50 Qz7f Qz34d Qz3c Qz60 Qz2df Qz455 Qz451 Qz457 Qz250 Qz2c1 Qz251 Qz7e Qz5 Qz1d Qz45a Qz47c Qz1c2 Qzc Qz10 Qz3 Qz19d.
Import Qzf3a.
Import Qz453 Qz1b Qz4be Qzf47 Qz459 Qz25f Qz44c Qz454 Qz456.
Import ffi.
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Import Qz481.
Import Qz482 Qz484 Qz48c.
Import Qz19d Qz960 Qz487.
Import Qz2047 Qz1a6f Qz961 Qz17 Qze5 Qz2e3 Qz1c8 Qz2cd Qz3e Qz7f Qz4c Qz19 Qzdb Qz485 Qz44f.
Import Qz1247 Qz16f1 Qz34d Qz2048 Qz94b Qz16db Qz7.
Import Qz2049 Qz13c1 Qz2c4 Qz2c1 Qz2031.
Import Qz2033 Qzfc5 Qzfd1.
Import Qz204d Qz240d Qz204a.
Open Scope N_scope.
Local Opaque evaluate.

(* The finish stack-push room from the bundled entry facts and the creation callback keeping +232. *)
Lemma room_from_facts(fin:state 64 HostMemory.HostMemory) child rec parent prev:
finish_entry_facts fin child rec parent prev ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16 /\gas_cell mid parent 232=gas_cell fin parent 232) ->
finish_push_room fin.
Proof.
intros(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38) Cr.
exact(finish_room_from_sites fin parent sp cap H1 H7 H19 H20 H21 H22
(fun q u args L C=>push_site2 fin u q args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L C)).
Qed.
End Qz240e.

Module Qz240f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.


Import Qz1e9e Qz1ea1 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz47f Qz487 Qz2bc Qz485 Qz120d Qzdb Qzd9 Qze5 Qzd8a Qz31f Qzedb Qzed7 Qz17 Qzef9 Qz2b2 Qz162 Qz5 Qz3 Qz7e Qz324 Qz1 Qz2ff Qz1a3 Qz29f Qz843 Qz1197 Qz50 Qz51 Qz942 Qz2f5 Qz8c Qz123d.
Import Qz96 Qz52 Qz72.
Import Qz1e9f Qz201d Qz1c51.

Import Qz2033 Qzfc5 Qzfd1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* push_site also keeping the parent's base +8 and capacity +232. *)
Theorem message_push_cap8 {F}(e u:state 64 F) q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
gas_cell e parent 144=panSem.Word rd ->gas_cell e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16 /\gas_cell u parent 232=gas_cell e parent 232 /\gas_cell u parent 8=gas_cell e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(finish_push_message e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':placed_stack ds parent)
by(apply(placed_stack_frame e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:gas_cell ds parent 144=panSem.Word rd)by(unfold gas_cell;rewrite Mem;exact R144).
assert(R216d:gas_cell ds parent 216=panSem.Word cp)by(unfold gas_cell;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(failed_push_entry_gen ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea) Acc Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evds)|split;[|split];unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold comp_cell;left;reflexivity)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa & hp' & Hp' & Hpl').
destruct(returned_push_entry_gen ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evds)|split;[|split];unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold comp_cell;left;reflexivity)),Mem;reflexivity]].
Qed.

Theorem creation_push_cap8 {F}(e u:state 64 F) q args(rec parent prev ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->state_frame sn=state_frame e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell e parent 16 /\gas_cell mid parent 232=gas_cell e parent 232 /\gas_cell mid parent 8=gas_cell e parent 8) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16 /\gas_cell u parent 232=gas_cell e parent 232 /\gas_cell u parent 8=gas_cell e parent 8.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(finish_push_creation e u q args Site Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid & Room & (hp & Hp & Hpl) & Hmid & Hcap & Hbase).
set(x:=set_var(strlit "empty")v ds)in *.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:active_child x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:placed_stack x parent)
by(apply(placed_stack_frame mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:return_room x parent prev)by exact(room_memory mid x parent prev Memx Room).
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(creation_empty_kept sn mid None Csn F4);change(FLOOKUP(globals(state_frame sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:heap_ptr_at x hp)by(unfold heap_ptr_at;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & y & cargs & body & ls & rt & val & z & Ea & Ey & En & Run & ->)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(failed_push_entry_room x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea) Acc Ex)as(W & K).
split;[exact(kept_active _ _ _ K Evx)|split;[|split];unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold comp_cell;left;reflexivity)),Memx;exact Hbase]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys incorporate_success_call _ _ _(proj1 Mx) ltac:(cbn;tauto) Ea)as Ka.
pose proof(mapped_preserved _ _ _ _ Ea Mx)as Ma.
destruct(creation_retdata_words a y parent ew(proj1 Ma)(kept_active _ _ _ Ka Evx) Fr(kept_empty _ _ _ Ka Empx) Ey)as(Wy & Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(address_call_data y z cargs body ls rt val Cy En Run)as(Mz & Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:parent_words x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(words_trans _ _ _ _(words_of_fields _ _ _ Pa) Wy a0 H0). }
assert(K:keys_kept x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(keys_trans _ _ _ Ka Ky k I). }
split;[exact(kept_active _ _ _ K Evx)|split;[|split];unfold gas_cell;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold comp_cell;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold comp_cell;left;reflexivity)),Memx;exact Hbase]].
Qed.

Theorem push_site3 {F}(e u:state 64 F) q args(rec parent prev rd cp hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
gas_cell e parent 144=panSem.Word rd ->gas_cell e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->state_frame sn=state_frame e ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell e parent 16 /\gas_cell mid parent 232=gas_cell e parent 232 /\gas_cell mid parent 8=gas_cell e parent 8) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
active_child u parent /\gas_cell u parent 16=gas_cell e parent 16 /\gas_cell u parent 232=gas_cell e parent 232 /\gas_cell u parent 8=gas_cell e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(message_push_cap8 e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)
as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;
exact(creation_push_cap8 e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Qz240f.

Module EndsPush.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Import lemmas.
Import finite_map.
Import SourceSemantics.
Import asm.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz4f0 Qz4f2 Qz2b0.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.

Import Qzdd6 Qz93 Qz17e Qz196 Qz1686 Qz45.

Import Qz400 Qz401 Qz436.
Import Qz16f4.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz3a5 Qz16f2 Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qzefc Qzf80 Qzf11 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz16e9 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz161f Qz1614.
Import Qz16f0.
Import Qz9fd Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz15b9 Qz1604 Qz15c4 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7.
Import Qz1720 Qzdee Qze15 Qzdeb.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz17b6 Qz1735.

Import Qz16db.
Import Qzed9 Qzeda.
Import Qz1009.
Import Qz945 Qz12dd Qz65a Qz659 Qz13ac Qz16b2 Qz352 Qz347.
Import Qz1242 Qz1240.
Import Qze00 Qz17b8 Qz466.
Import Qz1233 Qz195d.
Import Qz1733 Qz17b7 Qz17ba Qz17bb Qz191f Qz13e8 Qzd57 Qz260 Qzd62 Qz183.
Import Qz195c Qz196c Qz196b Qz177c Qz153 Qzd7e Qzdbc Qz843 Qz195f Qz196d Qz196e Qz1709 Qz1964.
Import Qz29f Qz191 Qz1c27 Qz1247.
Import Qz1c2a Qz1c28 Qz151 Qz44f Qz3e Qz1c29 Qz16dc.
Import Qzd89 Qzd8d.
Import Qzd77 ProtectedGlobal.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb.
Import Qzdff Qzdfe.
Import Qz2df Qzed2.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2a5 Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz100a Qz2b8 Qz101c Qz8d9.
Import Qz1d Qz3 Qz5 Qz17 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz9d3 Qz1c6 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz2f0 Qz1969 Qz2020 Qz195b Qz1959 Qz2bf Qz2b7 Qzed4 Qzee1 Qz123d Qz12c7 Qz17b9 Qz1912 Qz195a Qz1958 Qz1957 Qz2ff Qz31f Qz461 Qz45f Qz1965 Qzdf8.

Import Qz1964 Qz1b3a Qz202a Qz202b Qz1960 Qz1709 Qz945.
Import Qz1b3b Qz1b3f.
Import Qz195e Qz13cd Qz17b9 Qz1233.
Import Qz16b2 Qz13cc Qz2cb.

Import Qz202d Qz1ea0 Qz1959 Qz347.
Import Qzed3 Qz4f8 Qz17bb.



Import Qz1ea1 Qz1c80 Qz120d Qzedb Qzed7 Qz2b2 Qz1197.
Import Qz96 Qz52 Qz72.
Import Qz1e9f.
Import Qz4eb.
Import Qz2bf Qz90 Qz9df Qzd89 Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz50.


Import Qz4c Qz8c Qz1b Qzc Qz10 Qz15f Qz172 Qz2a5 Qz3e Qz4d.
Import Qz11 Qz11ef Qz95d Qz15e Qz8f Qz16f.
Import Qz11f2 Qz324 Qz170 Qz1a7 Qz120f Qz47c Qz485 Qz18a.
Import Qz613 Qz131 Qz29f.
Import Qz1c81.
Import Qz1c7e.
Import Qz1210 Qz1c82 Qz2030 Qz484 Qz1918.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz5f Qz63 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1242 Qz124f Qz1243 Qz1244 Qz13a5.
Import Qz16ae Qz16af Qz1245 Qz16a2 Qz16a3 Qz16a4 LinDom LinRel Qz16a7 Qz3ac Qzcb0 Qz16b0.
Import Qz202f Qz16b1.
Import Qz1e9e Qz195c Qz151 Qz2be Qz1 Qzd9 Qzd8a Qz46 Qze5 Qz2e4 Qzdb Qz100d Qz2019 Qz7e Qz17 Qz3 Qz5 Qz1a3 Qz2ff Qz843 Qzd91 Qz152 Qz487 ProtectedGlobal.
Import Qz39b.
Import Qz201a Qz1217 Qz113c.
Import Qz2033 Qz2034 Qz2035 Qz2036.
Import Qz201e Qz2037 Qz2038 Qz1c2b Qz1c51.
Import Qz2039 Qz203a Qz47e Qz47f.
Import Qz2f9 Qz203b Qz203d Qz2bc Qz1adc Qz1ae6.
Import Qz203e Qz202c Qz202e Qz1ea2.
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.


Import Qz2f0 Qz7f Qz4b.
Import Qz203f Qz13c6 Qzdf8 Qz45f Qz1a6d.
Import Qz1e86 Qz162 Qz1e87 Qz1e89 Qz1ecb Qz1e3b Qz2040.
Import Qz13bd Qz2043 Qz4ac Qz9ff.
Import Qz2044 Qz2046 Qzf4e Qz201d Qz34d Qz2031.
Import ffi.
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Import Qz481.
Import Qz482 Qz484 Qz48c.
Import Qz19d Qz960 Qz487.
Import Qz2047 Qz1a6f Qz961 Qz17 Qze5 Qz2c1 Qz2e3 Qz1c8 Qz2cd Qz3e Qz7f Qz4c Qz19 Qzdb Qz485 Qz44f.
Import Qz1247 Qz16f1 Qz34d Qz2048 Qz94b Qz16db Qz7.
Import Qz2f5 Qz100d Qz1b Qz204a Qz3c.
Open Scope N_scope.

(* Programs whose every normal completion ends with a discarded stack_push call. *)
Fixpoint ends_push(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "stack_push")
|Seq _ b=>ends_push b
|If _ a b=>ends_push a && ends_push b
|Dec _ _ _ a=>ends_push a
|DecCall _ _ _ _ a=>ends_push a
|_=>false end.

Section EndsPush.
Context {F:Type}(root:prog 64)(fin:state 64 F)(parent sp:word 64).
Hypothesis Site:forall u args z,lreach root fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->
evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->gas_cell z parent 16=panSem.Word(sp+n2w 1)%w.

Theorem ends_push_height(x:prog 64*state 64 F):lreach root fin(fst x)(snd x) ->ends_push(fst x)=true ->
forall w,evaluate x=(None,w) ->gas_cell w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros R Q w E.
assert(Go:forall q u,lchild p s q u ->ends_push q=true ->forall w',evaluate(q,u)=(None,w') ->gas_cell w' parent 16=panSem.Word(sp+n2w 1)%w).
{ intros q u C Qq w' Eq;exact(IH(q,u)(child_decreases _ _ _ _(lchild_child _ _ _ _ C))(lrs _ _ _ _ _ _ R C)Qq w' Eq). }
clear IH;destruct p;cbn[ends_push]in Q;try discriminate Q.
all:lazymatch type of E with
|evaluate(Dec ?x ?sh ?e ?a,_)=_ =>
pose proof E as E0;destruct(normal_decl _ _ _ _ _ _ E)as(val & u & V & Ea & ->);
rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite ?fix_clock_evaluate in E0;rewrite V in E0;
destruct(bool_decide _)eqn:S in E0;[apply bool_decide_spec in S|discriminate E0];
exact(Go a(set_var x val s)(l_dec x sh e a s val V ltac:(first[exact S|exact(eq_sym S)]))Q u Ea)
|evaluate(Seq ?a ?b,_)=_ =>
destruct(seq_done _ _ _ _ E)as(m & Ea & Eb);exact(Go b m(l_seqr a b s m Ea)Q w Eb)
|evaluate(If ?g ?a ?b,_)=_ =>
apply Bool.andb_true_iff in Q as[Qa Qb];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;
destruct(eval s g)as[[[wd]| | ]|]eqn:G;try discriminate E;
pose proof(l_branch g a b s wd G)as C;
destruct(negb _)in C,E;[exact(Go a s C Qa w E)|exact(Go b s C Qb w E)]
|evaluate(DecCall ?k ?sh ?f ?args ?a,_)=_ =>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]z]eqn:Run;[destruct r0 as[| | | |val|tag exn|evt]|];try discriminate E;
destruct(_ && _)%bool eqn:Sh;[|discriminate E];
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2;
destruct(evaluate(a,_))as[r' last]eqn:Body in E;injection E as -> <-;
exact(Go a _(l_cont k sh f args a s b ls rt val z(ex_intro _ vs(conj A(conj L Ck)))Run
ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)]))Q last Body)
|evaluate(panLang.Call ?o ?f ?args,_)=_ =>
destruct o as[[d h]|];[|discriminate Q];destruct d;[discriminate Q|];destruct h;[discriminate Q|];
apply bool_decide_spec in Q;subst f;exact(Site s args w R E)
end.
Qed.
End EndsPush.
End EndsPush.

Module Qz2411.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz4f0 Qz4f2 Qz2b0.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.

Import Qzdd6 Qz93 Qz17e Qz196 Qz1686 Qz45.

Import Qz400 Qz401 Qz436.
Import Qz16f4.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz3a5 Qz16f2 Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qzefc Qzf80 Qzf11 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz16e9 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz161f Qz1614.
Import Qz16f0.
Import Qz9fd Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz15b9 Qz1604 Qz15c4 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7.
Import Qz1720 Qzdee Qze15 Qzdeb.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz17b6 Qz1735.

Import Qz16db.
Import Qzed9 Qzeda.
Import Qz1009.
Import Qz945 Qz12dd Qz65a Qz659 Qz13ac Qz16b2 Qz352 Qz347.
Import Qz1242 Qz1240.
Import Qze00 Qz17b8 Qz466.
Import Qz1233 Qz195d.
Import Qz1733 Qz17b7 Qz17ba Qz17bb Qz191f Qz13e8 Qzd57 Qz260 Qzd62 Qz183.
Import Qz195c Qz196c Qz196b Qz177c Qz153 Qzd7e Qzdbc Qz843 Qz195f Qz196d Qz196e Qz1709 Qz1964.
Import Qz29f Qz191 Qz1c27 Qz1247.
Import Qz1c2a Qz1c28 Qz151 Qz44f Qz3e Qz1c29 Qz16dc.
Import Qzd89 Qzd8d.
Import Qzd77 ProtectedGlobal.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb.
Import Qzdff Qzdfe.
Import Qz2df Qzed2.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2a5 Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz100a Qz2b8 Qz101c Qz8d9.
Import Qz1d Qz3 Qz5 Qz17 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz9d3 Qz1c6 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz2f0 Qz1969 Qz2020 Qz195b Qz1959 Qz2bf Qz2b7 Qzed4 Qzee1 Qz123d Qz12c7 Qz17b9 Qz1912 Qz195a Qz1958 Qz1957 Qz2ff Qz31f Qz461 Qz45f Qz1965 Qzdf8.

Import Qz1964 Qz1b3a Qz202a Qz202b Qz1960 Qz1709 Qz945.
Import Qz1b3b Qz1b3f.
Import Qz195e Qz123d Qz2b7 Qzee1 Qz13cd Qz2b2 Qz17b9 Qz1233 Qz100d.
Import Qz16b2 Qz942 Qz13cc Qzee4 Qz2cb.
Import Qz31f.
Import Qz202d Qz1ea0 Qz1959 Qz347 Qz1c2b.
Import Qz202e Qz202c Qzed3 Qz4f8 Qzed7 Qz4eb Qz17bb.
Import Qz2030.
Open Scope N_scope.

(* room_push_layout with the ev global in place of the full chain. *)
Theorem push_body_height {F} (s t:state 64 F) ev base capacity sp ret:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n base+32*w2n capacity<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\gas_cell t ev 8=panSem.Word base /\gas_cell t ev 232=panSem.Word capacity /\gas_cell t ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Gap Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u capacity _ (frame_slot_read x ev 232 capacity Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord capacity)x) in Body.
assert(S:has_word y(strlit "sp")sp /\has_word y(strlit "cap")capacity) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as (S & C).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
rewrite S,C in Body;cbn [ValWord word_cmp] in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true) by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn [negb] in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite(evaluate_eqn(Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body;rewrite S in Body;cbn [ValWord word_cmp] in Body.
destruct(bool_decide(sp=n2w 1024)) eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity) in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(push_tail_updates_height y v ev base sp capacity ret M Fr Ev Base Cap S Gap Room Wid Body) as (Gl & Slot & C' & H).
pose proof(eq_trans Last End) as Eq;injection Eq as Mem Globals.
split;[exact(eq_trans Globals Gl)|unfold gas_cell in *;rewrite Mem;auto].
Qed.

(* A stack_push callee entry with room: the parent height goes from sp to sp+1, base/cap and globals kept. *)
Lemma push_entry_height {F}(x z:state 64 F) args body ls rt rv ev base sp cap:
mapped x ->frame_record ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
gas_cell x ev 8=panSem.Word base ->gas_cell x ev 16=panSem.Word sp ->gas_cell x ev 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n ev ->
Qz7e.entry_call x(strlit "stack_push")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->
globals z=globals x /\gas_cell z ev 8=panSem.Word base /\gas_cell z ev 232=panSem.Word cap /\gas_cell z ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev B S C Room Lim Gap Enter Run.
destruct(stack_push_entry_width x args body ls rt(proj1 M)Enter)as(-> & Width).
exact(push_body_height(set_locals ls(dec_clock x))z ev base cap sp rv M Fr Ev B S C Room Lim Gap Width Run).
Qed.
End Qz2411.

Module Qz2412.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import Qz2f9 Qzd8a Qz7e Qz19d Qz5 Qz3 Qz1958 Qz1957 Qze5 Qz46 Qz2bf Qz17 ProtectedGlobal Qz2f5 Qz944 Qz945 Qz12c7 Qz464 Qz51 Qz12dd Qz65a Qz659 Qz1242 Qz13ac Qzee1 Qz16b2 Qz942 Qz352 Qz100d Qz31f Qz1a3 Qz461 Qz2b7 Qz123d Qz45b Qzdb Qz347.
Import panSem.
Import Qz1242 Qz1240 Qz93e.
Import Qzdff Qze00 Qz17b8 Qz466 Qz1d.
Import Qz1233 Qz195d Qzdf8.
Import Qz1733 Qz17b7 Qz17ba Qz17bb Qz17b9 Qz1959 Qz191f Qz461 Qz45f Qz45b Qzd8a Qz2b2 Qz1 Qz5 Qz3 Qz19d Qz2ff Qz17 Qz13e8 Qze5f Qzd57 Qz260 Qzdb Qz1bf ProtectedGlobal Qz1958 Qz1957 Qz31f Qzd6b Qzd62 Qz2bf Qzed4 Qzee1 Qz123d Qz2f0 Qz464 Qz162 Qz4b Qz183 Qz50 Qze5.
Import Qz195c Qz196c Qz196b Qz177c Qz39b Qz153 Qzd7e Qzdbc Qz843 Qz195f Qz196d Qz196e Qz1709 Qz1964 Qz7f.
Import Qz29f Qz191 Qz51 Qz1c27 Qz944 Qz2f4 Qz2f5 Qz942 Qz1247 Qz454 Qz12c7 Qz195b Qz7e.
Import Qz100d Qz1c2a Qz1a3 Qz1c28 Qz151 Qz44f Qz3e Qz1c29 Qz16dc.
Import lemmas.
Import Qz3 Qz5 Qz1 Qz90 Qz9df Qzd89 Qze5 Qzd8a Qzd8d Qz251 Qz2a3 Qz1c5 Qz7e Qz50.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9.
Import alignment.
Import alist.
Import Qz1d Qz3 Qz5 Qz17 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz9d3 Qz1c6 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz2f0 Qz1969 Qz2020 Qz195b Qz1959 Qz2bf Qz2b7 Qzed4 Qzee1 Qz123d Qz12c7 Qz17b9 Qz1912 Qz195a Qz1958 Qz1957 Qz2ff Qz31f Qz461 Qz45f Qz1965 Qzdf8.

Import Qz1964 Qz1b3a Qz202a Qz202b Qz1960 Qz1709 Qz945.
Import extra.
Import Qz1b3b Qz1b3f.
Import Qz195e Qzee1 Qz13cd Qz17b9 Qz1233.
Import Qz16b2 Qz13cc Qzee4 Qz2cb.

Import Qz202d Qz1ea0 Qz202c Qz1959 Qz347 Qz1c2b.


Import Qz1e9e Qz1ea1 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz47f Qz487 Qz2bc Qz485 Qz120d Qzdb Qzd9 Qze5 Qzd8a Qz31f Qzedb Qzed7 Qz17 Qzef9 Qz2b2 Qz162 Qz5 Qz3 Qz7e Qz324 Qz1 Qz2ff Qz1a3 Qz29f Qz843 Qz1197 Qz50 Qz51 Qz942 Qz2f5 Qz8c Qz123d Qzfc5.
Import Qz96 Qz52 Qz72.
Import Qz1e9f Qz201d Qz1c51 Qzfd1.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.

Import Qzdd6 Qz93 Qz17e Qz1686 Qz45.

Import Qz400 Qz401 Qz436.
Import Qz16f4.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz3a5 Qz16f2 Qzdfe Qz6b7 Qzd57.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qzf80 Qzf11 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz161f Qz1614.
Import Qz16f0.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz15b9 Qz1604 Qz15c4 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7.
Import Qz1720 Qzdee Qze15 Qzdeb.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1733 Qz17b7 Qz17b6 Qz1735 Qz17ba Qz461.
Import Qz12c7 Qz466 Qzdff Qze00.
Import Qz16db Qzde9.
Import Qzed4 Qzed9 Qzeda Qz4f4.
Import Qz1009.
Import Qzed3 Qz4f8 Qzed7 Qz17bb.
Import Qz4eb.
Import Qz2bf Qz90 Qz9df Qzd89 Qzd8d.


Import Qz4c Qz15f Qz172 Qz2a5 Qz4d.
Import Qz11 Qz11ef Qz95d Qz15e Qz8f Qz16f.
Import Qz11f2 Qz170 Qz1a7 Qz120f Qz485 Qz18a.
Import Qz613 Qz131 Qz29f.
Import Qz1c81.
Import Qz1c7e.
Import Qz1210 Qz1c82 Qz2030 Qz484 Qz1918.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz5f Qz63 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz101c Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1242 Qz124f Qz1243 Qz1244 Qz13a5.
Import Qz16ae Qz16af Qz1245 Qz16a2 Qz16a3 Qz16a4 LinDom LinRel Qz16a7 Qz3ac Qzcb0 Qz16b0.
Import Qz202f Qz16b1.
Import Qz1e9e Qz195c Qz2be Qzd9 Qz100d Qz2019 Qz843 Qzd91 Qz152 Qz487 ProtectedGlobal.
Import Qz39b.
Import Qz201a Qz1217 Qz113c.
Import Qz2033 Qz2034 Qz2035 Qz2036.
Import Qz201e Qz2037 Qz2038 Qz1c2b Qz1c51.
Import Qz2039 Qz203a Qz47e Qz47f.
Import Qz2f9 Qz203b Qz203d Qz2bc Qz1adc Qz1ae6.
Import Qz203e Qz202c Qz202e Qz1ea2.
Import Qzf38 Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2.
Import Qzf44.
Import Qz2f4 Qzf45 Qz34e.
Import Qzf48 Qzefc Qze5e.

Import Qzf4b Qz65a Qz659 Qz5f7.
Import Qz48c Qz1c8.
Import Qz865 Qz869 Qz442 Qz437.



Import Qz203f Qz13c6 Qzdf8 Qz45f Qz1a6d.
Import Qz1e86 Qz162 Qz1e87 Qz1e89 Qz1ecb Qz1e3b Qz2040.
Import Qz13bd Qz2043 Qz4ac Qz9ff.
Import Qz2044 Qz2046 Qz201d Qz2031.
Import Qz13a1 Qzf4c Qz2ff Qz4b Qz1bf Qz46 Qz4d1 Qz516 Qzf43 Qz2c4 Qzf Qz22 Qzf46 Qz13a2 Qz2f5 Qz352 Qzf4e Qz1a3 Qz2a3.
Import Qz13a3 Qz2e3 Qz2dc Qz850 Qz2cd Qz84e Qz2ce Qzd8a Qz2e4.
Import Qz60f.
Import Qzf4d.
Import Qz1.
Import Qz315.
Import Qz3e.
Import Qz316.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51.
Import Qz17 Qz355 Qz449 Qz2b2.

Import Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Import Qz44b.
Import Qz44e Qz450 Qz44f Qz44a.
Import Qzf39 Qz45b Qz44d Qz2f0.
Import Qz1c5 Qz1c6 Qz8c Qzdb Qz1c1 Qz50 Qz7f Qz34d Qz3c Qz60 Qz2df Qz455 Qz451 Qz457 Qz250 Qz2c1 Qz251 Qz7e Qz5 Qz1d Qz45a Qz47c Qz1c2 Qzc Qz10 Qz3 Qz19d.
Import Qzf3a.
Import Qz453 Qz1b Qz4be Qzf47 Qz459 Qz25f Qz44c Qz454 Qz456.
Import ffi.
Import Qz1a3 Qz480 Qz45.
Import Qz481.
Import Qz482 Qz484 Qz48c.
Import Qz960 Qz487.
Import Qz2047 Qz1a6f Qz961 Qz1c8 Qz19 Qz485 Qz44f.
Import Qz1247 Qz16f1 Qz34d Qz2048 Qz94b Qz16db Qz7.
Import Qz2049 Qz13c1 Qz2c4 Qz2c1 Qz2031.
Import Qz2033 Qzfc5 Qzfd1.
Import Qz240d.
Import Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz131 Qzdb Qz90.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz4f0 Qz4f2 Qz2b0.
Import Qz2030.
Import Qz2f5 Qz100d Qz1b Qz204a Qz3c.
Import Qz240e Qz240f EndsPush Qz2411 Qz204d.
Open Scope N_scope.
Local Opaque evaluate.

(* A discarded call that completes normally ran its callee to a Return; the caller keeps the callee's memory. *)
Lemma discard_none_inv {F}(s z:state 64 F) f args:
evaluate(panLang.Call(Some(None,None))f args,s)=(None,z) ->
exists vs b ls rt v u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\clock s<>0 /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\z=set_locals(locals s)u.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]u]eqn:Run;[destruct r0 as[| | | |v|tag exn|evt]|];
try solve[discriminate E];
try solve[repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E].
destruct(bool_decide(shape_of v=rt))eqn:Sv in E;cbn[negb]in E;[|discriminate E].
injection E as <-;exists vs,b,ls,rt,v,u;auto.
Qed.

(* From the bundled entry facts and the +8/+16/+232 creation callback: every push site raises the parent height by one. *)
Theorem facts_push_height(fin:state 64 HostMemory.HostMemory) child rec parent prev:
finish_entry_facts fin child rec parent prev ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16 /\gas_cell mid parent 232=gas_cell fin parent 232 /\gas_cell mid parent 8=gas_cell fin parent 8) ->
exists sp cap,gas_cell fin parent 16=panSem.Word sp /\gas_cell fin parent 232=panSem.Word cap /\w2n sp<w2n cap /\
forall u args z,lreach(function_body guestFn_finish_child)fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->
evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->gas_cell z parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38) Cr.
exists sp,cap;split;[exact H19|split;[exact H20|split;[exact H21|]]].
intros u args z L E.
destruct(push_site3 fin u _ args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L ltac:(split;reflexivity))
as(Act & K16 & K232 & K8).
pose proof(path_mapped _ _ _ _ H1(lreach_reached _ _ _ _ L))as Mu.
destruct(discard_none_inv u z _ args E)as(vs & b & ls & rt & v & u' & A & Lk & Ck & Run & ->).
destruct(push_entry_height u u' args b ls rt v parent base sp cap Mu H7 Act
ltac:(rewrite K8;exact H18) ltac:(rewrite K16;exact H19) ltac:(rewrite K232;exact H20) H21 H22 H23
(ex_intro _ vs(conj A(conj Lk Ck)))Run)as(_ & _ & _ & Hh).
exact Hh.
Qed.
End Qz2412.

Module Qz2413.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23f8 Qzdb Qz337 Qz1 Qz3c Qz1b Qz2412 Qz7e Qz50 Qz885 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_snapshot:prog 64:=panLang.Call(Some(Some(Local,strlit "csnap"),None))(strlit "state_snapshot")[].
Definition target_call f:prog 64:=panLang.Call(Some(None,None))f[Var Local(strlit "target")].
Definition creation_writes:=Seq(target_call(strlit "destroy_storage"))
(Seq(target_call(strlit "mark_account_created"))(target_call(strlit "increment_nonce"))).

Lemma creation_snapshot_frame(s u:S)m:
code s=guest_table ->has_word s(strlit "cm")m ->
evaluate(creation_snapshot,s)=(None,u) ->state_frame u=state_frame s /\has_word u(strlit "cm")m.
Proof.
intros C Cm Call.
assert(D:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by (vm_compute;reflexivity).
assert(Fn:lookup_code guest_table (strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with |-context[bool_decide ?P] => assert(T:bool_decide P=true) by (apply bool_decide_spec;constructor);rewrite T;reflexivity end. }

rewrite evaluate_eqn in Call;cbn [creation_snapshot evaluate_body OPT_MMAP]in Call;rewrite C,Fn in Call.
destruct(clock s=?0);[discriminate Call|];rewrite fix_clock_evaluate in Call.
destruct(evaluate(panLang.Return _,_)) as [[r|] z] eqn:Run;try destruct r;try discriminate Call.
destruct(negb _) in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _) in Call;[injection Call as <-|discriminate Call].
rewrite(return_state _ _ _ _ Run);split;[reflexivity|].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cm.
Qed.

Lemma creation_target (s z:S) m ca:
code s=guest_table ->has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->
evaluate(create_init,s)=(None,z) ->
exists x last,reached create_init s creation_writes x /\state_frame x=state_frame s /\
has_word x(strlit "target")ca /\evaluate(creation_writes,x)=(None,last) /\state_frame z=state_frame last.
Proof.
intros C Cm Cell Run.
change(create_init)with(Seq creation_snapshot(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))creation_writes))in *.
destruct(seq_done _ _ _ _ Run)as(u & Snap & Rest).
destruct(creation_snapshot_frame _ _ _ C Cm Snap)as(Eq & M).
destruct(normal_decl _ _ _ _ _ _ Rest)as(v & last & Arg & Body & ->).
destruct(load_scalar_word _ _ _ _(increment_eval _ _ _(n2w 32)M)Arg)as(w & -> & Mem).
rewrite(f_equal memory Eq:memory u=memory s)in Mem.
unfold gas_cell in Cell;rewrite Cell in Mem;injection Mem as <-.
exists(set_var(strlit "target")(ValWord ca)u),last;split.
- eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Snap)]|].
exact(dec_run _ _ _ _ _ _ Arg eq_refl).
- split;[exact Eq|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Body eq_refl)]].
Qed.

Lemma target_callee (s t:S) f key body ca:
code s=guest_table ->FLOOKUP guest_table f=Some([(key,One)],(body,One)) ->
has_word s(strlit "target")ca ->evaluate(target_call f,s)=(None,t) ->
exists en last ret,reached(target_call f)s body en /\state_frame en=state_frame s /\
has_word en key ca /\evaluate(body,en)=(Some(panSem.Return ret),last) /\
state_frame t=state_frame last /\has_word t(strlit "target")ca.
Proof.
intros C Fn H Call.
destruct(discard_none_inv _ _ _ _ Call)as(vs & b & ls & rt & v & u & Args & Lookup & Clock & Run & ->).
cbn[OPT_MMAP eval]in Args;rewrite H in Args;injection Args as <-.
assert(Entry:Qz7e.entry_call s f [Var Local(strlit "target")] b ls rt).
{ exists[ValWord ca];split;[cbn[OPT_MMAP eval];rewrite H;reflexivity|auto]. }
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
lazymatch type of Lookup with context[bool_decide ?P] => assert(T:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite T in Lookup end.
injection Lookup as <- <- <-.
eexists _,u,v;split;[eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]|].
split;[reflexivity|split;[unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];change(FLOOKUP(FEMPTY |+ (key,ValWord ca))key=Some(ValWord ca));rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Run(conj eq_refl H))]].
Qed.
End Qz2413.

Module Qz2414.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23f7 Qz23f8 Qz2413 Qzdb Qz3 Qz1 Qz1b Qz19d Qz7e Qz50 Qz1a3 Qz5.
Import Qz23f9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_invocation(s:S)ca body (u v:S):Prop:=
reached(function_body guestFn_start_child)s body u /\has_word u(strlit "addr")ca /\
exists ret,evaluate(body,u)=(Some(panSem.Return ret),v).

Definition creation_trace (s:S) ca z:Prop:=
exists a b c d e f,
state_frame a=state_frame s /\creation_invocation s ca (function_body guestFn_destroy_storage)a b /\
state_frame c=state_frame b /\creation_invocation s ca (function_body guestFn_mark_account_created)c d /\
state_frame e=state_frame d /\creation_invocation s ca (function_body guestFn_increment_nonce)e f /\
state_frame z=state_frame f.

Theorem creation_trace_run(s t:S)m ca r:
code s=guest_table ->has_word s(strlit "cm")m ->has_word s(strlit "kind")(n2w 2) ->
gas_cell s m 32=panSem.Word ca ->create_flow r ->evaluate(function_body guestFn_start_child,s)=(r,t) ->
exists z last,creation_locals s z /\creation_trace s ca z /\reached(function_body guestFn_start_child)s create_guard z /\
evaluate(create_guard,z)=(r,last) /\state_frame t=state_frame last.
Proof.
intros C Cm Kind Cell Flow Run.
destruct(creation_prelude s t m r C Cm Kind Flow Run)as(z & last & Site & M & Init & Guard & Rest & End).
exists z,last;split;[exact(creation_init_locals _ _ Kind Init)|split;[|auto]].
destruct(creation_target (set_var(strlit "csnap")(ValWord(n2w 0))s) z m ca C M Cell Init)as(x & fin & At & Eq & Target & Writes & Out).
pose proof(reached_trans _ _ _ _ _ _ Site At)as W.
destruct(seq_done _ _ _ _ Writes)as(y & Delete & More).
destruct(seq_done _ _ _ _ More)as(w & Mark & Nonce).
pose proof(reached_child _ _ _ _ _ _ W (seq_right_run _ _ _ _ Delete))as Y.
pose proof(reached_child _ _ _ _ _ _ Y (seq_right_run _ _ _ _ Mark))as N.
destruct(target_callee x y (strlit "destroy_storage")(strlit "addr")(function_body guestFn_destroy_storage)ca
(path_code _ _ C _ _ W) ltac:(vm_compute;reflexivity) Target Delete)as(a & b & v & P & A & Addr & Del & B & Ty).
destruct(target_callee y w (strlit "mark_account_created")(strlit "addr")(function_body guestFn_mark_account_created)ca
(path_code _ _ C _ _ Y) ltac:(vm_compute;reflexivity) Ty Mark)as(c & d & v' & Q & D & Adr & Mk & E & Tw).
destruct(target_callee w fin (strlit "increment_nonce")(strlit "addr")(function_body guestFn_increment_nonce)ca
(path_code _ _ C _ _ N) ltac:(vm_compute;reflexivity) Tw Nonce)as(e & f & v'' & R & F & Arg & Inc & G & _).
exists a,b,c,d,e,f.
refine(conj(eq_trans A Eq)(conj _(conj(eq_trans D B)(conj _(conj(eq_trans F E)(conj _(eq_trans Out G))))))).
- split;[eapply reached_trans;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply reached_trans;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- split;[exact(reached_trans _ _ _ _ _ _ N R)|split;[exact Arg|now exists v'']].
Qed.
End Qz2414.

Module Qz2415.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23f6 Qz235d Qz22b1 Qz2404 Qz240b Qz23f7 Qz23f8 Qz240c Qz2414 Qz1a59 Qz1f41 Qz2272 Qzd62 Qz3 Qz1bf Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz67b Qz1181 Qz1d.
Import Qz13ce Qze5 Qz1ebf Qz23ef Qz2b9 Qzdb Qz1.
Import Qz23fb Qz1cb1.
Import Qz23f9.
Import Qz2407 Qz2315.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Lemma creation_frame_tables (x y:S) ca:
state_frame y=state_frame x ->Tables x ->Key x ca ->Tables y /\Key y ca.
Proof.
intros Eq Tbl K;split.
- exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(created_key_keep x y bs tx msg fence first ca(preserve_reservations_frame x y _ _ _ _ _ Eq)K).
Qed.

Definition creation_initial (h:S) second (en:S) ca o (last t:S) (r:option(result 64)):Prop:=
exists after ev rec sender sp fp m fin,state_frame fin=state_frame last /\
state_frame t=state_frame fin /\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h (nonce_tail false)after /\
reached(nonce_tail false)after (function_body guestFn_start_child)en /\
create_flow o /\evaluate(function_body guestFn_start_child,en)=(o,fin) /\
has_word en(strlit "cm")m /\has_word en(strlit "kind")(n2w 2) /\
has_word en(strlit "contract_address")ca /\has_word en(strlit "child_mark")sp /\
has_word en(strlit "child_mem_mark")fp /\has_word en(strlit "out_start")(n2w 0) /\
has_word en(strlit "out_size")(n2w 0) /\scalar_locals en resume_args /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals after |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell en m 16=panSem.Word sender /\gas_cell en m 32=panSem.Word ca /\
gas_cell en m 152=gas_cell after ev 168 /\gas_cell en m 160=gas_cell after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
separated_block_account_key bs sender /\created_key en bs tx msg fence first ca /\
~separated_block_account_key bs ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
creation_parent bs tx msg fence first after ev rec.

Theorem creation_mark_entry input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca c endmark e f z last o,
creation_initial h second en ca o last t r /\creation_locals en z /\creation_keys en c /\reached(creation_body second)h(function_body guestFn_start_child)en /\
reached frame_dispatch_call d (function_body guestFn_mark_account_created)c /\
mapped c /\Tables c /\Key c ca /\transfer_step en c bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory c a=memory en a) /\
(forall a,contained_word msg 176 a ->memory c a=memory en a) /\
creation_invocation en ca (function_body guestFn_mark_account_created)c endmark /\
state_frame e=state_frame endmark /\creation_invocation en ca (function_body guestFn_increment_nonce)e f /\
state_frame z=state_frame f /\reached(function_body guestFn_start_child)en create_guard z /\
create_flow o /\evaluate(create_guard,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(kind_from_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)
as(x & ev & rec & ca & sender & sp & fp & m & en & fin & o & Facts).
pose proof Facts as(_ & _ & At & Next & Flow & Run & Cm & Kind &
_ & _ & _ & _ & _ & _ & Low & _ & _ & _ & Gl & _ & Cell & _ & _ & Outside & _ & _ & _ & T & _ & K & _).
pose proof(creation_tables x en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as Dispatch.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(creation_trace_run en fin m ca o (proj1 Me) Cm Kind Cell Flow Run)
as(z & last & Loc & (a & b & c & v & e & f & A & (Del & _ & ret & Done) & B & Mark & E & Inc & F) & Guard & Rest & Exit).
destruct(creation_frame_tables en a ca A Te K)as(Ta & Ka).
destruct(creation_destroy input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Site (reached_trans _ _ _ _ _ _ Dispatch Del) Eq Layout (path_mapped _ _ _ _ Me Del) Ta Ka SK Before After Done)
as(Tb & Kb & Step & High & Msg).
destruct(creation_frame_tables b c ca B Tb Kb)as(Tc & Kc).
exists en,ca,c,v,e,f,z,last,o.
split;[exists x,ev,rec,sender,sp,fp,m,fin;exact(conj Exit Facts)|].
split;[exact Loc|].
split.
{ intros k0 Mem;rewrite(f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals en).
exact(creation_writer_keys a b guestFn_destroy_storage ret (proj1(path_mapped _ _ _ _ Me Del)) (or_introl eq_refl) Done k0 Mem). }
refine(conj Reach(conj(reached_trans _ _ _ _ _ _ Dispatch(proj1 Mark))(conj(path_mapped _ _ _ _ Me(proj1 Mark))
(conj Tc(conj Kc(conj _(conj _(conj _(conj Mark(conj E(conj Inc(conj F(conj Guard(conj Flow Rest)))))))))))))).
- refine(transfer_trans en a c _ _ _ _ _ _ (transfer_trans a b c _ _ _ _ _ Step _)).
+ exact(transfer_data en a _ _ _ _ _ (f_equal memory_globals A)(f_equal memaddrs A)(f_equal be A)).
+ exact(transfer_data b c _ _ _ _ _ (f_equal memory_globals B)(f_equal memaddrs B)(f_equal be B)).
- intros q H;rewrite(f_equal memory B:memory c=memory b),High by exact H;now rewrite(f_equal memory A:memory a=memory en).
- intros q H;rewrite(f_equal memory B:memory c=memory b),Msg by exact H;now rewrite(f_equal memory A:memory a=memory en).
Qed.
End Entry.
End Qz2415.

Module Qz2416.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qz993 Qzd6b Qz2a0 Qz22b1 Qz1a59 Qz23fc Qz1a5b Qzdb Qz3 Qz1 Qz17 Qz50 Qz51 Qz18bb Qze51 Qz67b Qz1181 Qz9fd Qz6b0 Qz162 Qzd66 Qz889 Qze1d Qz8c Qz4b.
Open Scope N_scope.

Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem resident_mark_created {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
created_key s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
R t /\preserves_reservations s t bs tx msg fence first /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a) /\forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(returning_sequence created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply return_zero_state in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h & row & Hp & Cell & Live).
change(heap_ptr_at s hp)in Ptr.
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
assert(Val:table_address stored=table_address row)
by(pose proof(proj2 Slot)as Stored;change(gas_cell s tx 56=Word(table_address stored))in Stored;
change(gas_cell s tx 56=Word(table_address row))in Cell;congruence).
rewrite Val in Slot.
destruct(returning_mark_read s mid 56 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Ce:gas_cell en tx 56=Word(table_address row))
by(change(gas_cell(state_frame en)tx 56=Word(table_address row));rewrite Entry;exact Cell).
pose proof(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry)Ready)as LiveE.
pose proof(truncate_row_data s en hp row (f_equal(@memory 64 F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(created_key_row en bs tx msg fence first addr created_row hp row
(created_key_keep s en bs tx msg fence first addr (preserve_reservations_frame s en _ _ _ _ _ Entry) Safe)
Member eq_refl Ce Pe (proj1 RowE))as Query.
destruct(resident_nonread_set en fin bs pl rows n bo arr tx log builder msg fence first
hp created_row row addr (n2w 1)value LiveE Member ltac:(discriminate)Ce RowE Pe Align Hi
Query Me T K V Body)as(Last & Frame).
split.
- exact(indexed_transfer_tables_same_data fin (empty_locals mid) bs pl rows n bo arr tx log builder msg fence first
(f_equal(@memory_globals F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)Last).
- split.
+ intros X RX.
pose proof(preserve_reservations_frame s en bs tx msg fence first Entry X RX)as RE.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations en bs tx msg fence first base X (proj1 LiveE) RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:resident_tx_key en (table_address row) addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(resident_tx_tables en fin bs tx msg fence first created_row (table_address row) addr (n2w 1)value
O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(Post & _).
exact(preserve_reservations_frame fin (empty_locals mid) bs tx msg fence first Exit X
(runtime_table_restriction fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
+ split.
{ intros a High;change(memory(state_frame mid)a=memory(state_frame s)a).
rewrite Exit,<-Entry;exact(reusable_set_high en fin hp row addr (n2w 1)value (proj1 RowE) Pe Hi Me T K V Body a High). }
intros a Own.
assert(CellIn:contained_word fence (w2n first-w2n fence)a)by(unfold contained_word in *;lia).
change(memory(state_frame mid)a=memory(state_frame s)a).
rewrite Exit,<-Entry.
exact(Frame fence (w2n first-w2n fence)a (or_intror(conj eq_refl eq_refl))CellIn).
Qed.
End Qz2416.

Module Qz2417.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23f6 Qz235d Qz22b1 Qz2404 Qz240b Qz23f7 Qz23f8 Qz240c Qz2414 Qz1a59 Qz1f41 Qz2272 Qzd62 Qz3 Qz1bf Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz67b Qz1181 Qz1d.
Import Qz2416 Qz2415 Qz1.
Import Qz23fb Qz1cb1.
Import Qz23f9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Theorem creation_nonce_entry input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca e f z last o,
creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\creation_locals en z /\creation_keys en e /\
reached(creation_body second)h(function_body guestFn_start_child)en /\
reached frame_dispatch_call d (function_body guestFn_increment_nonce)e /\
mapped e /\Tables e /\Key e ca /\preserves_reservations en e bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory e a=memory en a) /\
(forall a,contained_word msg 176 a ->memory e a=memory en a) /\
has_word e(strlit "addr")ca /\(exists ret,evaluate(function_body guestFn_increment_nonce,e)=(Some(panSem.Return ret),f)) /\
state_frame z=state_frame f /\reached(function_body guestFn_start_child)en create_guard z /\
create_flow o /\evaluate(create_guard,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(creation_mark_entry s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r
D Site Path Eq Layout SK Before After M Loss)
as(en & ca & c & v & e & f & z & last & o & Init & Loc & Keys & Reach & _ & Mc & Tc & Kc & Step & High & Msg &
(_ & Addr & ret & Mark) & E & (Visit & Arg & Run) & F & Guard & Flow & Tail).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca ret Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & Words).
pose proof(created_key_keep c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(creation_frame_tables bs pl rows n bo arr tx log buf msg fence first v e ca E Tv Kv)as(Te & Ke).
pose proof(reached_trans _ _ _ _ _ _ Reach Visit)as ToNonce.
exists en,ca,e,f,z,last,o.
split;[exact Init|split;[exact Loc|]].
split.
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals v),<-(Keys k0 Mem).
exact(creation_writer_keys c v guestFn_mark_account_created ret (proj1 Mc) (or_intror(or_introl eq_refl)) Mark k0 Mem). }
refine(conj Reach(conj(reached_trans _ _ _ _ _ _ Path ToNonce)(conj(path_mapped _ _ _ _ M ToNonce)
(conj Te(conj Ke(conj _(conj _(conj _(conj Arg(conj Run(conj F(conj Guard(conj Flow Tail))))))))))))).
- intros X R;exact(preserve_reservations_frame v e _ _ _ _ _ E X(Keep X(proj1(proj2 Step X R)))).
- intros q H;rewrite(f_equal memory E:memory e=memory v),Hi,High;[reflexivity|exact H|exact H].
- intros q H;rewrite(f_equal memory E:memory e=memory v),Words,Msg;assumption || reflexivity.
Qed.
End Entry.
End Qz2417.

Module Qz2418.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23f6 Qz235d Qz22b1 Qz23fe Qz2403 Qz2404 Qz2415 Qz23f7 Qz2417 Qz23f8 Qz1a59 Qz1f41 Qzd59 Qzd62 Qz3 Qz436 Qz1bf Qz1baa Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz1a3 Qz5 Qz67b Qz1181 Qz1d.
Import Qz23fb Qz1cb1.
Import Qz23f9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).


Theorem creation_guard_tables input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o,
creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\creation_locals en z /\creation_keys en z /\
(forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory en a) /\
reached(creation_body second)h(function_body guestFn_start_child)en /\
Tables z /\Key z ca /\preserves_reservations en z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory en a) /\
reached(function_body guestFn_start_child)en create_guard z /\
create_flow o /\evaluate(create_guard,z)=(o,last).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(creation_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r
D Site Route Eq Layout SK Before After M Loss)
as(entry & ca & e & f & z & last & o & Init & Loc & Keys & Reach & At & Me & Te & Ke & Pass & High & Msg & Arg & (ret & Run) & F & Guard & Flow & Tail).
pose proof(reached_return_time _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(creation_commit_entry input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D (reached_trans _ _ _ _ _ _ Site At) U P Me Te Arg Ke Floor Run (N.le_trans _ _ _ Time Bound))
as(en & fin & v & Visit & Addr & (R & Ix & Order & Links) & Kc & Own & Message & Scratch & Body & End).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(heap & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj1 journal_globals_fixed)) in J.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj2 journal_globals_fixed)) in Cap.
destruct(creation_commit en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit) R Ix Order Links SK K Before After J Cap Addr Kc Body)
as(New & Idx & Fields & All & Keep & Hi & Words).
pose proof(eq_trans F End)as Final.
destruct(creation_frame_tables bs pl rows n bo arr tx log buf msg fence first fin z ca Final
(conj New(conj Idx(conj Fields All))) (created_key_keep en fin _ _ _ _ _ _ Keep Kc))as(Tz & Kz).
exists entry,ca,z,last,o.
split;[exact Init|split;[exact Loc|]].
assert(Sp:forall sp,FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp)).
{ intros sp H;rewrite Keys;[exact H|cbn[frame_keys List.map List.In];auto 8]. }
split.
{ destruct Init as(x & ev & rec & sender & sp & fp & m & fin0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gl & _).
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(apply Sp;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(creation_writer_keys en fin guestFn_modify_state_commit v (proj1(path_mapped _ _ _ _ Me Visit))
(or_intror(or_intror eq_refl)) Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
{ intros sp H q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch sp (Sp sp H))q Low Above);exact(High q Low). }
refine(conj Reach(conj Tz(conj Kz(conj _(conj _(conj Guard(conj Flow Tail))))))).
- intros X H;exact(preserve_reservations_frame fin z _ _ _ _ _ Final X(Keep X(Own X(Pass X H)))).
- intros a In;rewrite(f_equal memory Final:memory z=memory fin),Words,Message,Msg;assumption || reflexivity.
Qed.
End Entry.
End Qz2418.

Module Qz2419.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23f6 Qz235d Qz22b1 Qz23fa Qz23fb Qz2418 Qz23f9 Qz2415 Qz23f8 Qz1a59 Qz1f41 Qzd62 Qzdb Qz2b9 Qz1 Qz436 Qz1bf Qz46 Qz1cb1 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qzf5b Qz7e Qz50 Qz1a3 Qz5 Qz67b Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).


Theorem creation_opening input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o m,
creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
creation_locals en z /\creation_keys en z /\has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
has_word z(strlit "contract_address")ca /\scalar_locals z(strlit "csnap"::resume_args) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\gas_cell z m 32=panSem.Word ca /\
reached frame_dispatch_call d create_guard z /\
Tables z /\Key z ca /\preserves_reservations en z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory en a) /\
state_frame t=state_frame last /\
((exists x,r=o /\o=Some(Exception(strlit "EvmErr")x) /\state_frame last=state_frame z) \/
(exists v depth w,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\gas_cell z m 128=panSem.Word depth /\w2n depth<=1024 /\
reached frame_dispatch_call d open_target z /\evaluate(open_target,z)=(o,last))).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(creation_guard_tables s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & Init & Loc & Keys & Hi & At & T & K & Keep & Words & Guard & Flow & Run).
pose proof Init as(x & ev & rec & sender & sp & fp & m & fin & Back & Out & Result & _ & _ & _ & _ & Cm & Kind & Ca &
_ & _ & _ & _ & Scalars & Low & Start & Room & _ & Gl & _ & Target & _).
assert(Ptr:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(High:forall a,w2n m<=w2n a ->memory z a=memory en a)by(intros;apply(Hi m Ptr);lia).
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Route At) Guard)as G.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Guard)as Mz.
pose proof Loc as(Snap & Names).
exists en,ca,z,last,o,m.
split;[exact Init|split;[exact Loc|split;[exact Keys|]]].
split;[unfold has_word;rewrite Names by auto;exact Cm|].
split;[unfold has_word;rewrite Names by auto;exact Kind|].
split;[unfold has_word;rewrite Names by (right;right;cbn[resume_args List.map List.In];auto 8);exact Ca|].
split.
{ intros key [<-|In];[exact Snap|].
destruct(Scalars key In)as(w & H);exists w;unfold has_word;rewrite Names by auto;exact H. }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
pose proof(w2n_lt sp)as Bound.
split;[lia|split;[lia|split;[exact High|]]].
split.
{ unfold gas_cell;rewrite High;[exact Target|rewrite frame_slot_offset by lia;lia]. }
refine(conj G(conj T(conj K(conj Keep(conj Words _))))).
split;[exact(eq_trans Out Back)|].
destruct(creation_depth en z last m o (proj1 Mz) Loc Cm Flow Run)as[Bad|(v & dep & Ret & Cell & Depth & Next & Tail)].
- destruct Bad as(x0 & Err & Same).
destruct Result as[(v & w & V & _)|(ex & _ & R)];[rewrite Err in V;discriminate|].
left;exists x0;auto.
- destruct Result as[(rv & w & _ & R)|(ex & X & _)];[|rewrite Ret in X;discriminate].
right;exists v,dep,w;split;[exact R|];exact(conj Ret(conj Cell(conj Depth(conj(reached_trans _ _ _ _ _ _ G Next)Tail)))).
Qed.
End Entry.
End Qz2419.

Module Qz241a.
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
Import Qza8 Qz198 Qzee0 Qz2b9 Qz3 Qz1 Qz7 Qzf5b Qz7e Qz50 Qz5.
Open Scope N_scope.


Local Opaque evaluate guest_table guestAst.

Theorem creation_open_call {F} root(start caller endcall:state 64 F) m rv:
code caller=guest_table ->has_word caller(strlit "cm")m ->has_word caller(strlit "kind")(n2w 2) ->
reached root start open_target caller ->
evaluate(open_target,caller)=(Some(panSem.Return rv),endcall) ->
exists en opened frame ready,reached root start(function_body guestFn_frame_open)en /\
has_word en(strlit "msg")m /\has_word en(strlit "kind")(n2w 2) /\state_frame en=state_frame caller /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start after_open ready /\state_frame ready=state_frame opened /\locals ready=locals caller /\
evaluate(after_open,ready)=(Some(panSem.Return rv),endcall).
Proof.
intros Cc Cm K At Run.
change(evaluate(Seq(discard "frame_open" open_arguments)after_open,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" open_arguments)after_open)caller)in At.
destruct(call_then_return _ _ _ _ _ _ Run)as(vs & p & ls & sh & value & opened & Args & Look & Call & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn [discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:Qz7e.entry_call caller(strlit "frame_open")open_arguments p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn [open_arguments extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Cc,frame_open_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in * end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in * end.
exists entry,opened,value,ready.
exact(conj Reach0(conj eq_refl(conj eq_refl(conj eq_refl(conj Call
(conj(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))(conj eq_refl(conj eq_refl Rest)))))))).
Qed.
End Qz241a.

Module Qz241b.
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
Import Qzdb Qz2b9 Qz3 Qz1 Qz17 Qz7e Qz51 Qzeed Qz5.
Open Scope N_scope.

(* resume_record_frame with the saved marks at +48/+56 and the untouched link cells. *)
Theorem creation_resume_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:reach_closed R fs_ok)(s t:state 64 F) rec ret:
R after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,R(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "out_start")m ->gas_cell entry rec 72=panSem.Word m) /\
(forall m,has_word s(strlit "out_size")m ->gas_cell entry rec 80=panSem.Word m) /\
(forall m,has_word s(strlit "contract_address")m ->gas_cell entry rec 88=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 \/k=40 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map) as C;unfold after_open in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
unfold resume_setup in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
assert (Fn:FLOOKUP guest_table (strlit "state_snapshot")=Some([],(panLang.Return (Var Global (strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct (_ && _)%bool eqn:Good in E;[|discriminate E];destruct (clock s=?0) eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E.
cbn [globals set_locals dec_clock set_clock] in E.
destruct (FLOOKUP (globals s) (strlit "journal_n")) as [v|] eqn:J in E;try discriminate E.
destruct (size_of_sh_with_ctxt _ _ <=? 32) eqn:Bound in E;try discriminate E.
destruct (bool_decide (shape_of v=One) && bool_decide (shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as [OneV _];apply bool_decide_spec in OneV;destruct v as [[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context [evaluate (fill_resume _,?st)]=>set (u:=st) in E end.
destruct (evaluate(fill_resume resume_fields,u)) as [result last] eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key) resume_fields ->off<104 /\ exists x,has_word u key x).
{
intros off key In;cbn [resume_fields List.In] in In.
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;split;try (vm_compute;reflexivity).
all:try solve [exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,has_word _ ?k _ =>destruct (Keys k ltac:(cbn [resume_args List.map List.In];intuition)) as (x & X);exists x end;
unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume resume_fields)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate]
|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with (body:=panLang.Return (Var Global (strlit "journal_n"))) (rt:=One).
+ exists [];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn [evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl resume_fields u last rec ret Here Map Rec Ks Tail)
as(entry & final & out & At & Me & Ge & Fields & Upper & Body & End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|split;[|split;[|exact(conj Upper(conj Body End))]]]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 72 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 80 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 88 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->|[->| ->]]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))|exact(Fields 40 ltac:(lia))].
Qed.
Theorem creation_resume_marks {F} root (start s t:state 64 F) rec ret:
reached root start after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "out_start")m ->gas_cell entry rec 72=panSem.Word m) /\
(forall m,has_word s(strlit "out_size")m ->gas_cell entry rec 80=panSem.Word m) /\
(forall m,has_word s(strlit "contract_address")m ->gas_cell entry rec 88=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 \/k=40 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof. exact(creation_resume_marks_R(reached root start)(reached_closed root start fs_ok)s t rec ret). Qed.
End Qz241b.

Module Qz241c.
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
Import Qz241a Qz241b Qzdb Qz2b9 Qz3 Qz2a5 Qz1 Qz150 Qz17 Qz4ad Qzf5b Qz7e Qz50 Qz51 Qzeed Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem creation_start_site {F} root(start z t:state 64 F) m ca ev rec sp ret:
mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")(n2w 2) ->
scalar_locals z(strlit "csnap"::resume_args) ->
has_word z(strlit "child_mark")sp ->has_word z(strlit "out_start")(n2w 0) ->
has_word z(strlit "out_size")(n2w 0) ->has_word z(strlit "contract_address")ca ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
reached root start open_target z ->evaluate(open_target,z)=(Some(panSem.Return ret),t) ->
exists en opened child cr entry final out,
reached root start(function_body guestFn_frame_open)en /\state_frame en=state_frame z /\
has_word en(strlit "msg")m /\has_word en(strlit "kind")(n2w 2) /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals opened /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child /\frame_link entry cr ev rec(n2w 2)m /\
gas_cell entry cr 48=panSem.Word sp /\gas_cell entry cr 72=panSem.Word(n2w 0) /\
gas_cell entry cr 80=panSem.Word(n2w 0) /\gas_cell entry cr 88=panSem.Word ca /\
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final.
Proof.
intros M Cm Kind Sc Mark Off Sz Ca Ev Cur Reach Run.
destruct(creation_open_call root start z t m ret (proj1 M) Cm Kind Reach Run)
as(en & opened & frame & ready & Path & Msg & Tag & E & Open & After & B & L & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(frame_open_saved_link en opened ev rec(n2w 2)m frame (proj1 Me) Ee Ce Tag Msg Open)
as(child & cr & -> & Act & C & (Parent & Prev & K & Ptr)).
destruct(frame_open_record_cells en opened ev(n2w 2)m _ Me Ee (ex_intro _ rec Ce) Tag Msg Open)
as(c & r & [= <-] & _ & Cr & Gap & _).
rewrite C in Cr;injection Cr as <-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite B;exact(mapped_preserved _ _ _ _ Open Me)).
assert(Sr:scalar_locals ready(strlit "csnap"::resume_args))by(unfold scalar_locals,has_word;rewrite L;exact Sc).
destruct(creation_resume_marks root start ready t cr ret After Mr ltac:(rewrite G;exact C) Sr Rest)
as(entry & final & out & Site & Mp & Ge & Sp & O & S & A & Links & Other & Call & End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
split.
{ unfold frame_link.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->gas_cell entry cr j=gas_cell opened cr j).
{ intros j J;rewrite(Links j J);unfold gas_cell;now rewrite W. }
pose proof(Cells 0 (or_introl eq_refl))as Z;unfold gas_cell in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto. }
refine(conj(Sp sp _)(conj(O _ _)(conj(S _ _)(conj(A ca _)(conj _(conj Call End)))))).
- unfold has_word;now rewrite L.
- unfold has_word;now rewrite L.
- unfold has_word;now rewrite L.
- unfold has_word;now rewrite L.
- intros a H;rewrite(Other a H);now rewrite W.
Qed.
End Qz241c.

Module Qz241d.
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
Import Qz239f Qz22b1 Qz239b Qz3 Qz2f5 Qz2a5 Qz46 Qz1176 Qz17 Qz1957 Qz1a51 Qz5 Qz1181 Qz162 Qzde9 Qz889.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).





Lemma creation_entry_tables (pre opened entry:S) child bs pl rows n bo arr tx log builder msg fence first ca:
mapped pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
evaluate(function_body guestFn_frame_open,pre)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->
(forall a,w2n a<scratchStart ->memory entry a=memory pre a) ->
indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first ->
created_key pre bs tx msg fence first ca ->
switch_heap pre entry bs tx msg fence first /\
indexed_transfer_tables entry bs pl rows n bo arr tx log builder msg fence first /\
created_key entry bs tx msg fence first ca /\
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals pre)(strlit "journal").
Proof.
intros M D B Open G Low (R & Ix & Fld & Links) Key.
pose proof R as(hp & old & fresh & warm & Ptr & Al & Lim & _ & _ & _ & Size & High & Bs & _).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[C Check].
rewrite G,(run_keeps_key key _ C (function_body guestFn_frame_open,pre) (proj1 M) Check _ _ Open);reflexivity. }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a)by(intros;apply Low;lia).
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold heap_ptr_at;rewrite (K _ (or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _ (or_intror(or_introl eq_refl))).
- exact(K _ (or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(indexed_table_heap_frame pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(runtime_tables_heap_frame pre entry _ _ _ _ _ _ Rt D B K L)|split].
+ intros i I;apply L;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+ destruct Tables as(_ & _ & _ & Post);split;apply Post;cbn[Qz889.tx_rows List.In];tauto.
- split;[exact Tables|split].
+ refine(created_key_keep pre entry _ _ _ _ _ _ _ Key).
intros owns Rt;exact(runtime_tables_heap_frame pre entry _ _ _ _ _ _ Rt D B K L).
+ assert(Check:call_global_check (strlit "journal")(preserves_key (strlit "journal") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite G,(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check pre opened _ (proj1 M) Open);reflexivity.
Qed.
End Qz241d.

Module Qz241e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz437 Qz22 Qz1001 Qz60f Qz62f Qzf5b Qz7e Qz9ff Qz1a3 Qz5 Qz1d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.


Lemma creation_open_arenas input ctxt s0 k lower root d z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start root d ->reached root d open_target z ->
lower<=clock(snd(evaluate(root,d))) ->guest_arenas z.
Proof.
intros D start U P R Site Time.
pose proof(reached_return_time _ _ _ _ Site)as End.
destruct(evaluate(open_target,z))as[o last]eqn:Run;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct open_tables as(T1 & T2 & T3 & _).
refine(paired_source_arena open_call start z open_target lower T1 T2 eq_refl eq_refl T3
_ _ _ (declaration_base guestAst _ s0 D) U P eq_refl (reached_trans _ _ _ _ _ _ R Site) _).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
- lia.
Qed.
End Qz241e.

Module Qz241f.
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
Import Qzdb Qz3 Qz1 Qzd91 Qz150 Qz46 Qz2b2 Qze5 Qz17 Qzdc8 Qz2b4 Qzef7 Qzeed Qz4b7 Qzeba Qz5 Qz162 Qz5f.
Import Qz4ac Qz1c4b Qz13af Qz13ae Qz504.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Lemma creation_open_geometry (s opened entry:S) m ca ev rec child cr:
mapped s ->guest_arenas s ->empty_word s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->w2n m<=w2n ev ->gas_cell s m 32=panSem.Word ca ->
has_word s(strlit "msg")m ->has_word s(strlit "kind")(n2w 2) ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) ->
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\
gas_cell entry child 112=panSem.Word m /\gas_cell entry m 32=panSem.Word ca /\
(forall a,w2n m<=w2n a ->memory entry a=memory s a) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a) /\
(forall hp,heap_ptr_at s hp ->heap_ptr_at entry hp) /\
scratch_order(w2n cr)(globals entry) /\fresh_logs_above entry child (cr+n2w 103)%w.
Proof.
intros M (hp & fp & sp & (Hp & Fp & Sp) & Ord) Em Fr Ev Prev Ptr Room Before Target Msg Kind Open G C Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & Floor & Low & _).
assert(P:arena_pointers s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:continuation_word s)by(exists rec;exact Prev).
pose proof(returned_frame_open_length s opened ev m fp m _ _ M Ev Msg Fp Ptr Low (or_intror(N.le_refl _)) Room (load_cell_word s m 120) Open)as CodeRoom.
destruct(frame_open_separation s opened ev fp m _ (proj1 M) Ev Fp Ptr Floor Low Before Fr Open)as(c & [= <-] & Child & _).
pose proof(open_preserves_arenas s opened _ M (ex_intro _ hp(ex_intro _ fp(ex_intro _ m(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(load_cell_word s m 120)CodeRoom Open Post)
as(cc & rc & [= <-] & _ & Cur & Bottom & Gap & _).
rewrite G,Cur in C;injection C as <-.
destruct(frame_open_disjoint_memory s opened ev(n2w 2)m fp m _ _ _ _ M Ev Cont Kind Msg Fp Ptr Low
(or_intror(N.le_refl _))Room(load_cell_word s m 120)CodeRoom(load_cell_word s m 40)(load_cell_word s m 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Cell & _).
destruct(opening_heap_frame s opened ev (n2w 2) m hp fp m _ M Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ev Cont Kind Msg Open)as(Ho & Heap & _).
assert(Above:forall a,w2n child<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i & I & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(High:forall a,w2n m<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite Above by lia;exact(Preserve Em a A). }
refine(conj Child(conj Bottom(conj Gap(conj Cut(conj _(conj _(conj High(conj _ _)))))))).
- unfold gas_cell;rewrite Above;[exact Cell|rewrite frame_slot_offset by lia;lia].
- unfold gas_cell;rewrite High;[exact Target|rewrite frame_slot_offset by lia;lia].
- intros a A;rewrite Keep;[exact(Heap a A)|intros(i & I & ->);rewrite frame_slot_offset in A by lia;lia].
- split.
2:{ split.
- destruct(frame_open_operand_stack s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low
(or_intror(N.le_refl _))Room(load_cell_word s m 120)CodeRoom Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite G;exists fp0,sp0;auto.
- destruct(opened_child_handle_layout s opened ev(n2w 2)m fp m(ValWord child) M Ev Cont Kind Msg Fp Ptr
Floor Low ltac:(destruct Ord as(_ & _ & _ & _ & Ceiling & _);exact Ceiling) Open)
as(ch & cr0 & [= <-] & _ & C0 & _ & _ & Fresh).
rewrite Cur in C0;injection C0 as <-.
apply(fresh_log_fields_memory_frame opened entry child _ Child Fresh).
intros cell Later;apply Keep;intros(i & I & ->);rewrite !frame_slot_offset in Later by lia;lia. }
intros q H;unfold heap_ptr_at in *;rewrite Hp in H;injection H as <-;rewrite G;exact Ho.
Qed.
End Qz241f.

Module Qz2420.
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
Import Qz1cb5 Qz226c Qz2275 Qz1a59 Qz3 Qz1 Qz436 Qz1176 Qz1ebf Qz946 Qz60f Qz7e Qz51 Qz1a3 Qz5 Qz67b Qz1181 Qz1d Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem separated_creation_account input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call boot getter s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
Tables s ->has_word s(strlit "addr")ca ->separated_block_account_key bs ca ->
w2n sponge_frontier<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\preserves_reservations s t bs tx msg fence first /\
forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
pose proof(getter_relocation input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first ca
D Site U P Call Time Floor Addr Key I)as Rel.
enough(Tables t /\forall a,contained_word msg 176 a ->memory t a=memory s a)as(H & W).
{ exact(conj H(conj(fun X V=>proj1(Rel X V))W)). }
set(R:=fun u:S=>Tables u /\
forall a,contained_word msg 176 a ->memory u a=memory s a).
refine(returning_account_frame_k input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I(fun _ _=>eq_refl)) _ _ _ _ Call).
- intros u w Frame (L & Msg).
split;[exact(indexed_transfer_tables_same_data u w bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].

intros q In;rewrite(f_equal memory Frame:memory w=memory u);exact(Msg q In).
- intros u (((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next ((Live & Indexes & Ord & Links) & Msg) F.
split;[exact(indexed_table_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)|].

intros a In;rewrite <-Msg by exact In.
destruct Live as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Fits & Top & _).
destruct F as[Before _ _ _ _ _ _ _ Keep].
unfold heap_ptr_at in Ptr,Before;rewrite Before in Ptr;injection Ptr as <-.
apply Keep;unfold contained_word in In;lia.
- intros en last rv At Fr Ad (L & Msg) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(indexed_optional_key_message input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia) L Floor (Ad ca Addr) Key Opt)as(New & Words).
split;[exact New|].
intros a In;rewrite Words by exact In;exact(Msg a In).
Qed.
End Qz2420.

Module Qz2421.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qz2279 Qz22b1 Qz23fe Qz226b Qz1a59 Qz3 Qz1eb6 Qz1 Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz67b Qz1181 Qz9ec Qz6b7 Qz18f4 Qz1eb8.
Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Import Parameters.

Theorem creation_transfer_commit {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_account_commit_key tx sender \/created_key z bs tx msg fence first sender) ->
(separated_account_commit_key tx recipient \/created_key z bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\ preserves_reservations z t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory z a) /\ forall a,contained_word msg 176 a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout & Indexes & Floor & Links).
pose proof(transfer_table_bindings_at_reached en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_account_commit_key tx key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_commit_reads_its_address en z sender recipient (proj1 Map) Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key & Addr & [Sep|Own]).
- destruct(commit_with_message z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)
as(New & NewIndexes & NewFloor & NewLinks & High & Message).
pose proof(covered_account_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
split;[intros owns Rt;exact(proj1(proj2 Step owns Rt))|exact(conj High Message)].
- destruct(creation_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)
as(New & NewIndexes & NewFloor & NewLinks & Keep & High & Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))(conj Keep(conj High Message))).
Qed.
End Qz2421.

Module Qz2422.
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
Import Qz993 Qz2a0 Qz3 Qz1 Qz17 Qz1aa4 Qze93 Qz2ff Qz7e Qzf17 Qz50 Qz684 Qz2041 Qz1a3 Qzd6c Qz5 Qzf76 Qz6b0 Qz115f Qz1194.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Local Definition optional_tail_h:=after_account_mark(function_body guestFn_get_account_optional).
Theorem resident_optional_watched {F} root(start en result:state 64 F) target rv addr bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start(function_body guestFn_get_account_optional)en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->table_resident_key_at en tx 8 20 target ->
has_word en(strlit "addr")target ->scratchStart<=w2n addr ->returning_witness_read_cell root start addr ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->
memory result addr=memory en addr.
Proof.
intros Ms Visit R Phase Key Floor Witness Run.
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail_h en result rv eq_refl Run)as(after & Mark & Tail).
destruct(returning_transaction_mark_keeps_resident_key en after bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 target (or_introl eq_refl) ltac:(cbn;lia) M R Phase Key Mark)as(Ra & Next).
pose proof(transaction_read_mark_high en after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark addr Floor)as H1.
pose proof(transaction_read_mark_layout en after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")setter_layout_keys)by(unfold setter_layout_keys;cbn[List.map List.In];tauto).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call en after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Key).
assert(AtTail:reached(function_body guestFn_get_account_optional)en optional_tail_h after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(optional_mark_branches _ _ after result target rv AtTail (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- rewrite <-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(returning_transaction_mark_keeps_resident_key m z bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 target (or_introl eq_refl) ltac:(cbn;lia) M2 Rm
(table_resident_key_frame after m tx 8 20 target Fm Next) K2 Write)as(Rz & _).
pose proof(transaction_read_mark_high m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write addr Floor)as H2.
pose proof(transaction_read_mark_layout m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write)as G2.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(returning_block_lookup_high root start z last target v addr bs pl rows n bo arr tx log builder msg fence first
Ms (Qz1a3.reached_trans _ _ _ _ _ _ Visit Where) Rz K3 Floor Witness Read)as Hb.
rewrite <-H1;change(memory(state_frame result)addr=memory(state_frame after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qz2422.

Module Qz2423.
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
Import Qz1cb5 Qz2f9 Qz22b1 Qz2422 Qz3 Qz1 Qz1ec5 Qz1ebf Qz17 Qz946 Qz1aa4 Qz195 Qz19d Qzeb5 Qz7e Qza12 Qz2041 Qz5 Qz1181 Qzae9 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem creation_getter_watched input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall key,separated_block_account_key bs key \/created_key s bs tx msg fence first key ->
has_word s(strlit "addr")key ->scratchStart<=w2n addr ->
returning_witness_read_cell (function_body guestFn_get_account) s addr ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros D start Root M Tbl key Range Ka Floor Witness Run.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Cs.
destruct(reached_optional_return_high input ctxt s0 k s t ret D Root Run)as(args & ls & result & z & A & L & Get & HighK).
pose proof Run as Run1;rewrite get_account_shape in Run1.
assert(R0:reached(function_body guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If empty_sender_test empty_sender_call panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-get_account_shape;exact(reached_root _ _)).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs & b & ls1 & rt & v & mid & last & A1 & L1 & Visit & Get1 & _ & _ & _).
rewrite A in A1;injection A1 as <-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0 & -> & Lm & _).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
assert(Key:has_word en(strlit "addr")key)by(unfold has_word,en;cbn[set_locals locals];exact Lm).
pose proof(indexed_transfer_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tbl)as Ren.
rewrite(HighK addr Floor).
destruct Range as[Sep|Own].
- exact(returning_optional_account_high _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first
M Visit (proj1 Ren) (indexed_account_phase en _ _ _ _ _ _ _ _ _ _ _ _ key Ren Sep) Key Floor Witness Get).
- destruct(created_key_reads s bs tx msg fence first key Own (proj1(proj2 Tbl)))as(Tx & _).
exact(resident_optional_watched _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first
M Visit (proj1 Ren) (table_resident_key_frame s en tx 8 20 key eq_refl Tx) Key Floor Witness Get).
Qed.
End Qz2423.

Module Qz2424.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz22b1 Qz2401 Qz2420 Qz2421 Qz2222 Qz1a59 Qz3 Qz1eb6 Qz1 Qz12c7 Qz16f4 Qz436 Qz22 Qz1176 Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz1ec6 Qz2ff Qz60f Qz945 Qz19d Qz7e Qz1a3 Qz5 Qz67b Qz1181 Qz1d Qz9ec Qz6b7 Qzde9 Qz1a2 Qz1ec3.
Import Qz2423 Qz1aa4.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Theorem creation_move input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start move en ->R en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/created_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
R fin /\preserves_reservations en fin bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->returning_witness_read_cell move en a ->memory fin a=memory en a) /\
forall a,contained_word msg 176 a ->memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\preserves_reservations en x bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->returning_witness_read_cell move en a ->memory x a=memory en a) /\
forall a,contained_word msg 176 a ->memory x a=memory en a).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
apply(returning_transfer_observed en fin P value M (conj Live(conj(fun _ V=>V)(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Own & Hi & Word);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ split;[intros X V;exact(proj1(relocation_data x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
split;[intros a H W;rewrite(f_equal fst Same:memory y=memory x);exact(Hi a H W)|].
intros a Cell;rewrite(f_equal fst Same:memory y=memory x);exact(Word a Cell).
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Floor & Links) & Own & Hi & Word) Frame Upper _ _;split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ split;[intros X V;exact(proj1(relocation_heap x y bs tx msg fence first hp top Frame X(Own X V)))|].
split;[intros a H W;rewrite(Upper a H);exact(Hi a H W)|].
intros a Cell;destruct Tables as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & End & Limit & _).
pose proof(heap_fold x hp h (table_heap_before _ _ _ _ Frame) Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame a);[exact(Word a Cell)|unfold contained_word in Cell;lia].
- intros site args Here x body ls rt r y At (Tables & Own & Hi & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:preserves_reservations en z bs tx msg fence first).
{ intros X V;exact(preserve_reservations_frame x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_block_account_key bs key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\preserves_reservations z y bs tx msg fence first /\
forall a,contained_word msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(separated_creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New & Keep & Words).
split;[exact New|split;[exact(preserve_reservations_trans en z y _ _ _ _ _ Oz Keep)|]].
split.
{ intros a H W.
assert(Wz:returning_witness_read_cell account z a).
{ intros w u val Path Read;exact(W w u val(reached_trans _ _ _ _ _ _ Seen Path) Read). }
refine(eq_trans _ (Hi a H W)).
change(memory y a=memory z a).
pose proof(creation_getter_watched input ctxt initial k z y v a bs pl rows n bo arr tx log builder msg fence first
D Visit (path_mapped _ _ _ _ M Seen) Tz)as Watched.
exact(Watched key Safe Addr H Wz Run). }
intros a Cell;exact(eq_trans(Words a Cell)(Word a Cell)).
- intros u last rv Seen (Ready & Own & Hi & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ Own K)]. }
destruct(creation_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Keep & Upper & Words).
split;[exact New|split;[exact(preserve_reservations_trans en u last _ _ _ _ _ Own Keep)|]].
split;[intros a H W;exact(eq_trans(Upper a H)(Hi a H W))|].
intros a Cell;exact(eq_trans(Words a Cell)(Word a Cell)).
Qed.
End Qz2424.

Module Qz2425.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e66 Qz1f46 Qz239f Qz22b1 Qz2424 Qz1f47 Qz1a59 Qz2272 Qz1502 Qzd59 Qzdb Qz3 Qz2f5 Qz437 Qz12c7 Qz46 Qze5 Qzdf8 Qz46b Qzd8a Qz22 Qz99a Qz1ebf Qzd57 Qzd06 Qzced Qz99b Qz45b Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz2e4 Qz9e5 Qz945 Qz2ee Qz1ec8 Qz19d Qz31f Qz1db0 Qz7e Qz1a3 Qz5 Qz67b Qz1181 Qz1d Qz9ec Qz6b7 Qz889.
Import Qz1aa4.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem creation_transfer_switch input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/created_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder anchor fence first /\
switch_heap en t bs tx anchor fence first /\
(forall a,scratchStart<=w2n a ->returning_witness_read_cell move (set_locals ls(dec_clock s)) a ->memory t a=memory s a).
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f46.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(buf & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.Qz1f47.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(prologue_transfer_addresses en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(scalar_frame_access en ev 112 Me Fr ltac:(lia) eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(quiet_call_finishes_as_return s t (strlit "move_ether") args move ls rt outcome (proj1 Ms)
ltac:(vm_compute;reflexivity) Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(indexed_transfer_tables_same_data en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit) Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(transfer_data en m block tx anchor fence first Same Dom (reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,separated_block_account_key block key \/created_key en block tx anchor fence first key ->
separated_block_account_key block key \/created_key m block tx anchor fence first key).
{ intros key [K|K];[now left|right;exact(created_key_keep en m _ _ _ _ _ _ Preserve K)]. }
destruct(creation_move input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient (Lift _ SR)
(Lift _ RR) Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0))as(Tables & Keep & High & Words).
split;[exact Tables|split;[|exact High]].
split;[exact(preserve_reservations_trans en m t _ _ _ _ _ Preserve Keep)|].
split.
- intros i I.
assert(Cell:contained_word anchor 176 (anchor+n2w i)%w).
{ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia. }
unfold gas_cell;rewrite <-(f_equal fst Same:memory m=memory en).
exact(Words _ Cell).
- destruct Tables as(_ & _ & _ & Fields).
split;apply Fields;cbn[Qz889.tx_rows List.In];tauto.
Qed.
End Qz2425.

Module Qz2426.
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
Import Qz239f Qz22b1 Qz2425 Qz23e8 Qz23e2 Qz23e5 Qz23e4 Qz1a59 Qzd62 Qzdb Qz3 Qz4ac Qz1247 Qz12c7 Qz13ae Qz46 Qze5 Qzd8a Qz22 Qz1ebf Qz2f0 Qz17 Qz946 Qz2ff Qz60f Qz1ec9 Qz19d Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).




Lemma creation_child_heap input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body guestFn_frame_start)entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
separated_block_account_key bs sender ->created_key entry bs tx msg fence first recipient ->
Ready final.
Proof.
intros D start U P R Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(paid_start_post pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(created_key_keep entry p _ _ _ _ _ _ (preserve_reservations_frame entry p _ _ _ _ _ E) C)as Key.
pose proof(creation_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (or_introl A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
refine(paid_prologue_writers pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ Seed Body Flow Cut _
(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qz2426.

Module Qz2427.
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
Import Qz22b1 Qz2425 Qz23dc Qz1a59 Qzdb Qz3 Qz2f5 Qz4ac Qz1247 Qz2cb Qz12c7 Qz13cc Qz13cd Qz13ae Qz46 Qze5 Qzd8a Qz22 Qz1b8a Qz1ebf Qz2f0 Qz45b Qz17 Qz946 Qz1b89 Qz2ff Qz60f Qz4b3 Qz1b82 Qz2ee Qz1ec9 Qz19d Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz1ce6 Qzd8b Qz1b24 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Even if a precompile has run and marked the new frame done, the
   suspended frames and the links of the active record are observable. *)
Lemma creation_start_links input ctxt s0 k lower (s t:S) child cr msg out
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
unpaired_releases_from Qz1d.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1d.entry_call (set_clock k s0) lower ->
lower<=clock t ->
reached Qz1d.entry_call (set_clock k s0)(function_body guestFn_frame_start)s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell s child 112=panSem.Word msg ->scratch_order(w2n cr)(globals s) ->
fresh_logs_above s child (cr+n2w 103)%w ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
gas_cell s msg 16=panSem.Word sender ->gas_cell s msg 32=panSem.Word recipient ->
separated_block_account_key bs sender ->created_key s bs tx anchor fence first recipient ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return out),t) ->
active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
(forall a,observed_link child cr a ->memory t a=memory s a) /\
(forall i,i=72 \/i=80 ->gas_cell t cr i=gas_cell s cr i) /\
gas_cell t child 112=gas_cell s child 112.
Proof.
intros D U P Time R Ev Cur Fr Lo Gap Ptr Order Fresh Tables Journal From To Sep Key Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D R (or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Protect:forall a,w2n cr<=w2n a ->(w2n a<=w2n cr+103 \/w2n child<=w2n a) ->
precompile_observed_cell_lh child a ->
forall en z r,reached(function_body guestFn_frame_start)s prologue en ->
state_frame en=state_frame s ->evaluate(prologue,en)=(r,z) ->finish_or_error r ->
memory z a=memory en a).
{ intros a Low Band Obs en z r Rp Frame Body Flow.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=reached_trans _ _ _ _ _ _ R Rp).
assert(Ce:code en=guest_table)by exact(path_code _ _ (proj1 M) _ _ Rp).
assert(Even:active_child en child)by(change(active_child(state_frame en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite frame_slot_offset by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z r child (cr+n2w 103)%w a lower D
Site Even Fr _ ltac:(lia) ltac:(lia) Above ltac:(lia) Body Flow ltac:(lia) _ _).
- change(fresh_logs_above(state_frame en)child (cr+n2w 103)%w);rewrite Frame;exact Fresh.
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
assert(G:globals en=globals s)by exact(f_equal globals Frame).
assert(W:forall b i,gas_cell en b i=gas_cell s b i)by(intros;unfold gas_cell;now rewrite(f_equal memory Frame:memory en=memory s)).
pose proof(indexed_transfer_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Frame)(f_equal memaddrs Frame)(f_equal be Frame)Tables)as Te.
pose proof(created_key_keep s en _ _ _ _ _ _ (preserve_reservations_frame s en _ _ _ _ _ Frame) Key)as Ke.
destruct(creation_transfer_switch input ctxt s0 k lower en r z child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient
D U P Site Body ltac:(lia) Even Fr (eq_trans(W _ _)Ptr) Te ltac:(rewrite G;exact Journal)
(eq_trans(W _ _)From) (eq_trans(W _ _)To) (or_introl Sep) (or_intror Ke) site x args b ls rt At Call Entry o y Eval Good)as(_ & _ & Keep).
assert(Hi:w2n cr<=w2n w)by(destruct Later as[->|H];lia).
refine(Keep w ltac:(lia) _).
intros u v rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Call Entry)as Path.
pose proof(path_code _ _ Ce _ _ At)as Cx.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body x _ _ _ _ _ Cx Entry);reflexivity).
rewrite B in Path.
pose proof(reached_trans _ _ _ _ _ _ Path Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k en u v rv w lower D U P
(N.le_trans _ _ _ ltac:(exact(N.le_trans _ _ _ Time T)) (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Site Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=guest_table)by exact(path_code _ _ Ce _ _ AtY).
assert(Target:b=precompile_dispatch)by(rewrite(Qz1247.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(initialized_dispatch_keeps_observed_cell_lh input ctxt s0 k site y args ls rt child a o v D
(Qz1a3.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(modexp_division_frame a Above)Eval Good). }
assert(Watch:forall a,observed_link child cr a ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
assert(B:w2n cr<=w2n a /\ (w2n a<=w2n cr+103 \/w2n child<=w2n a)).
{ destruct(proj1 A)as[(i & I & ->)|Hi];[rewrite frame_slot_offset by lia|];lia. }
refine(startup_protected_cell s t child cr a out M Em Ev Cur Fr Gap _
(Protect a (proj1 B)(proj2 B)(or_introl(or_introl(observation_outside child cr a Gap (proj1 A))))) Run).
split;[|exact(proj2 A)];intros i I.
apply separated_live_slot;[exact(observation_outside child cr a Gap (proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(startup_active_child s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(startup_protected_cell s t child cr (cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply(f_equal (@w2n 64))in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia.
* intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ apply Protect;[rewrite frame_slot_offset by lia;lia|rewrite frame_slot_offset by lia;lia|].
left;left;left;rewrite frame_slot_offset by lia;lia.
- refine(proj2(startup_protected_cell s t child cr (child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
* intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ apply Protect;[rewrite frame_slot_offset by lia;lia|rewrite frame_slot_offset by lia;lia|].
right;exists 112;auto. }
refine(proj1(Watch (cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz2427.

Module Qz2428.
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
Import Qz239c Qz2388 Qz2387 Qzdb Qz13cd Qz150 Qz46 Qze5 Qz2e3 Qzd8a Qz39b Qz13a3 Qz843 Qz5 Qz2cd Qz1217.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma creation_active (s entry t:S) ev rec tail root stack child cr m sp:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
frame_record ev ->w2n rec+104<=w2n ev ->log_between s ev rec ->
w2n sp<=w2n rec ->w2n cr+104<=w2n child ->
(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->
active_child t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->
frame_link entry cr ev rec(n2w 2)m ->
gas_cell entry cr 48=panSem.Word sp ->gas_cell entry cr 80=panSem.Word(n2w 0) ->
(forall a,observed_link child cr a ->memory t a=memory entry a) ->
(forall i,i=72 \/i=80 ->gas_cell t cr i=gas_cell entry cr i) ->
upper_switch s t ev rec /\current_chain t child cr ((ev,rec)::tail) /\
frame_link t cr ev rec(n2w 2)m /\
(gas_cell s ev 216=panSem.Word(n2w 0) ->holds(suspended_output ev cr)(memory t)).
Proof.
intros Chain Nest Fr Gap Log Cap Fit High Ev Cur (Parent & Prev & Tag & Msg) Mark Zero Seen Extra.
assert(Up:upper_switch s t ev rec).
{ apply(message_upper s t ev rec sp Fr Gap Cap Log);intros;apply High;assumption. }
assert(Watch:forall i,i<64 ->i<>32 ->gas_cell t cr i=gas_cell entry cr i).
{ intros i Small Diff;apply Seen.
split;[left;exists i;auto|].
intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt child);lia);lia. }
assert(Link:frame_link t cr ev rec(n2w 2)m).
{ pose proof(Watch 0 ltac:(lia) ltac:(lia))as Base;unfold gas_cell in Base;rewrite !(proj1 WORD_ADD_0)in Base.
unfold frame_link;rewrite Base,!Watch by lia;auto. }
split;[exact Up|split].
- refine(conj Ev(conj Cur _)).
refine(spill_child _ _ _ ev rec (n2w 2) m _ _ _ (upper_spill s t ev rec tail root stack Chain Nest Up)).
+ discriminate.
+ exact Link.
- split;[exact Link|].
intro Cleared.
split.
+ rewrite High;[exact Cleared|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split.
* rewrite <-(Watch 48 ltac:(lia) ltac:(lia))in Mark.
unfold load_table;unfold gas_cell in Mark;rewrite Mark;change(w2n sp<=w2n ev);lia.
* left;rewrite <-(Extra 80 (or_intror eq_refl))in Zero.
unfold load_table;unfold gas_cell in Zero;rewrite Zero;reflexivity.
Qed.
End Qz2428.

Module Qz2429.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz239f Qz1a59 Qzdb Qz46 Qzdf8 Qz7e Qz1a51 Qz5 Qz67b Qz1181 Qz1c8.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The scratch allocation ends above the anchor message. The guard
   writes below scratch only through the reserved-table interface. *)
Lemma creation_guard_heap (a en z t:S) root site bs pl rows n bo arr tx log builder msg fence first m (fp sp:word 64):
reached root a site en ->
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first ->
globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory en q=memory a q) ->
preserves_reservations en z bs tx msg fence first ->
(forall q,contained_word msg 176 q ->memory z q=memory en q) ->
switch_heap z t bs tx msg fence first ->
switch_heap a t bs tx msg fence first.
Proof.
intros Path ((hp & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _) & _) Gl Low Outside Keep Words (Pres & Msg & Links).
change(w2n hp<=scratchStart)in Cap.
split.
- intros owns R;apply Pres,Keep.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ Path)
(reached_byte_order _ _ _ _ Path) _ _).
+ intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+ intros q Small;apply Outside;left;lia.
- split;[|exact Links].
intros i I;rewrite Msg by exact I;unfold gas_cell.
assert(Small:i<=160)by(cbn in I;lia).
assert(B:w2n(msg+n2w i)%w=w2n msg+i)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
rewrite Words by(unfold contained_word;lia);apply Outside;left;lia.
Qed.
End Qz2429.

Module Qz242a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23fb Qzdb Qz13be Qz13ce Qz46 Qz2b2 Qze5 Qzd8a Qz843 Qz5.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma guarded_creation_stack (s en t:S) ev rec m fp:
frame_record ev ->w2n rec+104<=w2n ev ->
globals en=globals s |+ (strlit "scratch_ptr",ValWord m) ->
creation_keys en t ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n m ->w2n m<=w2n rec ->
(forall q,w2n rec<=w2n q ->memory t q=memory s q) ->
executing_stack_state s ev rec ->executing_stack_state t ev rec.
Proof.
intros(_ & Roof & _) Gap Gl Keys Mem Low Hi Keep ((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gev:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev"))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gcur:FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont"))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gemp:FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty"))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gsp:FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[reflexivity|cbn;tauto]).
assert(Gfp:FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Mem|cbn;tauto]).
split;[|split].
- split;[unfold active_child;now rewrite Gev|split;[now rewrite Gcur|split;[unfold empty_word in *;now rewrite Gemp|]]].
destruct Stack as(base & h & cap & old & top & A & H & P & R & D & L & Fit & _ & F & Bot & _).
rewrite Mem in F;injection F as <-.
exists base,h,cap,fp,m;rewrite !Upper by lia.
repeat first [assumption|split|lia].
- destruct Bank as(base & cap & top & A & H & _ & _ & Fit).
exists base,cap,m;rewrite !Upper by lia;exact(conj A(conj H(conj Gsp(conj Hi Fit)))).
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold active_child in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold active_child;rewrite Gev,Gcur;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Small;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold load_table in *.
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !K by lia.
Qed.
End Qz242a.

Module Qz242b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23f6 Qz235d Qz22b1 Qz23fa Qz23fb Qz2418 Qz23f9 Qz2415 Qz23f8 Qz1a59 Qz1f41 Qzd62 Qzdb Qz2b9 Qz1 Qz436 Qz1bf Qz46 Qz1cb1 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qzf5b Qz7e Qz50 Qz1a3 Qz5 Qz67b Qz1181 Qz1d.
Import Qz2419 Qz241c Qz3 Qz22 Qz150 Qzeed Qz13ce Qz51.
Import Qz241d Qz241e Qz241f Qz239f Qze5 Qz5f Qz2b2 Qz162 Qz1c8 Qzdf8.
Import Qz2426 Qz2404 Qz23e2 Qzd59 Qz9ff Qz13ae Qz4ac Qz1ebf.
Import Qz2427 Qz13cd Qzd8a.
Import Qz2428 Qz2388 Qz2387 Qz1d6a Qz13a3 Qz2e3 Qz39b Qz1217 Qz23ef Qz23e5.
Import Qz2407 Qz2315 Qz2429.
Import Qz242a Qz889.
Import Qz230d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).


Theorem creation_dispatch_start input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o m,
creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
creation_locals en z /\creation_keys en z /\has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
has_word z(strlit "contract_address")ca /\scalar_locals z(strlit "csnap"::resume_args) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\gas_cell z m 32=panSem.Word ca /\
reached frame_dispatch_call d create_guard z /\
Tables z /\Key z ca /\preserves_reservations en z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory en a) /\
state_frame t=state_frame last /\
((exists x,r=Some(Exception(strlit "EvmErr")x) /\state_frame t=state_frame z /\launcher_state bs tx msg fence first t) \/
(exists v depth w ev rec sp,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\
gas_cell z m 128=panSem.Word depth /\w2n depth<=1024 /\
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
has_word z(strlit "child_mark")sp /\
exists open_en opened child cr entry final out,
(paid_heap_at z bs pl rows n bo arr tx log builder msg fence first final /\
Key final ca /\paid_heap_at z bs pl rows n bo arr tx log builder msg fence first t /\Key t ca /\
(exists a,reached(creation_body second)h (nonce_tail false)a /\
executing_stack_state a ev rec /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
(forall q,w2n sp<=w2n q ->memory t q=memory a q) /\
launcher_state bs tx msg fence first a /\switch_heap a t bs tx msg fence first /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
upper_switch a t ev rec /\current_chain t child cr ((ev,rec)::tail) /\
frame_link t cr ev rec(n2w 2)m /\holds(suspended_output ev cr)(memory t) /\
saved_callers bs tx msg fence first t)) /\
active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
gas_cell t child 112=panSem.Word m /\gas_cell t m 32=panSem.Word ca /\
(forall a,observed_link child cr a ->memory t a=memory entry a) /\
(forall i,i=72 \/i=80 ->gas_cell t cr i=gas_cell entry cr i) /\
(forall a,w2n m<=w2n a ->memory t a=memory z a) /\
scratch_order(w2n cr)(globals entry) /\fresh_logs_above entry child (cr+n2w 103)%w) /\
(frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\
gas_cell entry child 112=panSem.Word m /\gas_cell entry m 32=panSem.Word ca /\
(forall a,w2n m<=w2n a ->memory entry a=memory z a) /\
(forall a,w2n a<scratchStart ->memory entry a=memory z a) /\
(forall hp,heap_ptr_at z hp ->heap_ptr_at entry hp) /\
switch_heap z entry bs tx msg fence first /\Tables entry /\Key entry ca /\
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals z)(strlit "journal")) /\
reached frame_dispatch_call d(function_body guestFn_frame_open)open_en /\state_frame open_en=state_frame z /\
has_word open_en(strlit "msg")m /\has_word open_en(strlit "kind")(n2w 2) /\
evaluate(function_body guestFn_frame_open,open_en)=(Some(panSem.Return(ValWord child)),opened) /\
reached frame_dispatch_call d(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals opened /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child /\frame_link entry cr ev rec(n2w 2)m /\
gas_cell entry cr 48=panSem.Word sp /\gas_cell entry cr 72=panSem.Word(n2w 0) /\
gas_cell entry cr 80=panSem.Word(n2w 0) /\gas_cell entry cr 88=panSem.Word ca /\
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final)).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(creation_opening s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & m & Init & Loc & Keys & Cm & Kind & Ca & Sc & Ptr & Low & Bound &
High & Target & Guard & Tbl & K & Keep & Words & Back & Cases).
exists en,ca,z,last,o,m.
refine(conj Init(conj Loc(conj Keys(conj Cm(conj Kind(conj Ca(conj Sc _))))))).
refine(conj Ptr(conj Low(conj Bound(conj High(conj Target(conj Guard _)))))).
refine(conj Tbl(conj K(conj Keep(conj Words(conj Back _))))).
destruct Cases as[(x & R & Err & Same)|(v & depth & w & R & Ret & Cell & Depth & Reach & Eval)].
- left;exists x;refine(conj(eq_trans R Err)(conj(eq_trans Back Same)_)).
refine(launcher_same bs tx msg fence first z t (eq_trans Back Same) _).
destruct Init as(a & ev & rec & sender & sp & fp & m0 & fin & _ & _ & _ & Earlier & ToEn & _ & _ &
Msg0 & _ & _ & _ & _ & _ & _ & _ & FpLow & Ord & Room & Parent & Gl &
_ & _ & _ & _ & Outside & Fr & Sep & Stack & Ta & _ & _ & _ & OldSp & FpAt & Resume & _).
assert(Ptr0:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m0))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
rewrite Keys in Ptr by(cbn[frame_keys List.map List.In];auto 8).
rewrite Ptr in Ptr0;injection Ptr0 as <-.
destruct(executing_scratch_ptr a ev rec Stack)as(top & TopPtr & _ & Cap).
rewrite OldSp in TopPtr;injection TopPtr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite High by lia;apply Outside;right;lia. }
refine(Resume z (guarded_creation_stack a en z ev rec m fp Fr Sep Gl Keys FpAt Ord ltac:(lia) Hi Stack) Hi _).
refine(creation_guard_heap a en z z _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp
ToEn Ta Gl FpLow Outside Keep Words _).
split;[intros owns T;exact T|split;[intros;reflexivity|]].
destruct Tbl as(_ & _ & _ & Fields);split;apply Fields;cbn[Qz889.tx_rows List.In];tauto.
- right.
pose proof Init as(a & ev & rec & sender & sp & fp & m0 & fin & _ & _ & _ & Earlier & ToEn & _ & _ &
_ & _ & _ & Mark & _ & Off & Size & _ & FpLow & _ & Room & Parent & Gl &
From & _ & _ & _ & Outside & Fr & Sep & Stack & Ta & Sender & _ & _ & OldSp & FpAt & Family).
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
destruct(executing_scratch_ptr a ev rec Stack)as(top & TopPtr & _ & Cap).
rewrite OldSp in TopPtr;injection TopPtr as <-.
assert(Ez:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev. }
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur. }
assert(Args:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I H;unfold has_word;rewrite(proj2 Loc)by auto;exact H. }
pose proof(Args (strlit "child_mark") _ ltac:(left;reflexivity) Mark)as Sp.
exists v,depth,w,ev,rec,sp.
refine(conj R(conj Ret(conj Cell(conj Depth(conj Ez(conj Cz(conj Sp _))))))).
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Top Site) Reach)as Mz.
rewrite Ret in Eval.
destruct(creation_start_site frame_dispatch_call d z last m ca ev rec sp v Mz Cm Kind Sc Sp
(Args (strlit "out_start") _ ltac:(cbn[resume_args List.map List.In];auto 8) Off)
(Args (strlit "out_size") _ ltac:(cbn[resume_args List.map List.In];auto 8) Size) Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Facts).
exists op,opened,child,cr,entry,final,out.
rewrite <-and_assoc;split.
2: rewrite(f_equal (@memory_globals _) Back:memory_globals t=memory_globals last);exact Facts.
destruct Facts as(Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ & Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Empty:empty_word z).
{ exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em. }
assert(Ident:m=m0).
{ rewrite Keys in Ptr by(cbn[frame_keys List.map List.In];auto 8).
rewrite Gl,FLOOKUP_UPDATE in Ptr;cbn in Ptr;injection Ptr as ->;reflexivity. }
subst m0.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact Target) Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(creation_frame_tables bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:switch_heap z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns (preserve_reservations_frame z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold gas_cell;now rewrite Me. }
split.
2:{ refine(conj Fc(conj Bottom(conj Gap(conj Cut(conj Link(conj To(conj Upper(conj Lower(conj Hp _))))))))).
exact(conj Sw(conj Te(conj Ke J))). }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Guard (proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper,High by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
pose proof(creation_child_heap z bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower entry final child cr m sender ca out
D U P (reached_trans _ _ _ _ _ _ Site At) Call TimeE
(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor)
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To Sender Ke)as Post.
destruct(creation_start_links input ctxt s0 k lower entry final child cr m out
bs pl rows n bo arr tx log builder msg fence first sender ca D U P TimeE
(reached_trans _ _ _ _ _ _ Site At) Act C Fc Bottom Gap Link Order Fresh Te Journal Sent To Sender Ke Call)
as(Active & Continuation & Watch & Extra & ChildMsg).
pose proof(eq_trans (f_equal (@memory_globals _) Back:memory_globals t=memory_globals last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(Above:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite frame_slot_offset in I by lia;lia. }
split;[exact Post|split;[exact(created_key_keep z final _ _ _ _ _ _ (proj1(proj2 Post)) K)|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
assert(Dt:memaddrs t=memaddrs final).
{ rewrite(f_equal memaddrs Back:memaddrs t=memaddrs last),Dl,Df,
(reached_domain _ _ _ _ At),(reached_domain _ _ _ _ Reach);reflexivity. }
assert(Bt:be t=be final).
{ rewrite(f_equal be Back:be t=be last),Bl,Bf,
(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Reach);reflexivity. }
pose proof(paid_heap_data z bs pl rows n bo arr tx log builder msg fence first final t Exit Dt Bt Post)as Pt.
split;[exact Pt|split;[exact(created_key_keep z t _ _ _ _ _ _ (proj1(proj2 Pt)) K)|]].
split.
{ assert(H:forall q,w2n sp<=w2n q ->memory t q=memory a q).
{ intros q I;rewrite Above,High by lia;apply Outside;right;exact I. }
exists a;refine(conj Earlier(conj Stack(conj Room(conj Cap(conj H _))))).
destruct Family as(_ & Launch & Log & Zero & tail & root & stack & Chain & Nest & Save).
split;[exact Launch|].
pose proof(creation_guard_heap a en z t _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp
ToEn Ta Gl FpLow Outside Keep Words (proj2 Pt))as GuardHeap.
split;[exact GuardHeap|].
exists tail,root,stack;split;[exact Chain|split;[exact Nest|]].
enough (Done:upper_switch a t ev rec /\current_chain t child cr ((ev,rec)::tail) /\
frame_link t cr ev rec(n2w 2)m /\
(gas_cell a ev 216=panSem.Word(n2w 0) ->holds(suspended_output ev cr)(memory t))).
{ destruct Done as(Up & Ch & Lk & Out);destruct GuardHeap as(Reserv & MsgKeep & _).
exact(conj Up(conj Ch(conj Lk(conj(Out Zero)(Save t child cr Ch Up Reserv MsgKeep (Out Zero)))))). }
refine(creation_active a entry t ev rec tail root stack child cr m sp Chain Nest Fr Sep Log Cap Gap H
_ _ Record SavedMark Output _ _).
- unfold active_child;rewrite(f_equal snd Exit:globals t=globals final);exact Active.
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- now rewrite Memory.
- unfold gas_cell;rewrite Memory;exact Extra. }
unfold active_child;rewrite(f_equal snd Exit:globals t=globals final).
split;[exact Active|split;[exact Continuation|]].
split;[unfold gas_cell;rewrite Memory;exact(eq_trans ChildMsg Link)|].
split;[unfold gas_cell;rewrite Above;[exact Target|rewrite frame_slot_offset by lia;lia]|].
split;[now rewrite Memory|split;[unfold gas_cell;rewrite Memory;exact Extra|]].
exact(conj Above(conj Order Fresh)).
Qed.
End Entry.
End Qz242b.

Module Qz242c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz239f Qz23f6 Qz235d Qz22b1 Qz242b Qz231f Qz2315 Qz23ef Qz1f41 Qz2387 Qzd62 Qzdb Qz3 Qz436 Qz150 Qz1bf Qz46 Qz1c5 Qz2e3 Qz22 Qz39b Qz1ebf Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz1217.
Import Qz230d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).


(* The first failure of the separated target invariant requires a real
   child. Its address remains readable through the owned heap region. *)
Definition created_switch (h t:S) second (r:option(result 64)):Prop:=
exists v a ev rec tail root stack child cr m ca,
r=Some(panSem.Return v) /\
reached(creation_body second)h (nonce_tail false)a /\
launcher_state bs tx msg fence first a /\
current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
upper_switch a t ev rec /\switch_heap a t bs tx msg fence first /\
current_chain t child cr ((ev,rec)::tail) /\
frame_link t cr ev rec(n2w 2)m /\holds(suspended_output ev cr)(memory t) /\
gas_cell t child 112=panSem.Word m /\gas_cell t m 32=panSem.Word ca /\
w2n child+280<=w2n(m+n2w 32)%w /\
Tables t /\Key t ca /\~separated_block_account_key bs ca /\saved_callers bs tx msg fence first t.

Theorem creation_success input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
~launcher_state bs tx msg fence first t ->mapped h ->after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
created_switch h t second r.
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After Lost M Loss.
destruct(creation_dispatch_start s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & m & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound &
_ & _ & _ & _ & _ & _ & _ & _ & [(ex & _ & _ & L)|
(v & depth & w & ev & rec & sp & R & _ & _ & _ & _ & _ & _ &
open_en & opened & child & cr & entry & final & out &
(_ & _ & (Tb & _) & K &
(a & Earlier & _ & _ & _ & _ & Launch & Heap & tail & root & stack & Chain & Nest & Up & Ch & Link & Output & Saved) &
_ & _ & Child & Target & _) & (_ & _ & _ & Room & _) & _)]).
- contradiction.
- exists w,a,ev,rec,tail,root,stack,child,cr,m,ca.
refine(conj R(conj Earlier(conj Launch(conj Chain(conj Nest(conj Up(conj Heap(conj Ch _)))))))).
refine(conj Link(conj Output(conj Child(conj Target(conj _ (conj Tb(conj K _))))))).
+ rewrite frame_slot_offset by lia;lia.
+ exact(conj(created_key_in_heap t bs tx msg fence first ca K) Saved).
Qed.

Definition created_residual op (h t:S) r:Prop:=
after_residual s bs pl rows n bo arr tx log buf address msg fence first lo op h t r /\
((op=240 /\created_switch h t false r) \/ (op=245 /\created_switch h t true r)).

Theorem successful_handler input ctxt s0 k sys lower kb y:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
launch_handler s y (after_residual s bs pl rows n bo arr tx log buf address msg fence first lo) ->
launch_handler s y created_residual.
Proof.
intros D start main Sys Iter U P Time Floor Layout SK Before After
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & Case & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj Case _) End))))))))).
destruct Case as(_ & Lost & Cases).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as Clock.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Path)as Mh.
destruct Cases as[(Op & Loss)|(Op & Loss)];rewrite Op in Path.
- left;exact(conj Op(creation_success input ctxt s0 k _ kb h t false r lower D At Path U P ltac:(lia) Floor eq_refl Layout SK Before After Lost Mh Loss)).
- right;exact(conj Op(creation_success input ctxt s0 k _ kb h t true r lower D At Path U P ltac:(lia) Floor eq_refl Layout SK Before After Lost Mh Loss)).
Qed.
End Entry.
End Qz242c.

Module Qz242d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz21c2 Qz22b1 Qz21c8 Qz1a59 Qzdb Qzd8a Qz1ebf Qz90 Qz115a Qz50 Qz2041 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.







(* A caller can suspend a contract whose address was allocated at an
   earlier CREATE. The reservation protects the key across table growth. *)
Section Target.
Context (bs tx msg fence first:word 64).
Definition readable_key (s:S) addr:Prop:=
separated_block_account_key bs addr \/created_key s bs tx msg fence first addr.

Definition readable_target (s:S) ev:Prop:=
exists pm addr,gas_cell s ev 112=panSem.Word pm /\gas_cell s pm 32=panSem.Word addr /\
readable_key s addr /\ (pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).

Lemma readable_separated s ev:target_location s ev msg bs ->readable_target s ev.
Proof.
intros(pm & addr & P & A & K & L);exists pm,addr;exact(conj P(conj A(conj(or_introl K)L))).
Qed.

Lemma readable_key_regions s t addr:
preserves_regions s t bs tx msg fence first ->readable_key s addr ->readable_key t addr.
Proof.
intros Pass [K|K];[now left|right;exact(created_key_regions s t bs tx msg fence first addr Pass K)].
Qed.

Lemma readable_key_reads s addr:
readable_key s addr ->read_indexes s bs tx ->
separated_block_account_key bs addr \/
(table_resident_key_at s tx 8 20 addr /\table_resident_key_at s bs 72 20 addr).
Proof.
intros [K|K] Ix;[now left|right;exact(created_key_reads s bs tx msg fence first addr K Ix)].
Qed.

Lemma readable_target_frame s t ev:
state_frame t=state_frame s ->readable_target s ev ->readable_target t ev.
Proof.
intros Eq(pm & addr & P & A & K & L);exists pm,addr.
unfold gas_cell;rewrite(f_equal memory Eq:memory t=memory s).
refine(conj P(conj A(conj _ L))).
destruct K as[K|K];[now left|right].
exact(created_key_keep s t bs tx msg fence first addr (preserve_reservations_frame s t _ _ _ _ _ Eq) K).
Qed.

Lemma readable_target_regions s t ev:
preserves_regions s t bs tx msg fence first ->target_cells s t ev msg ->
gas_cell t ev 112=gas_cell s ev 112 ->readable_target s ev ->readable_target t ev.
Proof.
intros Pass (Low & High) Slot(pm & addr & P & A & K & L);exists pm,addr.
refine(conj(eq_trans Slot P)(conj _ (conj(readable_key_regions s t addr Pass K)L))).
destruct L as[->|Above];[exact(eq_trans Low A)|exact(eq_trans(High _ Above)A)].
Qed.
End Target.
End Qz242d.

Module Qz242e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz22b1 Qz2314 Qz2313 Qz242c Qz231f Qz21e3 Qz21c8 Qz242d Qz1f42 Qzd62 Qzdb Qz1bf Qzd8a Qz50 Qz51 Qz5 Qz1181.
Import Qz230d Qz230e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma readable_created bs tx msg fence first pl rows n bo arr log buf h t second r:
created_switch bs pl rows n bo arr tx log buf msg fence first h t second r ->
forall ev,active_child t ev ->readable_target bs tx msg fence first t ev.
Proof.
intros(v & a & p & rec & tail & root & stack & child & cr & m & ca &
_ & _ & _ & _ & _ & _ & _ & (Act & _) & _ & _ & P & A & Top & _ & K & _) ev E.
unfold active_child in E;rewrite Act in E;injection E as <-.
exists m,ca;exact(conj P(conj A(conj(or_intror K)(or_intror Top)))).
Qed.

Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).



Definition readable_head (x:S):Prop:=
(forall ev,active_child x ev ->readable_target bs tx msg fence first x ev) /\
remaining_links x tx /\saved_callers bs tx msg fence first x /\creation_links x.

Lemma created_head h t second r y:
created_switch bs pl rows n bo arr tx log buf msg fence first h t second r ->
((exists v,r=Some(panSem.Return v) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)) ->
readable_head y /\~(forall ev,active_child y ev ->target_location y ev msg bs).
Proof.
intros Switch End.
pose proof(readable_created bs tx msg fence first pl rows n bo arr log buf h t second r Switch)as Target.
destruct Switch as(v & a & p & rec & tail & root & stack & child & cr & m & ca &
R & _ & (_ & _ & _ & Links) & C & Nest & (High & Keep & _ & Slots) &
(_ & _ & Marks) & Ct & (_ & _ & _ & Link) & _ & Child & Addr & _ & _ & _ & Bad & Saved).
destruct End as[(_ & _ & Same)|(ex & z & u & E & _)];[|congruence].
assert(G:globals y=globals t)by exact(f_equal globals Same).
split.
- split.
+ intros ev Active;apply(readable_target_frame bs tx msg fence first t y ev Same).
apply Target;unfold active_child in *;now rewrite <-G.
+ split.
* exact(mark_links_data t y tx (f_equal (@memory_globals _) Same)(f_equal memaddrs Same)(f_equal be Same)Marks).
* split;[exact(saved_frame bs tx msg fence first t y Same Saved)|].
apply(creation_frame t y Same).
refine(creation_push a t p rec tail root stack child cr C Nest Ct _ (Slots 112 ltac:(cbn;tauto)) _ Links).
-- intros q ([(i & Small & ->)|Above] & _);[apply Keep;lia|exact(High q Above)].
-- intros _;now rewrite Child,Link.
- intros Old.
destruct(Old child ltac:(unfold active_child;rewrite G;exact(proj1 Ct)))as(pm & key & P & A & Sep & _).
unfold gas_cell in P,A,Child,Addr;rewrite(f_equal memory Same:memory y=memory t)in P,A.
rewrite Child in P;injection P as <-;rewrite Addr in A;injection A as <-;contradiction.
Qed.

Lemma readable_after_launch y:
launch_handler s y (created_residual s bs pl rows n bo arr tx log buf address msg fence first lo) ->
readable_head y /\~(forall ev,active_child y ev ->target_location y ev msg bs).
Proof.
intros(pc & b & h & t & r & _ & _ & _ & _ & _ & _ & _ & _ & (_ & [(_ & A)|(_ & A)]) & End).
- exact(created_head h t false r y A End).
- exact(created_head h t true r y A End).
Qed.
End Entry.
End Qz242e.

Module Qz242f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qzf61 Qz22b1 Qz20b8 Qz242d Qz1a59 Qz230d Qz230e Qz2304 Qz2387 Qzf0a Qzdb Qz46 Qz1b09 Qz2e3 Qz39b Qz13a3 Qz1c3f Qz50 Qz843 Qz2cd Qz1218 Qz1b08.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Section Saved.
Context (bs tx msg fence first:word 64).
Definition readable_saved (s:S):Prop:=
forall rec p,parked_edge s rec p ->
parent_ready s bs tx msg fence first p rec /\readable_target bs tx msg fence first s p.

Lemma readable_saved_seed s:saved_callers bs tx msg fence first s ->readable_saved s.
Proof.
intros Old rec p E;destruct(Old rec p E)as(R & T);exact(conj R(readable_separated bs tx msg fence first s p T)).
Qed.

Lemma readable_saved_frame s t:state_frame t=state_frame s ->readable_saved s ->readable_saved t.
Proof.
intros Frame Keep rec p(ev & top & tail & (A & B & Ch) & Edge).
pose proof(f_equal (@memory _ _)Frame:memory t=memory s)as M.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
assert(C:current_chain s ev top tail)by exact(conj A(conj B(spill_chain_memory t s _ _ _ (eq_sym M) Ch))).
destruct(Keep rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj C Edge)))))as((L & Out & Res) & Target).
split.
- split;[exact(child_message_links_frame s t p msg M L)|split;[now rewrite M|exact(reserved_log_transfer s t _ _ _ _ _ _ Frame Res)]].
- exact(readable_target_frame bs tx msg fence first s t p Frame Target).
Qed.

(* The same old edges survive both ordinary dispatch and a new push. *)
Lemma readable_edges (s t:S) ev top tail root stack:
current_chain s ev top tail ->
nested_frames root stack ((ev,top)::tail) ->tail_full s tail ->
above_active_frame s t ev ->preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(forall p,List.In(top,p)(saved_pairs top tail) ->
holds(suspended_output p top)(memory s) ->holds(suspended_output p top)(memory t)) ->
readable_saved s ->forall rec p,List.In(rec,p)(saved_pairs top tail) ->
parent_ready t bs tx msg fence first p rec /\readable_target bs tx msg fence first t p.
Proof.
intros Cs N Full Hi Pres Msg Output Old rec p Edge.
destruct(Old rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj Cs Edge)))))
as((Links & Out & R) & pm & addr & Slot & Field & Key & Place).
destruct(saved_position root stack ev top tail rec p N Edge)as(prev & I & Fit & Bound & Pos).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Gap & Fr).
pose proof Fr as(_ & Roof & _);change(w2n p+280<=2965299200)in Roof.
assert(P:forall i,i<=216 ->gas_cell t p i=gas_cell s p i).
{ intros i Small;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+ unfold child_message_links,load_table in Links |- *;unfold gas_cell in P,Msg.
rewrite !P by lia;rewrite !Msg by(cbn;tauto);exact Links.
+ split;[|exact(parked_log_frame s t ev p prev bs tx msg fence first Hi Fr Gap (Full p prev I) Pres R)].
destruct Pos as[->|Up];[exact(Output p Edge Out)|].
refine(holds_local _ _ _ _ Out).
intros a [(i & Off & ->)|(i & Off & ->)];apply Hi;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|split;[|exact Place]]].
+ destruct Place as[->|High];[now rewrite Msg by now left|].
unfold gas_cell;rewrite Hi by lia;exact Field.
+ destruct Key as[K|K];[now left|right;exact(created_key_keep s t bs tx msg fence first addr Pres K)].
Qed.
Theorem readable_dispatch (s t:S) ev top tail root stack:
current_chain s ev top tail ->current_chain t ev top tail ->
nested_frames root stack ((ev,top)::tail) ->tail_full s tail ->
above_active_frame s t ev ->preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(forall p,List.In(top,p)(saved_pairs top tail) ->
holds(suspended_output p top)(memory s) ->holds(suspended_output p top)(memory t)) ->
readable_saved s ->readable_saved t.
Proof.
intros Cs (At & Bt & Ct) N Full Hi Pres Msg Output Old rec p(e & r & fs & (A & B & Ch) & Edge).
rewrite At in A;injection A as <-;rewrite Bt in B;injection B as <-.
pose proof(chain_determined t ev top _ Ct _ Ch)as Eq;injection Eq as <-.
exact(readable_edges s t ev top tail root stack Cs N Full Hi Pres Msg Output Old rec p Edge).
Qed.

Lemma readable_push (s t:S) ev top tail root stack child next:
current_chain s ev top tail ->current_chain t child next ((ev,top)::tail) ->
nested_frames root stack ((ev,top)::tail) ->tail_full s tail ->
upper_switch s t ev top ->preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
parent_ready t bs tx msg fence first ev next ->readable_target bs tx msg fence first t ev ->
readable_saved s ->readable_saved t.
Proof.
intros Cs (At & Bt & Ct) N Full (Hi & Keep & _ & Slots) Pres Msg Ready Loc Old rec p(e & r & fs & (A & B & Ch) & Edge).
rewrite At in A;injection A as <-;rewrite Bt in B;injection B as <-.
pose proof(chain_determined t child next _ Ct _ Ch)as Eq;injection Eq as <-.
destruct Edge as[New|Edge];[injection New as <- <-;exact(conj Ready Loc)|].
refine(readable_edges s t ev top tail root stack Cs N Full Hi Pres Msg _ Old rec p Edge).
intros parent I Out.
destruct(saved_position root stack ev top tail top parent N I)as(prev & InP & Fit & _).
destruct(nested_records_above _ _ _ _ _ N parent prev InP)as(Gap & _ & Roof & _).
change scratchEnd with 2965299200 in Roof.
refine(holds_local _ _ _ _ Out).
intros a [(i & Off & ->)|(i & Off & ->)].
- apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- apply Keep;cbn in Off;lia.
Qed.
End Saved.
End Qz242f.

Module Qz2430.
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

Import Qzf61 Qz21e4 Qz22b1 Qz2314 Qz2313 Qz2315 Qz242e Qz242f Qz242d Qz1a59 Qz1f4f Qz230e Qz2387 Qz1f42 Qzf0a Qzdb Qz13d2 Qz13cd Qz46 Qz1b09 Qz2e3 Qzd8a Qz39b Qz13a3 Qzef9 Qz50 Qz843 Qz5 Qz2db Qz1218 Qz1b08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition readable_launcher bs tx msg fence first (s:S):Prop:=
(forall ev,active_child s ev ->readable_target bs tx msg fence first s ev) /\remaining_links s tx /\
readable_saved bs tx msg fence first s /\creation_links s.

Lemma readable_same bs tx msg fence first (s t:S):
state_frame t=state_frame s ->readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros Frame (Loc & Marks & Saved & Links).
refine(conj _(conj (proj2(call_records_frame s t tx msg Frame)Marks)
(conj(readable_saved_frame bs tx msg fence first s t Frame Saved)(creation_frame s t Frame Links)))).
intros ev Act;unfold active_child in Act;rewrite(f_equal globals Frame:globals t=globals s)in Act.
exact(readable_target_frame bs tx msg fence first s t ev Frame (Loc ev Act)).
Qed.


Lemma readable_first bs tx msg fence first s:
readable_head bs tx msg fence first s ->readable_launcher bs tx msg fence first s.
Proof.
intros(T & L & P & C);exact(conj T(conj L(conj(readable_saved_seed bs tx msg fence first s P) C))).
Qed.

Lemma readable_old bs tx msg fence first s:
launcher_state bs tx msg fence first s ->readable_launcher bs tx msg fence first s.
Proof.
intros(T & L & P & C);apply readable_first.
exact(conj(fun ev A=>readable_separated bs tx msg fence first s ev(T ev A))(conj L(conj P C))).
Qed.

Lemma readable_observed (s t:S) ev rec tail root stack bs tx msg fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->
startup_stack t ev rec ->observed_equal s t ev rec ->
preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(forall i,i=72 \/i=80 ->gas_cell t rec i=gas_cell s rec i) ->
readable_saved bs tx msg fence first s ->readable_saved bs tx msg fence first t.
Proof.
intros C N Full (Et & Ct & _) Obs Pres Msg Words Saved.
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(readable_dispatch bs tx msg fence first s t ev rec tail root stack C
(conj Et(conj Ct Sp)) N Full High Pres Msg _ Saved).
intros p Edge Out.
destruct(saved_position root stack ev rec tail rec p N Edge)as(prev & I & Fit & _).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Above & _ & Top & _).
change scratchEnd with 2965299200 in Top.
refine(holds_local _ _ _ _ Out).
intros a [(i & Off & ->)|(i & Off & ->)].
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- destruct Off as[<-|Off].
+ apply Obs;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Words;cbn in Off;lia.
Qed.

Lemma readable_local (s t:S) ev rec tail root stack bs tx msg fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->
startup_stack t ev rec ->observed_equal s t ev rec ->
preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(forall i,i=72 \/i=80 ->gas_cell t rec i=gas_cell s rec i) ->
gas_cell t ev 112=gas_cell s ev 112 ->(remaining_links s tx ->remaining_links t tx) ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros C N Full St Obs Pres Msg Extra Slot Mark (Loc & Marks & Saved & Links).
pose proof St as(A & B & _).
refine(conj _(conj (Mark Marks)(conj
(readable_observed s t ev rec tail root stack bs tx msg fence first C N Full St Obs Pres Msg Extra Saved)
(creation_observed s t ev rec tail root stack (proj2(proj2 C)) N A B Obs Slot (Links ev rec tail C))))).
intros e E;unfold active_child in E,A;rewrite A in E;injection E as <-.
destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & K & Place).
exists pm,addr;refine(conj(eq_trans Slot Ptr)(conj _(conj _ Place))).
2:{ destruct K as[K|K];[now left|right;exact(created_key_keep s t bs tx msg fence first addr Pres K)]. }
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
refine(eq_trans (Obs _ _) Field);split;[right;exact High|].
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
intro Eq;rewrite Eq,frame_slot_offset in High by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem readable_switch (s t:S) ev top tail root stack child next bs tx msg fence first:
current_chain s ev top tail ->current_chain t child next ((ev,top)::tail) ->
nested_frames root stack ((ev,top)::tail) ->tail_full s tail ->
child_message_links s ev msg ->full_packet s ev top ->reserved_log s bs tx msg fence first ev ->
upper_switch s t ev top ->preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(remaining_links s tx ->remaining_links t tx) ->
holds(suspended_output ev next)(memory t) ->readable_target bs tx msg fence first t child ->
(gas_cell t next 16=panSem.Word(n2w 2) ->gas_cell t child 112=gas_cell t next 40) ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros C Ct N Full Links Packet Log Up Pres Msg Mark Out Target Tag (Loc & Marks & Saved & Creation).
pose proof Up as(Hi & Keep & _ & Slots).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Obs:observed_equal s t ev top).
{ intros a ([(i & Small & ->)|High] & _);[apply Keep;lia|exact(Hi a High)]. }
refine(conj _(conj (Mark Marks)(conj
(readable_push bs tx msg fence first s t ev top tail root stack child next C Ct N Full Up Pres Msg _ _ Saved)
(creation_push s t ev top tail root stack child next C N Ct Obs (Slots 112 ltac:(cbn;tauto)) Tag Creation)))).
- intros p E;pose proof(proj1 Ct)as A;unfold active_child in E,A;rewrite A in E;injection E as <-;exact Target.
- refine(conj _(conj Out(switch_log s t ev top bs tx msg fence first Up Fr Packet Pres Log))).
unfold child_message_links,load_table in Links |- *;unfold gas_cell in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & Key & Place).
exists pm,addr;refine(conj(eq_trans (Slots 112 ltac:(cbn;tauto)) Ptr)(conj _(conj _ Place))).
2:{ destruct Key as[K|K];[now left|right;exact(created_key_keep s t bs tx msg fence first addr Pres K)]. }
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold gas_cell;rewrite Hi by lia;exact Field.
Qed.
End Qz2430.

Module Qz2431.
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

Import Qz2319 Qz231f Qz2315 Qz2318 Qz2063 Qz2430 Qz22f6 Qzdb Qz13d2 Qz13cd Qz1bf Qz46 Qz1b09 Qz2e3 Qzd8a Qz17 Qz13a3 Qz50 Qz1957 Qz1a51 Qz5 Qz2db.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).




(* The active bank may move, but the older packet data, continuation
   fields, message pointer and heap stay fixed on these local exits. *)
Lemma readable_recover (start s t:S) ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo t ->
active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal s t ev rec ->
gas_cell t ev 112=gas_cell s ev 112 ->
(forall i,i=72 \/i=80 ->gas_cell t rec i=gas_cell s rec i) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t) k=FLOOKUP(globals s) k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros (((B & Xs) & _) & (owns & Rt & _) & _) A C Et Ct Obs Ptr Extra Dom Be Glob Low Old.
destruct B as(e & r & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
unfold active_child in Ev,Et;rewrite Et in Ev;injection Ev as <-.
rewrite Ct in Cur;injection Cur as <-.
destruct(Xs ev rec tail(conj Et(conj Ct Spill)))as((l & X) & _).
pose proof(proj1(proj2(proj1(proj2 X))))as Full.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct Rt as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi.
assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by(apply Glob;now left).
assert(Chain:current_chain s ev rec tail).
{ exact(conj A(conj C(transport_spill_links t s ev rec _ _ Spill
(proj1(nested_link_cells _ _ _ _ _ N))(fun a H=>eq_sym(Obs a H))))). }
assert(Prev:tail_full s tail).
{ refine(tail_full_frame t s root stack ev rec tail hp N Full Hp (eq_sym Dom) _ _ _).
- intros low (h & PH & Bound);exists h;rewrite <-Key;auto.
- intros a Above;symmetry;apply Obs;split;[now right|].
intro Eq;rewrite Eq,frame_slot_offset in Above by(pose proof(w2n_lt ev);lia);lia.
- intros p r a _ _ Bound;symmetry;apply Low;lia. }
refine(readable_local s t ev rec tail root stack bs tx msg fence first Chain N Prev (proj1 Live) Obs _ _ Extra Ptr
(launcher_low_marks s t tx hp Hp ltac:(lia) Hi Key Dom Be Low) Old).
- intros region R;exact(runtime_tables_heap_frame s t _ _ _ _ _ region R Dom Be Glob Low).
- intros i I;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.

Lemma readable_refund (start s t:S) ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo t ->
active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
local_refund ev rec s t ->readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros Post A C ((((Et & Ct & _) & _) & Obs) & Ptr & Extra & Dom & Be & Glob & Low).
exact(readable_recover start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C Et Ct Obs Ptr Extra Dom Be Glob Low).
Qed.

Lemma readable_catch (start s t z u:S) exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->state_frame z=state_frame s ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,u) ->state_frame t=state_frame u ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo t ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros M Z Err Call T Post.
destruct(catch_refund start s t z u exn bs pl rows n bo arr tx log buf address msg fence first lo
M Z Err Call T Post)as(ev & rec & A & C & W).
exact(readable_refund start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C W).
Qed.

Lemma readable_handler_loss (start x y:S) bs pl rows n bo arr tx log buf address msg fence first lo:
mapped x ->record_launch x y ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
let P:=readable_launcher bs tx msg fence first in
P x ->~P y ->launch_handler x y (fun _ h t _=>P h /\~P t).
Proof.
intros M Launch Post P Good Bad.
destruct(launch_handler_run x y M Launch)as(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & En & Hr & _ & Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj _ Suffix))))))))).
split;[exact(readable_same bs tx msg fence first x h En Good)|].
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
assert(Lost:~P t).
{ intro Ok;apply Bad.
destruct Suffix as[(v & _ & Fin)|(exn & z & u & _ & Z & Err & Catch & Fin)].
- exact(readable_same bs tx msg fence first t y Fin Ok).
- exact(readable_catch start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
(mapped_preserved _ _ _ _ Hr Mh) Z Err Catch Fin Post Ok). }
exact Lost.
Qed.
End Qz2431.

Module Qz2432.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf61 Qz21c2 Qz1f45 Qz21c0 Qz1f43 Qz21c8 Qz21c1 Qz242d Qz1ca3 Qzdb Qz3 Qz1 Qz46 Qze5 Qzd8a Qz191 Qz17 Qz90 Qz50 Qz5 Qz1181.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.




Definition readable_current_key (h pre:S) ev bs tx msg fence first:Prop:=
exists pm addr,gas_cell h ev 112=panSem.Word pm /\
operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\gas_cell pre pm 32=panSem.Word addr /\
readable_key bs tx msg fence first pre addr.

Lemma located_readable_current_key (s h pre:S) ev bs pl rows n bo arr tx log buf msg fence first:
frame_record ev ->state_frame h=state_frame s ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->
readable_target bs tx msg fence first s ev ->target_cells s pre ev msg ->
preserves_regions s pre bs tx msg fence first ->readable_current_key h pre ev bs tx msg fence first.
Proof.
intros(Lo & Hi & _) E Tables (pm & addr & Ptr & Field & Key & Loc)(Low & High) Pass.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
assert(Cell:gas_cell pre pm 32=gas_cell s pm 32).
{ destruct Loc as[->|Top];[exact Low|apply High;exact Top]. }
exists pm,addr;unfold gas_cell in *;rewrite(f_equal memory E:memory h=memory s),Cell.
refine(conj Ptr(conj _ (conj Field(conj Field (readable_key_regions bs tx msg fence first s pre addr Pass Key))))).
destruct Loc as[->|Top].
- pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & _ & _ & Hp & _ & _ & _ & Msg & Fit & _).
change(w2n hp<=scratchStart)in Hp.
assert(Slot:w2n(msg+n2w 32)%w=w2n msg+32)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
split;[|left;lia];intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite Slot,frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[apply above_field_disjoint;lia|right;lia].
Qed.

Definition readable_handler_rows (pre u:S):Prop:=
exists bs pl rows n bo arr tx log builder anchor fence first,
indexed_transfer_tables pre bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
(forall to,has_word u(strlit "to")to ->readable_key bs tx anchor fence first pre to) /\
(exists pm,has_word u(strlit "msg")pm /\
forall sender,gas_cell pre pm 32=panSem.Word sender ->readable_key bs tx anchor fence first pre sender).

Theorem readable_input_rows (h pre u:S)ev f tgt bs pl rows n bo arr tx log builder anchor fence first:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->frame_record ev ->active_child h ev ->
caller_path funds_mark tgt u(function_body f)h ->indexed_transfer_tables pre bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_current_key h pre ev bs tx anchor fence first ->readable_handler_rows pre u.
Proof.
intros Kind M Fr Ev Path Tables J (pm & addr & Ptr & Safe & Old & New & Key).
assert(A:handler_addresses h u ev).
{ destruct Kind as[->| ->].
- exact(funds_addresses h u ev 241 tgt(or_introl eq_refl)M Fr Ev Path).
- exact(funds_addresses h u ev 242 tgt(or_intror eq_refl)M Fr Ev Path). }
destruct A as(p & to & P & Msg & To & Cases).
rewrite Ptr in P;injection P as <-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first.
refine(conj Tables(conj J(conj _ (ex_intro _ pm(conj Msg _))))).
- intros w W;unfold has_word in W,To;rewrite To in W;injection W as <-.
destruct Cases as[->|Field];[left;exact(frame_buffer_separated ev bs Fr)|].
specialize(Field Safe);rewrite Old in Field;now injection Field as <-.
- intros w W;rewrite New in W;now injection W as <-.
Qed.
End Qz2432.

Module Qz2433.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2378 Qz21c5 Qz237e Qz237d Qz23a0 Qz2376 Qz2324 Qz2326 Qz23c2 Qz2377 Qz2366 Qz1f44 Qz225b Qz225a Qz232e Qz21c1 Qz235f Qz2432 Qz242d Qz2322 Qz234b Qz2325 Qz223f Qz224f Qz1f41 Qz181b Qzd62 Qzdb Qz1c2a Qz3 Qz2f5 Qz1 Qz1569 Qz437 Qz2da Qz13ce Qz436 Qz1bf Qz46 Qze5 Qz7f Qzd8a Qz113c Qz22 Qzd57 Qz1192 Qz1bed Qz1c94 Qz400 Qz1cab Qz45f Qzf42 Qz17 Qzdfe Qz944 Qz1aa7 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz435 Qz5 Qz1d Qzda Qz1a2 Qz5f.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma readable_create_argument (h x:S) ev bs tx msg fence first site args p ls rt:
mapped h ->active_child x ev ->
reached(creation_prefix false)h site x ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->readable_current_key h x ev bs tx msg fence first ->
gas_cell x ev 112=gas_cell h ev 112 ->
exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\readable_key bs tx msg fence first x addr.
Proof.
intros M Ev At Here (vs & Av & Look & _) (pm & addr & Ptr & Safe & Old & Now & Key) Cell.
destruct account_shape as(Sp & Prev & Mark & Args).
assert(Site:account_mark site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(binding_spine_path account_mark account_clear account_closed _ Sp h x site(proj1 M)At Site)as Path.
destruct(preceding_path _ _ _ _ Path _ Prev)as(y & To).
destruct(caller_path_dec _ _ _ _ _ _ _ _ To eq_refl)as(v & Read & Rest).
assert(X:x=set_var(strlit "msg")v y)by(inversion Rest;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate).
assert(Msg:has_word x(strlit "msg")pm).
{ rewrite X in Ev,Cell|-*.
change(active_child y ev)in Ev;change(gas_cell y ev 112=gas_cell h ev 112)in Cell.
unfold frame_slot,gas_load in Read;cbn[eval]in Read;rewrite(gas_address_eval y _ _ _ Ev)in Read.
cbn[ValWord mem_load mem_load_f]in Read.
destruct(classical_dec _)in Read;destruct(is_wf_shape _ _)in Read;try discriminate Read.
rewrite Ptr in Cell;unfold gas_cell in Cell;rewrite Cell in Read;injection Read as <-.
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite(binding_args_path _ _ _ _ _ Path)in Args.
assert(A:args=[from_target]).
{ destruct site;try discriminate Site;cbn[binding_args]in Args;rewrite Site in Args;try discriminate Args.
destruct Here as(_ & <-);now injection Args. }
subst args.
assert(Actual:vs=[ValWord addr]).
{ cbn[extra.OPT_MMAP]in Av;unfold from_target in Av;cbn[eval]in Av;rewrite(increment_eval _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold gas_cell in Now;rewrite Now in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem readable_create_account_site input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->state_frame h=state_frame s ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
forall site args x p ls rt val z,calls_here site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->gas_cell x ev 112=gas_cell s ev 112 ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec a z /\record_words x z rec /\gas_cell z ev 32=gas_cell x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\readable_key bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(readable_create_argument h x ev bs tx msg fence first site args p ls rt Mh (proj1(proj1(proj1 Cell))) At Here Enter _ _).
2:{ unfold gas_cell;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(located_readable_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al & _ & owns & R & Own)].
2:{ destruct(resident_account input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)) Le Run)as(_ & New & High).
split;[exact New|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:lookup_key en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(paid_getter input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(getter_record input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
Theorem readable_creation_prefix_joint input ctxt s0 k sys lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->
reached main sys(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(Qz235f.creation_cut early second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->creation_buffers s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch ->
Live ev rec watch pre /\record_words s pre rec.
Proof.
intros D start main Sys Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target Fresh.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
refine(creation_joint s bs pl rows n bo arr tx log buf address msg fence first lo start h pre early second r ev rec watch
(proj1 M0) Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed Fresh _).
intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct Name as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(account_message s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0) Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(readable_create_account_site input ctxt s0 k sys h ev rec lower kb watch
D Sys Handler U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).
exact(conj Lz W).
Qed.
Theorem readable_creation_prefix_closed input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(Qz235f.creation_cut early second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
Live ev rec watch pre /\record_words s pre rec.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
refine(readable_creation_prefix_joint
input ctxt s0 k sys lower h pre early second r ev rec kb watch D Sys (reached_trans _ _ _ _ _ _ Dispatch Handler)
U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target _).
refine(buffers_from_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch (proj1(proj2(proj2 Cls)))
Fr Gap Floor Before After start kb Layout h early second Mh _).
refine(address_frames_suffice s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor create_address_frame create2_address_frame).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start d frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity) At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(reached_keeps_key _ _ Cs frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(reached_keeps_key _ _ Cp frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as B.
unfold keccak_scratch_layout;rewrite A,B;exact Scratch.
Qed.
End Loss.
End Qz2433.

Module Qz2434.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz21c2 Qz239d Qz239c Qz23ce Qz20b8 Qz20b7 Qz2372 Qz2388 Qz23d2 Qz2399 Qz2063 Qz225a Qz21c1 Qz2256 Qz2374 Qz238d Qz238e Qz2430 Qz242d Qz232f Qz2248 Qz1a59 Qz1f4f Qz2397 Qz224f Qz1f41 Qz21ae Qz2387 Qz2398 Qz1f42 Qz1f55 Qzd62 Qzf0a Qzdb Qz3 Qz13cd Qz13ce Qz436 Qz1bf Qz1c5 Qze5 Qz1b09 Qz2e3 Qzd8a Qz473 Qz113c Qz22 Qz39b Qz1ba9 Qzd57 Qz1ad0 Qz45f Qzf42 Qz17 Qz13a3 Qz2ff Qz60f Qzef9 Qz7e Qz50 Qz255 Qz1a3 Qz5 Qz1d Qz2cd Qz9ec Qz2db Qz96d Qz1218 Qz162 Qz1175 Qz5f.
Open Scope N_scope.


Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition readable_switch_evidence (pre t:S) bs tx msg fence first:Prop:=
exists ev rec tail child next,
current_chain pre ev rec tail /\current_chain t child next ((ev,rec)::tail) /\
upper_switch pre t ev rec /\preserves_reservations pre t bs tx msg fence first /\
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell pre msg i) /\
remaining_links t tx /\holds(suspended_output ev next)(memory t) /\
readable_target bs tx msg fence first t child /\
(gas_cell t next 16=panSem.Word(n2w 2) ->gas_cell t child 112=gas_cell t next 40).

Lemma readable_setup_switch (s pre t:S) ev rec tail root stack bs tx msg fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->child_message_links s ev msg ->full_packet s ev rec ->
reserved_log s bs tx msg fence first ev ->
startup_stack pre ev rec ->upper_switch s pre ev rec ->
preserves_regions s pre bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell s msg i) ->
readable_launcher bs tx msg fence first s ->
readable_switch_evidence pre t bs tx msg fence first ->readable_launcher bs tx msg fence first t.
Proof.
intros C N Full Links Packet Log (A & B & _) Up Pres Msg Old
(p & r & fs & child & next & (A' & B' & Ch) & Ct & Up' & Pres' & Msg' & Marks & Out & Target & Tag).
unfold active_child in A;rewrite A in A';injection A' as <-;rewrite B in B';injection B' as <-.
assert(Sp:spill_chain pre ev rec ((ev,rec)::tail)).
{ refine(transport_spill_links s pre ev rec _ _ (proj2(proj2 C)) (proj1(nested_link_cells _ _ _ _ _ N)) _).
intros a ([(i & Small & ->)|Hi] & _).
- apply(proj1(proj2 Up));lia.
- exact(proj1 Up a Hi). }
pose proof(chain_determined _ ev rec _ Sp _ Ch)as Eq;injection Eq as <-.
exact(readable_switch s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Links Packet Log
(upper_trans s pre t ev rec Up Up')
(preserve_reservations_trans s pre t _ _ _ _ _ (regions_to_reserved _ _ _ _ _ _ _ Pres) Pres')
(fun i I=>eq_trans(Msg' i I)(Msg i I)) (fun _=>Marks) Out Target Tag Old).
Qed.
Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).


(* Apply the setup proof before inspecting the result of generic_call.
   In particular the stack and message slot are available on a real push. *)
Definition readable_launch_setup (s:S):Prop:=
forall d op h pre r,
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
(op=244 \/op=250) ->reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(started_prefix(function_body(opcode_decl op)),h)=(r,pre) ->
launch_flow r ->
exists ev rec,frame_record ev /\w2n rec+104<=w2n ev /\
executing_stack_state s ev rec /\executing_stack_state pre ev rec /\
gas_cell pre ev 112=gas_cell s ev 112 /\preserves_regions s pre bs tx msg fence first /\
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
readable_launcher bs tx msg fence first pre /\
log_between pre ev rec /\
(exists tail root stack,current_chain pre ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
(exists hp,heap_ptr_at pre hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\w2n hp<=scratchStart /\paid_tables bs pl rows n bo arr tx log buf msg fence first pre) /\
(forall en t,reached(function_body(opcode_decl op))h begin_generic en ->
log_between en ev rec ->child_entry en t ev rec tail root stack ->active_switch en t ev rec tail) /\
(forall en t rv,copy_ready h ->evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return rv),t) ->
reached(function_body(opcode_decl op))h begin_generic en ->output_fits_call en ev)) /\
(forall t,readable_switch_evidence pre t bs tx msg fence first ->readable_launcher bs tx msg fence first t).

Lemma reached_readable_launch_setup input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
transaction_fields_after_record x tx ->readable_launcher bs tx msg fence first (dec_clock x) ->
log_ready x bs tx msg fence first ->readable_launch_setup (dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) Joint TxOrder Old Logs
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(storage_layout_frame start x (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(active_child x ev)in Ev;unfold active_child in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold active_child in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite (f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite (f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(initialized_dispatch_key_order input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Ok:quiet_prefix_ok (dec_clock x) pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(lookup_failure_impossible input ctxt s0 k sys (dec_clock x) d op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(reduce_lookup (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(reduce_price (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(quiet_setup_failure (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick
(ex_intro _ aa(ex_intro _ ak Linked)) h (opcode_decl op) pre r _ eq_refl
(reached_trans _ _ _ _ _ _ Site LocalHit) LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(paid_lookup (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qzf42.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(quiet_priced_sites (dec_clock x) bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h (opcode_decl op) ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr (proj1 Xs) Init Ix)as Pricing.
pose proof(fun site args st p ls rt v z=>record_lookup input ctxt s0 k sys lower h (opcode_decl op)
site args st p ls rt v z ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Sys Hit U P Time Sponge Order Gap)as Lookup.
destruct(quiet_tables (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start h pre (opcode_decl op) r ev rec kb Kind (reached_trans _ _ _ _ _ _ Sys Hit) H Exec Flow
Before After M Buf Arena Mx Fr Gap (proj1 Xs) LayoutTick Init Safe Pricing Lookup (conj Ix(conj TxOrder (proj1(proj2 Old)))))
as((((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _) & Keep).
exists ev,rec;refine(conj Fr(conj Gap(conj (proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(setup_upper (dec_clock x) pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell (dec_clock x) msg i).
{ intros i [<-|I];[exact Msg|].
refine(saved_handles (dec_clock x) pre ev msg (proj2(proj2 Linked)) (proj2(proj2 New)) _ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up)) j ltac:(cbn;lia)). }
split.
- refine(readable_local (dec_clock x) pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack) _
(regions_to_reserved _ _ _ _ _ _ _ Pres) Handles (fun i I=>Keep i ltac:(lia)) Slot (fun _=>Marks) Old).
intros q ([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
- split;[exact(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj (proj1(proj1 Stack))(conj (proj1(proj2(proj1 Stack)))
(upper_spill (dec_clock x) pre ev rec tail root stack (conj Ev(conj Cur Spill)) Nest Up))).
- split;[exact Nest|split].
+ destruct(proj1 New)as(hp1 & _ & _ & _ & Hp1 & _ & Hi1 & _ & AA & BB & CC & DD & _).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _ (conj _ (conj Hi1 (conj IxPre(conj OrderPre Marks))))));lia.
+ split.
* intros en t R Log Entry.
exact(child_started input ctxt s0 k en t ev rec tail root stack D
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R)) Fr Gap Log Entry).
* intros en t rv Range Body R.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
assert(Ah:active_child h ev)by(change(active_child(state_frame h)ev);now rewrite H).
assert(Bh:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);now rewrite H).
assert(Gh:guest_arenas h)by(change(guest_arenas(state_frame h));now rewrite H).
refine(quiet_output_before op h t en ev rv Op (path_mapped _ _ _ _ M Origin) Fr Ah Bh Gh Range Body R _).
intros z Cut.
pose proof(fun site args st p ls rt v z0=>length_lookup input ctxt s0 k sys lower h (opcode_decl op)
site args st p ls rt v z0 ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Sys Hit U P Time Sponge Order Fr Gap)as LenLookup.
destruct(length_tables (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start h z (opcode_decl op) None ev rec kb Kind Origin H Cut Logic.I
Before After M Buf Arena Mx Fr Gap (proj1 Xs) LayoutTick Init Safe Pricing LenLookup
(conj Ix(conj TxOrder (proj1(proj2 Old)))))as(LiveZ & LenZ).
split;[exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveZ))))))|].
unfold gas_cell;rewrite(f_equal memory H:memory h=memory(dec_clock x));exact LenZ. }
intro t.
exact(readable_setup_switch (dec_clock x) pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (reserved_log_transfer x (dec_clock x) _ _ _ _ _ _ eq_refl (Logs ev Ev))
(proj1 Stack) Up Pres Handles Old).
Qed.
End Setup.
End Qz2434.

Module Qz2435.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21c2 Qz239f Qz239c Qz21c5 Qz2324 Qz22b1 Qz20b8 Qz20b7 Qz2316 Qz2388 Qz2063 Qz225a Qz21c1 Qz235f Qz2433 Qz2432 Qz2430 Qz242f Qz2434 Qz2322 Qz2248 Qz1a59 Qz1f4f Qz2397 Qz1f41 Qz21ae Qz2387 Qz2398 Qz1f42 Qz1f55 Qzd62 Qzf0a Qzdb Qz3 Qz2da Qz13ce Qz436 Qz1bf Qz46 Qz1c5 Qze5 Qz1b09 Qz2e3 Qzd8a Qz22 Qz39b Qz1ba9 Qzd57 Qz1ad0 Qz1bed Qz45f Qzf42 Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz50 Qz843 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz1218 Qz162 Qz1175 Qz5f Qz64.
Open Scope N_scope.



Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Push.
Context (bs tx msg fence first ev rec:word 64)(tail:list(word 64*word 64)).
Definition readable_saves_on_push (x:S):Prop:=
forall t child next,current_chain t child next ((ev,rec)::tail) ->
upper_switch x t ev rec ->preserves_reservations x t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell x msg i) ->
holds(suspended_output ev next)(memory t) ->readable_saved bs tx msg fence first t.

Lemma readable_saves_prefix (s x:S):
readable_saves_on_push s ->upper_switch s x ev rec ->
preserves_reservations s x bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell x msg i=gas_cell s msg i) ->
readable_saves_on_push x.
Proof.
intros Save Up Pres Msg t child next Ct Up' Pres' Msg' Out.
exact(Save t child next Ct (upper_trans s x t ev rec Up Up')
(preserve_reservations_trans s x t _ _ _ _ _ Pres Pres')
(fun i I=>eq_trans(Msg' i I)(Msg i I)) Out).
Qed.

Lemma readable_saves_start s root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->child_message_links s ev msg ->full_packet s ev rec ->
reserved_log s bs tx msg fence first ev ->
readable_launcher bs tx msg fence first s ->readable_saves_on_push s.
Proof.
intros C N Full Links Packet Log (Loc & _ & Saved & _) t child next Ct Up Pres Msg Out.
pose proof Up as(Hi & Keep & _ & Slots).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(readable_push bs tx msg fence first s t ev rec tail root stack child next C Ct N Full Up Pres Msg _ _ Saved).
- refine(conj _(conj Out(switch_log s t ev rec bs tx msg fence first Up Fr Packet Pres Log))).
unfold child_message_links,load_table in Links |- *;unfold gas_cell in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & Key & Place).
exists pm,addr;refine(conj(eq_trans (Slots 112 ltac:(cbn;tauto)) Ptr)(conj _(conj _ Place))).
2:{ destruct Key as[K|K];[now left|right;exact(created_key_keep s t bs tx msg fence first addr Pres K)]. }
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold gas_cell;rewrite Hi by lia;exact Field.
Qed.
End Push.

Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).


Definition readable_prepared_creation (s h pre:S) second:Prop:=
exists ev rec,frame_record ev /\w2n rec+104<=w2n ev /\
executing_stack_state s ev rec /\executing_stack_state pre ev rec /\
gas_cell pre ev 112=gas_cell s ev 112 /\preserves_regions s pre bs tx msg fence first /\
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
readable_launcher bs tx msg fence first pre /\
(readable_current_key h pre ev bs tx msg fence first /\indexed_transfer_tables pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\log_between pre ev rec /\
(exists tail root stack,current_chain pre ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
(exists hp,heap_ptr_at pre hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\w2n hp<=scratchStart /\paid_tables bs pl rows n bo arr tx log buf msg fence first pre /\
upper_switch s pre ev rec /\
(forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell s msg i) /\
readable_saves_on_push bs tx msg fence first ev rec tail s)) /\
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre /\
(forall prior,evaluate(Qz235f.creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior) /\
(forall post,paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w post ->
record_words pre post rec ->
(forall i,i=168 \/i=176 ->gas_cell post ev i=gas_cell pre ev i) ->
readable_launcher bs tx msg fence first post) /\
(forall post z,paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w post ->
record_words pre post rec ->
(forall i,i=168 \/i=176 ->gas_cell post ev i=gas_cell pre ev i) ->
executing_stack_state z ev rec ->
(forall q,w2n rec<=w2n q ->memory z q=memory post q) ->
switch_heap post z bs tx msg fence first ->
readable_launcher bs tx msg fence first z) /\
(forall t,readable_switch_evidence pre t bs tx msg fence first ->readable_launcher bs tx msg fence first t).

Definition readable_creation_setup (s:S):Prop:=
forall d second h pre r,
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
state_frame h=state_frame s ->evaluate(creation_prefix second,h)=(r,pre) ->
launch_flow r ->
readable_prepared_creation s h pre second.

Lemma reached_readable_creation_setup input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
transaction_fields_after_record x tx ->readable_launcher bs tx msg fence first (dec_clock x) ->
log_ready x bs tx msg fence first ->
readable_creation_setup (dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) Joint TxOrder Old Logs
d second h pre r LocalSite Frame LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(storage_layout_frame start x (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(active_child x ev)in Ev;unfold active_child in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold active_child in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite (f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite (f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(initialized_dispatch_key_order input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qzf42.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj TxOrder (proj1(proj2 Old))):
paid_tables bs pl rows n bo arr tx log buf msg fence first (dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->copy_clear ev rec' watch ->
handler_outside ev rec' watch ->cellP (dec_clock x) ev rec' watch(memory (dec_clock x) watch) ->
paid_context (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre /\
Qz2322.record_words (dec_clock x) pre rec').
{ intros rec' watch Gap' Cls Hand Cell.
exact(readable_creation_prefix_closed (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow
Before After Buf Arena Fr Gap' (proj1 Cell) Cls Hand Cell LayoutTick Init Seed Target). }
destruct(creation_site (dec_clock x) ev rec 112 Fr Gap (proj1 Xs) eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre & Keep).
pose proof LivePre as(((Pres & Stack & _ & Slot) & (Data & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _).
assert(Ok:quiet_prefix_ok (dec_clock x) pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
exists ev,rec;refine(conj Fr(conj Gap(conj (proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(setup_upper (dec_clock x) pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell (dec_clock x) msg i).
{ intros i [<-|I];[exact Msg|].
refine(saved_handles (dec_clock x) pre ev msg (proj2(proj2 Linked)) (proj2(proj2 New)) _ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up)) j ltac:(cbn;lia)). }
split.
- refine(readable_local (dec_clock x) pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack) _
(regions_to_reserved _ _ _ _ _ _ _ Pres) Handles (fun i I=>Keep i ltac:(lia)) Slot (fun _=>Marks) Old).
intros q ([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws & item & L & _ & _ & _ & _ & _ & _ & Rows).
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo L
(proj1(proj2 Ok)L Rows) (proj1 IxPre) OrderPre Marks)as(Tables & Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exact(located_readable_current_key (dec_clock x) h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target (conj Msg High) Pres). }
split;[exact(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj (proj1(proj1 Stack))(conj (proj1(proj2(proj1 Stack)))
(upper_spill (dec_clock x) pre ev rec tail root stack (conj Ev(conj Cur Spill)) Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1 & _ & _ & _ & Hp1 & _ & Hi1 & _ & AA & BB & CC & DD & _).
change(w2n hp1<=scratchStart)in Hi1;exists hp1.
refine(conj Hp1(conj _ (conj _ (conj Hi1 (conj (conj IxPre(conj OrderPre Marks)) (conj Up(conj Handles _)))))));[lia|lia|].
exact(readable_saves_start bs tx msg fence first ev rec tail (dec_clock x) root stack
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (reserved_log_transfer x (dec_clock x) _ _ _ _ _ _ eq_refl (Logs ev Ev)) Old). }
split;[exact LivePre|].
split.
{ intros prior Run.
exact(proj1(readable_creation_prefix_closed (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h prior true second None ev rec kb (ev+n2w 112)%w D Sys Dispatch LocalHit U P Time Sponge Order H Run I
Before After Buf Arena Fr Gap (proj1 Xs) Cls Hand Cell LayoutTick Init Seed Target)). }
split.
{ intros post (((Reg & St & _ & Field) & (_ & ap & bp & Link) & (_ & _ & PostMarks) & MsgPost & HighPost) & _) RecPost Fields.
refine(readable_local (dec_clock x) post ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj1 St) _
(regions_to_reserved _ _ _ _ _ _ _ Reg) _ _ Field (fun _=>PostMarks) Old).
- intros q ([(i & Small & ->)|Above] & Ne);[|exact(HighPost q Above)].
exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))).
- intros i J;destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(saved_handles pre post ev msg (proj2(proj2 New)) (proj2(proj2 Link)) Fields i ltac:(cbn in J;lia)) (Handles i (or_intror J))).
- intros i J;exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))). }
split.
{ intros post z (((Reg & St & _ & Field) & (_ & ap & bp & Link) & (_ & _ & PostMarks) & MsgPost & HighPost) & _)
RecPost Fields Sz HiZ (KeepZ & MsgZ & MarksZ).
refine(readable_local (dec_clock x) z ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj1 Sz) _
(preserve_reservations_trans _ _ _ _ _ _ _ _ (regions_to_reserved _ _ _ _ _ _ _ Reg) KeepZ)
_ _ _ (fun _=>MarksZ) Old).
- intros q ([(i & Small & ->)|Above] & Ne).
+ refine(eq_trans (HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
+ exact(eq_trans(HiZ q ltac:(lia))(HighPost q Above)).
- intros i J;refine(eq_trans(MsgZ i J)_);destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(saved_handles pre post ev msg (proj2(proj2 New)) (proj2(proj2 Link)) Fields i ltac:(cbn in J;lia)) (Handles i (or_intror J))).
- intros i J;refine(eq_trans (HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
- refine(eq_trans (HiZ _ _) Field).
rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;
change(dimword 64)with 18446744073709551616;lia);lia. }
intro t.
exact(readable_setup_switch (dec_clock x) pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (reserved_log_transfer x (dec_clock x) _ _ _ _ _ _ eq_refl (Logs ev Ev))
(proj1 Stack) Up Pres Handles Old).
Qed.
End Setup.
End Qz2435.

Module Qz2436.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz464 Qz1d6c Qz2226 Qz2230 Qz2233 Qz1d6d Qz1a59 Qzdff Qz3 Qz1 Qz16f1 Qz16f5 Qz46 Qzd8a Qz93e Qz1688 Qz1017 Qz17 Qz13a3 Qzed6 Qz1a6 Qz1686 Qz100e Qz31f Qz7e Qz51 Qz684 Qz1684 Qz1a51 Qz5 Qz100d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import ListNotations.
Lemma paid_charge_frame {F}(m d:state 64 F) ev args:
mapped m ->active_child m ev ->
evaluate(Call(Some(None,None))(strlit "charge_gas")args,m)=(None,d) ->
globals d=globals m /\forall x,x<>(ev+n2w 64)%w ->x<>(ev+n2w 184)%w ->memory d x=memory m x.
Proof.
intros M A Pay.
destruct(returning_local_call m d None _ _ Pay)as(p & ls & rt & v & z & En & Run & Eq & _).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz16f5.charge_lookup)as ->.
split;[exact(eq_trans(f_equal (@globals 64 _)Eq)(proj1(charge_gas_frame (set_locals ls(dec_clock m)) z ev v A Run)))|].
intros x H1 H2;rewrite(f_equal (@memory 64 _) Eq:memory d=memory z).
exact(proj2(charge_gas_frame (set_locals ls(dec_clock m)) z ev v A Run)x H1 H2).
Qed.

Lemma destruct_paid_heap {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site f args ->
List.In f destruct_writers ->
exists d,mapped d /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b d /\
has_word d(strlit "beneficiary")(ev+n2w 240)%w /\
preserves_reservations h d bs tx msg fence first /\ (forall loc,w2n loc+8<=scratchStart \/loc=(ev+n2w 112)%w ->memory d loc=memory h loc) /\reached opcode h destruct_paid d /\lreach destruct_paid d site x.
Proof.
intros M B At Here Kind.
apply lreach_seq_inv in At;destruct At as[[-> _]|[No|(s & Stat & Pop)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Stat with evaluate(?q,_)=_=>
assert(Ck:checked_effects(effect_function stack_effect 2)q=true)by(vm_compute;reflexivity);
destruct(destruct_stack h s o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck M B Stat)as(Ms & Bs);clear Ck end.
apply lreach_deccall_inv in Pop;destruct Pop as[[-> _]|(p & ls & rt & v & z & En & Call & Sh & Rt & Mask)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
pose proof(destruct_pop s z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
(strlit "bv")p ls rt v Ms Bs En Call)as B1.
set(u:=set_var (strlit "bv") v(set_locals(locals s)z))in *.
assert(M1:mapped u)by exact(mapped_preserved _ _ _ _ Call Ms).
apply lreach_deccall_inv in Mask;destruct Mask as[[-> _]|(p1 & ls1 & rt1 & v1 & z1 & En1 & Call1 & Sh1 & Rt1 & Read)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(destruct_mask u z1 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
(strlit "beneficiary")_ p1 ls1 rt1 v1 M1 B1 En1 Call1)as(B2 & ->).
set(w:=set_var (strlit "beneficiary")(ValWord(ev+n2w 240)%w)(set_locals(locals u)z1))in *.
assert(M2:mapped w)by exact(mapped_preserved _ _ _ _ Call1 M1).
apply lreach_deccall_inv in Read;destruct Read as[[-> _]|(p2 & ls2 & rt2 & v2 & z2 & En2 & Call2 & Sh2 & Rt2 & Gas)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(reader_keep w z2 (strlit "is_warm_address") _ _ _ _ _ ltac:(vm_compute;reflexivity) (proj1 M2) En2 Call2)as(Mem & Gl).
destruct(evaluate_invariants _ _ _ _ Call2)as(D & _ & Byte & _).
apply Qz1017.lreach_dec in Gas;destruct Gas as[[-> _]|(cost & Cost & Ax)];[contradiction|].
set(y:=set_var (strlit "gas_cost")cost(set_var(strlit "warm")v2(set_locals(locals w)z2)))in *.
assert(My:mapped y)by exact(mapped_preserved _ _ _ _ Call2 M2).
assert(Eq:memory_globals y=memory_globals w)by(change((memory z2,globals z2)=(memory w,globals w));now rewrite Mem,Gl).
pose proof(bal_inv_data o w y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq D Byte B2)as By.
assert(Ay:has_word y(strlit "beneficiary")(ev+n2w 240)%w).
{ unfold has_word,y,w;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;repeat destruct(decide _);try reflexivity;congruence. }
apply lreach_seq_inv in Ax;destruct Ax as[[-> _]|[No|(m & Adj & Debit)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Adj with evaluate(?q,_)=_=>
assert(Ck:checked_effects(effect_function stack_effect 2)q=true)by(vm_compute;reflexivity);
destruct(destruct_stack y m o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck My By Adj)as(Mm & Bm);clear Ck end.
assert(Am:has_word m(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Adj with evaluate(?q,_)=_=>unfold has_word;rewrite(keeps_local_sound (strlit "beneficiary")(q,y)ltac:(vm_compute;reflexivity) None m Adj(or_introl eq_refl));exact Ay end. }
apply lreach_seq_inv in Debit;destruct Debit as[[-> _]|[No|(d & Pay & Next)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Pay with evaluate(?q,_)=_=>
assert(Ck:checked_effects(effect_function stack_effect 2)q=true)by(vm_compute;reflexivity);
destruct(destruct_stack m d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck Mm Bm Pay)as(Md & Bd);clear Ck end.
assert(Ad:has_word d(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Pay with evaluate(?q,_)=_=>unfold has_word;rewrite(keeps_local_sound (strlit "beneficiary")(q,m)ltac:(vm_compute;reflexivity) None d Pay(or_introl eq_refl));exact Am end. }
assert(Path:reached opcode h destruct_paid d).
{ assert(Shape:One=shape_of cost)by(cbn[eval]in Cost;injection Cost as <-;reflexivity).
lazymatch type of Stat with evaluate(?q,_)=_=>
lazymatch type of Pay with evaluate(?p,_)=_=>
lazymatch type of Adj with evaluate(?adj,_)=_=>
set(t3:=Seq p destruct_paid);
set(t2:=Seq adj t3);
set(t1:=Dec(strlit "gas_cost")One(panLang.Const(n2w 5000))t2);
set(t0:=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "beneficiary")]t1);
set(tm:=DecCall(strlit "beneficiary")One(strlit "to_address_masked")[Var Local(strlit "bv")]t0);
set(tp:=DecCall(strlit "bv")(Comb[One;One;One;One])(strlit "stack_pop")[]tm);
pose proof(lrs _ _ _ _ _ _ (lr0 _ _)(l_seqr q tp h s Stat))as P0;
pose proof(lrs _ _ _ _ _ _ P0(l_cont _ _ _ _ _ _ _ _ _ _ _ En Call Sh Rt))as P1;
pose proof(lrs _ _ _ _ _ _ P1(l_cont _ _ _ _ _ _ _ _ _ _ _ En1 Call1 Sh1 Rt1))as P2;
pose proof(lrs _ _ _ _ _ _ P2(l_cont _ _ _ _ _ _ _ _ _ _ _ En2 Call2 Sh2 Rt2))as P3;
pose proof(lrs _ _ _ _ _ _ P3(l_dec _ _ _ _ _ _ Cost Shape))as P4;
pose proof(lrs _ _ _ _ _ _ P4(l_seqr adj t3 y m Adj))as P5;
exact(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ P5(l_seqr p destruct_paid m d Pay)))
end end end. }

destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Es:active_child s ev)by exact(proj1(proj1(proj1(proj2(proj2 Bs))))).
assert(Eu:active_child u ev)by exact(proj1(proj1(proj1(proj2(proj2 B1))))).
assert(Em:active_child m ev)by exact(proj1(proj1(proj1(proj2(proj2 Bm))))).
destruct(operand_words s ev (strlit "stack_pop") [] 1 _ _ _ _ _ eq_refl Ms Fr Es En Call Logic.I)as(PopG & PopW).
destruct(operand_words u ev (strlit "to_address_masked") _ 0 _ _ _ _ _ eq_refl M1 Fr Eu En1 Call1 Logic.I)as(MaskG & MaskW).
assert(Hs:memory_globals s=memory_globals h).
{ lazymatch type of Stat with evaluate(?q,_)=_=>
exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity) h s _ (proj1 M) Stat) end. }
assert(Hm:memory_globals m=memory_globals y).
{ lazymatch type of Adj with evaluate(?q,_)=_=>
exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity) y m _ (proj1 My) Adj) end. }
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(paid_charge_frame m d ev _ Mm Em Pay)as(PayG & PayW).
assert(Gd:globals d=globals h).
{ rewrite PayG,(f_equal snd Hm:globals m=globals y),(f_equal snd Eq:globals y=globals w).
exact(eq_trans MaskG(eq_trans PopG(f_equal snd Hs))). }
pose proof(f_equal fst Hm:memory m=memory y)as MemM.
pose proof(f_equal fst Hs:memory s=memory h)as MemS.

assert(Keep:forall loc,w2n loc+8<=scratchStart \/loc=(ev+n2w 112)%w ->memory d loc=memory h loc).
{ intros loc KindLoc.
assert(Away:forall i,i=16 \/i=64 \/i=184 ->loc<>(ev+n2w i)%w).
{ intros i I ->;destruct KindLoc as[Low|E];[rewrite Off in Low by lia;lia|apply(f_equal (@w2n 64))in E;rewrite !Off in E by lia;lia]. }
assert(Unt:operand_untouched ev loc).
{ split;[apply Away;tauto|destruct KindLoc as[Low| ->];[lia|rewrite Off by lia;lia]]. }
rewrite(PayW loc (Away 64 ltac:(tauto))(Away 184 ltac:(tauto))),MemM.
change(memory z2 loc=memory h loc);rewrite Mem.
change(memory z1 loc=memory h loc);rewrite(MaskW loc Unt).
change(memory z loc=memory h loc);rewrite(PopW loc Unt),MemS;reflexivity. }
exists d;refine(conj Md(conj Bd(conj Ad(conj _ (conj Keep (conj Path Next)))))).
intros owns Rtable;apply(runtime_tables_heap_frame h d bs tx msg fence first owns Rtable).
- exact(eq_trans(proj2 Md)(eq_sym(proj2 M))).
- destruct(evaluate_invariants _ _ _ _ Stat)as(_ & _ & S0 & _).
destruct(evaluate_invariants _ _ _ _ Call)as(_ & _ & S1 & _).
destruct(evaluate_invariants _ _ _ _ Call1)as(_ & _ & S2 & _).
destruct(evaluate_invariants _ _ _ _ Adj)as(_ & _ & S3 & _).
destruct(evaluate_invariants _ _ _ _ Pay)as(_ & _ & S4 & _).
exact(eq_trans S4(eq_trans S3(eq_trans Byte(eq_trans S2(eq_trans S1 S0))))).
- intros;now rewrite Gd.
- intros;apply Keep;now left.
Qed.
End Qz2436.

Module Qz2437.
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
Import Qz1cb5 Qz1d6c Qz22b1 Qz222f Qz2226 Qz225c Qz2234 Qz2436 Qz2233 Qz242d Qz2286 Qz2287 Qz1a59 Qz109f Qz101c Qzdb Qz3 Qz2f5 Qz1 Qz352 Qz16f1 Qz17f9 Qz436 Qz46 Qzd8a Qz1192 Qz1a8a Qz1017 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz2e4 Qz1686 Qz31f Qz7e Qz50 Qz51 Qz684 Qz1684 Qz1a3 Qz5 Qz100d Qz1d Qz152 Qzda Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Lemma readable_key_keep (s t:S) bs tx msg fence first addr:
preserves_reservations s t bs tx msg fence first ->readable_key bs tx msg fence first s addr ->
readable_key bs tx msg fence first t addr.
Proof.
intros Pass [K|K];[now left|right;exact(created_key_keep s t bs tx msg fence first addr Pass K)].
Qed.

Lemma readable_destruct_origin (h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->
lreach opcode h site x ->calls_here site f args ->List.In f (List.tl destruct_writers) ->
exists y key,mapped y /\lookup_indexes y bs pl rows n bo arr tx log builder msg fence first /\
has_word y(strlit "beneficiary")(ev+n2w 240)%w /\has_word y(strlit "originator")key /\
readable_key bs tx msg fence first y key /\reached opcode h destruct_alive y /\lreach destruct_alive y site x.
Proof.
intros M Eq B (pm & key & Ptr & Cell & Key & Loc) Floor At Here In.
destruct(destruct_paid_heap h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f M B At Here
(or_intror In))as(d & Md & Bd & Ad & Paid & Keep & Path & Next).
unfold destruct_paid in Next.
apply lreach_seq_inv in Next;destruct Next as[[-> _]|[No|(u & Warm & Later)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
pose proof(mapped_preserved _ _ _ _ Warm Md)as Mu.
pose proof Bd as(N & (_ & _ & Obs) & ((Act & _) & R & _) & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Eu:active_child u ev).
{ unfold active_child in *.
lazymatch type of Warm with evaluate(?q,_)=_=>
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(q,d)(proj1 Md) eq_refl None u Warm);exact Act end. }
assert(Post:preserves_reservations d u bs tx msg fence first /\lookup_indexes u bs pl rows n bo arr tx log builder msg fence first /\
has_word u(strlit "beneficiary")(ev+n2w 240)%w /\gas_cell u msg 32=gas_cell d msg 32 /\
(forall p,w2n heap_limit<=w2n p ->memory u p=memory d p)).
{ destruct(ifskip_none _ _ _ _ Warm)as(flag & _ & [(_ & Call)|(_ & ->)]).
- destruct(returning_local_call d u None _ _ Call)as(p & ls & rt & v & z & En & Run & End & Locals).
destruct(destruct_warm_entry d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z
Md Bd Floor Ad En Run)as(_ & W & J & High).
split.
{ apply(preserve_reservations_trans d z u bs tx msg fence first);[|exact(preserve_reservations_frame z u bs tx msg fence first End)].
pose proof Md as Mx;pose proof Bd as Bx;pose proof Ad as Addr;rename x into laterx;rename Call into WarmCall;rename d into x,Run into Call.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
intros owns Rx;exact(proj1(warm_relocation y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx (bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call owns (preserve_reservations_frame x y bs tx msg fence first eq_refl owns Rx))). }
split;[apply(lookup_indexes_data z);[exact J|exact(f_equal (@memory_globals _)End)|exact(f_equal (@memaddrs 64 _)End)|exact(f_equal (@be 64 _)End)]|].
split;[unfold has_word;rewrite Locals;exact Ad|].
unfold gas_cell;rewrite(f_equal (@memory 64 _)End:memory u=memory z);exact(conj(proj1 W)High).
- split;[intros own Ia;exact Ia|]. exact(conj(proj1 LH)(conj Ad(conj eq_refl(fun _ _=>eq_refl)))). }
destruct Post as(Pass & J & Au & Msg & High).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Pu:gas_cell u ev 112=panSem.Word pm).
{ unfold gas_cell;rewrite High,Keep,(f_equal (@memory 64 _)Eq:memory h=memory o);[exact Ptr|now right|].
change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cu:gas_cell u pm 32=panSem.Word key).
{ destruct Loc as[->|Top].
- rewrite Msg;unfold gas_cell;rewrite Keep,(f_equal (@memory 64 _)Eq:memory h=memory o);[exact Cell|left].
destruct R as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & Fit & Cap & _).
change(w2n hp<=scratchStart)in Lim;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;rewrite High;[rewrite Obs;[exact Cell|]|change(w2n heap_limit)with scratchStart;lia].
split;[now right|intro Bad;rewrite Bad,frame_slot_offset in Top by(pose proof(w2n_lt ev);lia);lia]. }
apply Qz1017.lreach_dec in Later;destruct Later as[[-> _]|(orig & LoadOrig & Alive)];[contradiction|].
assert(Arg:orig=ValWord key).
{ refine(loaded_word u _ (pm+n2w 32)%w key orig _ Cu LoadOrig).
pose proof(frame_slot_read u ev 112 pm Eu (scalar_frame_access u ev 112 Mu Fr ltac:(lia) eq_refl) Pu)as Get.
change(eval u(Op asm.Add[frame_slot 112;panLang.Const(n2w 32)])=Some(ValWord(pm+n2w 32)%w)).
cbn[eval extra.OPT_MMAP];rewrite Get;cbn;rewrite (proj1 WORD_ADD_0);reflexivity. }
subst orig.
exists (set_var(strlit "originator")(ValWord key)u),key.
split;[exact Mu|split;[apply(lookup_indexes_data u);[exact J|reflexivity|reflexivity|reflexivity]|]].
pose proof(readable_key_keep o u bs tx msg fence first key
(preserve_reservations_trans o h u bs tx msg fence first (preserve_reservations_frame o h bs tx msg fence first Eq)
(preserve_reservations_trans h d u bs tx msg fence first Paid Pass)) Key)as Ku.
refine(conj _ (conj _ (conj (readable_key_keep u (set_var(strlit "originator")(ValWord key)u) bs tx msg fence first key (preserve_reservations_frame u (set_var(strlit "originator")(ValWord key)u) bs tx msg fence first eq_refl) Ku) (conj _ Alive)))).
3:{ unfold destruct_paid in Path.
lazymatch type of Path with reached _ _ (Seq ?q (Dec ?name ?sh ?e ?tl)) _=>
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Warm))as Next;
exact(reached_child _ _ _ _ _ _ Next(dec_run name sh e tl u _ LoadOrig eq_refl)) end. }
- exact(has_word_set_other u u (strlit "originator") (strlit "beneficiary") (ValWord key) _ ltac:(discriminate) Au).
- exact(has_word_set_same u u _ _).
Qed.
Theorem readable_before_getter input ctxt initial k (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot opcode h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped h ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site f args ->List.In f (List.tl(List.tl destruct_writers)) ->lower<=clock x ->
exists z key,mapped z /\lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
has_word z(strlit "beneficiary")(ev+n2w 240)%w /\has_word z(strlit "originator")key /\
readable_key bs tx msg fence first z key /\reached opcode h first_getter z /\lreach first_getter z site x.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here In Time.
destruct(readable_destruct_origin h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f
M Eq B Loc Floor At Here (or_intror In))as(y & key & My & I & Addr & Orig & Key & Path & Next).
unfold destruct_alive in Next,Path.
apply lreach_deccall_inv in Next;destruct Next as[[-> _]|(p & ls & rt & v & u & En & Call & Sh & Shape & Later)].
{ destruct Here as[Bad _];destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate Bad. }
set(z:=set_var(strlit "alive")v(set_locals(locals y)u))in *.
assert(PathZ:reached opcode h first_getter z).
{ exact(reached_child _ _ _ _ _ _ Path(lchild_child _ _ _ _ (l_cont _ _ _ _ _ _ _ _ _ _ _ En Call Sh Shape))). }
assert(Bound:lower<=clock u)by(exact(N.le_trans _ _ _ Time (reached_clock _ _ _ _ (lreach_reached _ _ _ _ Later)))).
pose proof(enter_observed_call _ _ _ _ (strlit "is_account_alive") _ _ _ _ Path (conj eq_refl eq_refl) En)as Into.
pose proof En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 My),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
destruct(nested_frame_geometry _ _ _ (proj1 B))as(((Pf & Rf & _) & _) & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(alive_lookup_effect input ctxt initial k c u v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Order Hi Fit eq_refl
(lookup_indexes_data y c _ _ _ _ _ _ _ _ _ _ _ _ I eq_refl eq_refl eq_refl))as Iu.
pose proof(lookup_indexes_data y c bs pl rows n bo arr tx log builder msg fence first I eq_refl eq_refl eq_refl)as Ic.
assert(Mode:lookup_key c bs tx (ev+n2w 240)%w)by(left;exact(conj Hi Fit)).
destruct(key_facts_of_lookup c bs tx _ (proj2(proj2 Ic)) Mode)as(Tk & Bl).
assert(Pass:preserves_reservations y z bs tx msg fence first).
{ apply(preserve_reservations_trans y u z bs tx msg fence first);[|exact(preserve_reservations_frame u z bs tx msg fence first eq_refl)]. intros owns Ry.
exact(proj1(alive_relocation input ctxt initial k c u v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Tk Bl eq_refl (proj1 Ic) owns (preserve_reservations_frame y c bs tx msg fence first eq_refl owns Ry))). }
pose proof(readable_key_keep y z bs tx msg fence first key Pass Key)as Kz.
exists z,key;split;[exact(path_mapped _ _ _ _ M PathZ)|].
refine(conj(lookup_indexes_data u z _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)
(conj _ (conj _ (conj Kz(conj PathZ Later))))).
- exact(has_word_set_other y u (strlit "alive") (strlit "beneficiary") v _ ltac:(discriminate) Addr).
- exact(has_word_set_other y u (strlit "alive") (strlit "originator") v _ ltac:(discriminate) Orig).
Qed.
End Qz2437.

Module Qz2438.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2221 Qz2313 Qz2319 Qz2318 Qz231d Qz21e3 Qz2063 Qz231a Qz231c Qz2431 Qz2430 Qz242d Qz223d Qzf0a Qzdb Qz3 Qz13ce Qz1bf Qze5 Qzdf8 Qzd8a Qz473 Qz1c39 Qz1c3b Qz191 Qz17 Qz971 Qz90 Qz2ff Qz1c3f Qzf54 Qz7e Qz50 Qz51 Qz255 Qz5 Qz96d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition readable_prefix_ready bs tx msg fence first (s:S):Prop:=
readable_launcher bs tx msg fence first s /\
exists ev rec,frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state s ev rec.

Lemma readable_prefix_ready_data bs tx msg fence first (s t:S):
memory_globals s=memory_globals t ->memaddrs t=memaddrs s ->be t=be s ->
readable_prefix_ready bs tx msg fence first s ->readable_prefix_ready bs tx msg fence first t.
Proof.
intros Eq D B (Old & e & r & Fr & Gap & Stack).
split.
- pose proof(f_equal fst(eq_sym Eq):memory t=memory s)as Mem.
pose proof(f_equal snd(eq_sym Eq):globals t=globals s)as Gl.
assert(Keep:forall p,readable_target bs tx msg fence first s p ->readable_target bs tx msg fence first t p).
{ intros p (pm & addr & H & A & Key & L).
exists pm,addr;unfold gas_cell;rewrite Mem;refine(conj H(conj A(conj _ L))).
refine(readable_key_regions bs tx msg fence first s t addr _ Key).
intros owns O;exists owns;split;[exact(owning_data_same s t _ _ _ _ _ _ O (eq_sym Eq) D B)|auto]. }
destruct Old as(Loc & Marks & Saved & Links).
refine(conj _(conj (mark_links_data s t tx (eq_sym Eq) D B Marks)(conj _ _))).
+ intros ev A;unfold active_child in A;rewrite Gl in A.
exact(Keep ev (Loc ev A)).
+ intros rec p(ev & top & tail & (A & C & Ch) & Edge).
rewrite Gl in A,C.
pose proof(spill_chain_memory t s _ _ _ (eq_sym Mem) Ch)as Sp.
destruct(Saved rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj (conj A(conj C Sp)) Edge)))))as((L & Out & Res) & Target).
split;[|exact(Keep p Target)].
split;[exact(child_message_links_frame s t p msg Mem L)|split;[now rewrite Mem|]].
intros l data cap;unfold gas_cell;rewrite Mem;intros Slot Ptr Size Fit Low.
destruct(Res l data cap Slot Ptr Size Fit Low)as(Above & owns & Rt & O).
exact(conj Above(ex_intro _ owns(conj(owning_data_same s t _ _ _ _ _ _ Rt (eq_sym Eq) D B)O))).
+ intros ev top tail(A & C & Ch);rewrite Gl in A,C.
unfold creation_pairs,gas_cell;rewrite Mem.
exact(Links ev top tail(conj A(conj C(spill_chain_memory t s _ _ _ (eq_sym Mem) Ch)))).
- exists e,r;exact(conj Fr(conj Gap(executing_stack_data s t e r (eq_sym Eq) Stack))).
Qed.

(* On a normal zero-result call, depth rejection and the post-call tail
   cannot be the first cause of damage. On success retain the real push. *)
Definition readable_quiet_normal_gap bs tx msg fence first (h y:S) op:Prop:=
let body:=function_body(opcode_decl op) in
exists pre en mid flag,evaluate(started_prefix body,h)=(None,pre) /\
memory_globals pre=memory_globals en /\reached body h begin_generic en /\
evaluate(begin_generic,en)=(Some(panSem.Return flag),mid) /\
(forall ev,frame_record ev ->active_child h ev ->exists pm,gas_cell h ev 112=panSem.Word pm /\quiet_recipient en ev pm) /\
quiet_generic_arguments en /\
(~readable_prefix_ready bs tx msg fence first pre \/
(flag=ValWord(n2w 1) /\state_frame y=state_frame mid /\readable_prefix_ready bs tx msg fence first en /\
~readable_launcher bs tx msg fence first mid)).

Lemma readable_quiet_normal_loss (start h t y:S) op value bs pl rows n bo arr tx log buf address msg fence first lo:
mapped h ->(op=244 \/op=250) ->
evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return value),t) ->
state_frame y=state_frame t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
~readable_launcher bs tx msg fence first y ->readable_quiet_normal_gap bs tx msg fence first h y op.
Proof.
intros M Op Run Exit Post Bad.
set(body:=function_body(opcode_decl op))in *.
assert(Args:fst(started_parts body)=fst(started_parts(operand_suffix op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target started_mark [] body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts body))Qz1c39.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(checked_recipient_post op body h t value eq_refl Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & R & Call & Recipient & Qg & One & Fp & Mp & Tail & End).
exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Recipient(conj Qg _)))))).
destruct(classic(readable_prefix_ready bs tx msg fence first pre))as[Ready|Missing];[right|now left].
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(readable_prefix_ready_data bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qzdf8.reached_byte_order _ _ _ _ R)(eq_sym B)) Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].
- pose proof(eq_trans Exit(One H))as F.
exact(conj H(conj F(conj New(fun Ok=>Bad(readable_same bs tx msg fence first mid y F Ok))))).
- exfalso;apply Bad.
destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & (empty & Empty) & _).
pose proof(reject_depth en mid ev empty flag(proj1 Me) A Empty Call Reject)as Depth.
destruct(refund_normal ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail (eq_trans Exit End))
as((((Et & Ct & _) & _) & Obs) & Ptr & Extra & Dom & Be & Glob & Low).
exact(readable_recover start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C Et Ct Obs Ptr Extra Dom Be Glob Low Old).
Qed.

Definition readable_quiet_throw_gap bs tx msg fence first (h t:S) op exn:Prop:=
let body:=function_body(opcode_decl op) in
let err:=Some(Exception(strlit "EvmErr")exn) in
(evaluate(started_prefix body,h)=(err,t) /\~readable_prefix_ready bs tx msg fence first t) \/
exists pre en mid,evaluate(started_prefix body,h)=(None,pre) /\
memory_globals pre=memory_globals en /\reached body h begin_generic en /\
quiet_generic_arguments en /\evaluate(begin_generic,en)=(err,mid) /\
state_frame t=state_frame mid /\~readable_prefix_ready bs tx msg fence first pre.

Lemma readable_quiet_throw_loss (start h t y z u:S) op exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped h ->(op=244 \/op=250) ->
evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) ->
(forall en,reached (function_body(opcode_decl op)) h begin_generic en ->guest_arenas en) ->
state_frame z=state_frame t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,u) ->state_frame y=state_frame u ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
~readable_launcher bs tx msg fence first y ->readable_quiet_throw_gap bs tx msg fence first h t op exn.
Proof.
intros M Op Run Arena Z Err Catch Fin Post Bad.
pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
set(body:=function_body(opcode_decl op))in *.
assert(Args:fst(started_parts body)=fst(started_parts(operand_suffix op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target started_mark [] body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts body))Qz1c39.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(checked_throw op body h t exn Op Args Cut M Run)as[Early|(pre & en & mid & Pre & Data & R & Qg & Call & End)].
- left;split;[exact Early|].
intros(Old & _);apply Bad.
exact(readable_catch start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post Old).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
intro Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(readable_prefix_ready_data bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qzdf8.reached_byte_order _ _ _ _ R)(eq_sym B)) Ready)as New.
destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & _).
pose proof(refund_throw ev rec Fr Gap en mid exn Me (Arena en R) Live Call)as W.
pose proof(refund_equal ev rec mid t End (proj1(proj1 W)))as Wt.
destruct(catch_refund start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Post)as(e & r & Et & Ct & Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev & Cur & _).
unfold active_child in Et,Ev;rewrite Ev in Et;injection Et as <-;rewrite Cur in Ct;injection Ct as <-.
apply Bad;exact(readable_refund start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C (refund_join ev rec _ _ _ W (refund_join ev rec _ _ _ Wt Wy)) Old).
Qed.
End Qz2438.

Module Qz2439.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf61 Qz239d Qz239f Qz239c Qz238c Qz2437 Qz231f Qz2388 Qz2097 Qz2399 Qz2063 Qz231a Qz2430 Qz2438 Qz2434 Qz242d Qz2322 Qz23d6 Qz23d7 Qz2387 Qzd62 Qzdb Qz3 Qz13ce Qz46 Qz1c5 Qze5 Qzdf8 Qz2e3 Qzd8a Qz473 Qz1207 Qz45f Qz17 Qz90 Qz11d3 Qz2ff Qz1c3f Qz7e Qz50 Qz51 Qz255 Qz1a3 Qz5 Qz1d Qz96d Qz5f Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma readable_quiet_switch (pre en t:S) ev rec tail pm bs tx msg fence first:
memory_globals pre=memory_globals en ->current_chain pre ev rec tail ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first pre ev ->
gas_cell en ev 112=panSem.Word pm ->quiet_recipient en ev pm ->
active_switch en t ev rec tail ->output_fits_call en ev ->
switch_heap pre t bs tx msg fence first ->readable_switch_evidence pre t bs tx msg fence first.
Proof.
intros Data Chain Fr Gap (p & addr & Ptr & Field & Key & _) Pm Quiet
(child & cr & cm & Now & Tag & Up & Slot & Args & Low & High & Out)
Fits (Pres & Msg & Marks).
unfold gas_cell in Ptr,Field;rewrite(f_equal fst Data:memory pre=memory en)in Ptr,Field.
unfold gas_cell in Pm;rewrite Pm in Ptr;injection Ptr as <-.
destruct Quiet as(sender & to & From & To & Where).
pose proof(proj2(Args sender to From To))as Dest.
assert(Safe:readable_key bs tx msg fence first t to).
{ destruct Where as[->|Same].
- left;right;destruct Fr as(Floor & Roof & _).
change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with 2952790016;change scratchStart with 2952790016 in Floor.
change(dimword 64)with 18446744073709551616;lia.
- unfold gas_cell in Same;rewrite Field in Same;injection Same as <-.
exact(readable_key_keep pre t bs tx msg fence first addr Pres Key). }
assert(Place:w2n child+280<=w2n(cm+n2w 32)%w).
{ destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj (Out Fits)(conj _ _)))))))).
- unfold upper_switch,above_active_frame,record_words,gas_cell.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,to;exact(conj Slot(conj Dest(conj Safe(or_intror Place)))).
- rewrite Tag;discriminate.
Qed.

Lemma readable_quiet_excluded input ctxt s0 k (start origin s y:S) bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) frame_iteration s ->
mapped s ->metered_head origin ->state_frame s=state_frame origin ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
lookup_handles y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall en,reached frame_iteration s begin_generic en ->guest_arenas en) ->
readable_launch_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
let Live:=readable_launcher bs tx msg fence first in
~Live y ->launch_handler s y (fun _ h t _=>Live h /\~Live t) ->
launch_handler s y (fun op h t _=>(op=240 \/op=245 \/op=241 \/op=242) /\Live h /\~Live t).
Proof.
intros Decl Iter M Meter Tick SepHead Post Arenas Setup Live Damage
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Old & Bad) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj _ (conj Old Bad)).
enough(NotQuiet:~(w2n b=244 \/w2n b=250))by(clear - Kind NotQuiet;lia).
intro Op.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite E;exact M).
assert(Ready:forall pre result,evaluate(started_prefix(function_body(opcode_decl(w2n b))),h)=(result,pre) ->
launch_flow result ->readable_prefix_ready bs tx msg fence first pre).
{ intros pre result Body Flow.
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Body Flow)
as(ev & rec & Fr & Sep & _ & Stack & _ & _ & _ & New & _).
exact(conj New(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Sep Stack))))). }
destruct End as[(v & Ret & Fin)|(exn & z & u & Ret & Z & Err & Catch & Fin)].
2:{ destruct(readable_quiet_throw_loss start h t y z u (w2n b) exn bs pl rows n bo arr tx log buf address msg fence first lo Mh Op
(eq_trans Run (f_equal (fun a=>(a,t)) Ret))
(fun en R=>Arenas en (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path R))) Z Err Catch Fin SepHead Damage)
as[(Early & Fail)|(pre & en & mid & Pre & _ & _ & _ & _ & _ & Fail)].
- exact(Fail(Ready _ _ Early eq_refl)).
- exact(Fail(Ready _ _ Pre Logic.I)). }
destruct(readable_quiet_normal_loss start h t y (w2n b) v bs pl rows n bo arr tx log buf address msg fence first lo Mh Op
(eq_trans Run (f_equal (fun a=>(a,t)) Ret)) Fin SepHead Damage)
as(pre & en & mid & flag & Pre & Data & R & Call & Recipient & Args & Loss).
destruct Loss as[Fail|(-> & Eq & Good & Lost)];[exact(False_rect _ (Fail(Ready _ _ Pre Logic.I)))|].
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Pre Logic.I)
as(ev & rec & Fr & Sep & Stack0 & Stack & Slot & _ & _ & Prior & Log & (tail & root & stack & Chain & Nest & (hp & Hp & Tx & Msg & Hi & IxPre & OrderPre & Marks) & Start & Room) & Recover).
pose proof(reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path R))as Here.
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Stack)as St.
assert(L:log_between en ev rec).
{ unfold log_between,gas_cell;rewrite <-(f_equal fst Data:memory pre=memory en);exact Log. }
pose proof(reached_message_site en mid ev rec (proj1(path_mapped _ _ _ _ M Here)) (Arenas en Here)
Fr Sep St L Args Call)as Push.
assert(C:current_chain en ev rec tail).
{ exact(conj (proj1(proj1 St))(conj (proj1(proj2(proj1 St)))
(spill_chain_memory pre en ev rec _ (eq_sym(f_equal fst Data)) (proj2(proj2 Chain))))). }
pose proof(child_entry_at en mid ev rec tail root stack C Nest (path_mapped _ _ _ _ M Here)
(Arenas en Here) Fr Sep St L Push)as Entry.
assert(Ev:active_child h ev).
{ change(active_child(state_frame h)ev);rewrite E;exact(proj1(proj1 Stack0)). }
destruct(Recipient ev Fr Ev)as(pm & Ptr & To).
assert(Pm:gas_cell en ev 112=panSem.Word pm).
{ unfold gas_cell in Slot,Ptr |- *;rewrite <-(f_equal fst Data:memory pre=memory en),Slot.
rewrite(f_equal memory E:memory h=memory s)in Ptr;exact Ptr. }
pose proof(Start en mid R L Entry)as Active.
pose proof(Room en t v (proj1(meter_ranges origin h Meter (eq_trans E Tick))) (eq_trans Run (f_equal (fun a=>(a,t)) Ret)) R)as Fits.
assert(BadHeap:~switch_heap pre mid bs tx msg fence first).
{ intro Heap;apply Lost;apply Recover.
exact(readable_quiet_switch pre en mid ev rec tail pm bs tx msg fence first Data Chain Fr Sep
(proj1 Prior ev (proj1(proj1 Stack))) Pm To Active Fits Heap). }
destruct(evaluate_invariants _ _ _ _ Pre)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Call)as(D1 & _ & B1 & _).
assert(D:memaddrs mid=memaddrs pre).
{ rewrite D1,D0,(proj2(path_mapped _ _ _ _ M Here));symmetry;exact(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))). }
assert(B:be mid=be pre).
{ rewrite B1,B0;exact(Qzdf8.reached_byte_order _ _ _ _ R). }
refine(startup_safe input ctxt s0 k (w2n b) h en mid bs Decl
(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Site Path)) Op R _).
exact(changed_on_startup pre en mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
ev rec tail root stack (path_mapped _ _ _ _ M Here) Data D B IxPre OrderPre Marks
(indexed_handles_frame y mid _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) Post) Entry BadHeap).
Qed.
End Qz2439.

Module Qz243a.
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
Import Qz231f Qz2245 Qz20b7 Qz20fe Qz2063 Qz2431 Qz2430 Qz2439 Qz2434 Qz22f6 Qz1f41 Qz1f55 Qzd62 Qz3 Qz436 Qz1c5 Qz1c6 Qz22 Qz1207 Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz90 Qz2ff Qz60f Qz63b Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz1175 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition readable_active (bs tx msg fence first:word 64) op (h t:S) (_:option(result 64)):Prop:=
(op=240 \/op=245 \/op=241 \/op=242) /\
readable_launcher bs tx msg fence first h /\~readable_launcher bs tx msg fence first t.

Theorem readable_launch_step input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb (x y:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
(forall en,reached Qz1d.entry_call start frame_loop en ->cut<=clock en ->guest_arenas en) ->
past_meter head cut ->
(forall z,Qzf43.driver_prefix head z ->cut<clock z ->
transaction_fields_after_record z tx /\
log_ready z bs tx msg fence first /\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
let H:=fun z=>separated_head start bs pl rows n bo arr tx log buf address msg fence first lo z /\
banked_buffer_head start z /\joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock z) in
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->cut<=clock y ->clock y<clock x ->
H x ->H y ->readable_launcher bs tx msg fence first (dec_clock x) ->~readable_launcher bs tx msg fence first y ->
record_launch (dec_clock x) y ->
launch_handler (dec_clock x) y (readable_active bs tx msg fence first).
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Earlier H Path On Run Low Less
(Sep & Bank & J) Post Old Bad Launch.
destruct(Earlier x Path ltac:(lia))as(Fields & Logs & Layout).
pose proof(reached_trans _ _ _ _ _ _ Route(buffer_prefix_reached head x Path))as Loop.
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(reached_trans _ _ _ _ _ _ Sys Iter)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mx.
pose proof(reached_readable_launch_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower x kb D U P Sys Iter Time Floor Key Before After
(Arena x (reached_trans _ _ _ _ _ _ Sys Loop) ltac:(lia)) Layout Sep Bank J Fields Old Logs)as Setup.
refine(readable_quiet_excluded input ctxt s0 k start x (dec_clock x) y bs pl rows n bo arr tx log buf address msg fence first lo
D Root Mx (Credit x Path On ltac:(lia)) eq_refl (proj1 Post)
(indexed_handles_frame (dec_clock y) y _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (proj1(proj2(proj2 Post))))
_ Setup Bad (readable_handler_loss start (dec_clock x) y bs pl rows n bo arr tx log buf address msg fence first lo
Mx Launch (proj1 Post) Old Bad)).
intros en R.
pose proof(reached_trans _ _ _ _ _ _ Iter R)as At.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys At) _).
exact(N.le_trans _ _ _ Time (reached_exit_clock _ _ _ _ At)).
Qed.
End Qz243a.

Module Qz243b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22b1 Qz1f44 Qz2432 Qz242d Qz1425 Qzdb Qz1 Qz90 Qz7e Qz51 Qz1a51 Qz5 Qz1181 Qz96d Qz1c8.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Definition readable_launch_rows (s:S):Prop:=
exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,
indexed_transfer_tables s bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
has_word s(strlit "caller")sender /\has_word s(strlit "to")recipient /\
readable_key bs tx anchor fence first s sender /\readable_key bs tx anchor fence first s recipient.

Lemma handler_readable_launch_rows body target (h pre u en:S):
evaluate(body,h)=(None,pre) ->reached target h begin_generic en ->
memory_globals pre=memory_globals u ->memory_globals en=memory_globals pre ->
paid_addresses u en ->readable_handler_rows pre u ->readable_launch_rows en.
Proof.
intros Prefix Reach Data Same (sender & recipient & From & To & LocalTo & Case)
(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & Tables & Log & ToOk & pm & Pm & FromOk).
pose proof(evaluate_invariants _ _ _ _ Prefix)as(D & _ & B & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
assert(Pass:forall addr,readable_key bs tx anchor fence first pre addr ->readable_key bs tx anchor fence first en addr).
{ intros addr [K|K];[now left|right].
refine(created_key_keep pre en bs tx anchor fence first addr _ K).
intros owns R.
refine(runtime_tables_heap_frame pre en bs tx anchor fence first owns R _ _ _ _).
- rewrite D;exact(reached_domain _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
split.
- refine(indexed_transfer_tables_same_data pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
+ rewrite D;exact(reached_domain _ _ _ _ Reach).
+ rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- rewrite(f_equal snd Same:globals en=globals pre).
refine(conj Log(conj From(conj To(conj _ (Pass recipient (ToOk recipient LocalTo)))))).
apply Pass;destruct Case as[->|Field];[exact(ToOk recipient LocalTo)|apply FromOk].
unfold gas_cell;rewrite(f_equal fst Data:memory pre=memory u);exact(Field pm Pm).
Qed.
End Qz243b.

Module Qz243c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23c8 Qz2319 Qz231f Qz2318 Qz2063 Qz23cd Qz243a Qz2431 Qz2430 Qz2438 Qz1ca3 Qz3 Qz13ce Qz1bf Qz1c5 Qzdf8 Qz248 Qzd8a Qz473 Qz1ca9 Qz1ca5 Qz1ca6 Qz191 Qz17 Qz90 Qz2ff Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz96d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section PaidExit.
Context (start y:S) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Post:separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y.
Local Abbreviation L:=(readable_launcher bs tx msg fence first).

Lemma readable_paid_refund_caught (u last z v:S) ev rec ex:
mapped last ->executing_stack_state u ev rec ->local_refund ev rec u last ->
state_frame z=state_frame last ->FLOOKUP(locals z)(strlit "err")=Some ex ->
evaluate(frame_error_call,z)=(None,v) ->state_frame y=state_frame v ->L u ->L y.
Proof.
intros M Live A Z Err Catch End.
destruct(catch_refund start last y z v ex bs pl rows n bo arr tx log buf address msg fence first lo
M Z Err Catch End Post)as(e & r & E & R & B).
pose proof(proj1(proj1(proj1 A)))as(Ev & Cur & _).
unfold active_child in E;rewrite Ev in E;injection E as <-.
rewrite Cur in R;injection R as <-.
exact(readable_refund start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post (proj1(proj1 Live)) (proj1(proj2(proj1 Live))) (refund_join ev rec u last y A B)).
Qed.

End PaidExit.

Import ListNotations.


Section Gap.
Context (bs tx msg fence first:word 64).
Local Abbreviation L:=(readable_launcher bs tx msg fence first).
Local Abbreviation Ready:=(readable_prefix_ready bs tx msg fence first).

Definition readable_paid_gap (f:decl 64) (h t:S) (r:option(result 64)):Prop:=
let body:=function_body f in let prefix:=before_mark funds_mark body in
(exists ex,evaluate(prefix,h)=(Some(Exception(strlit "EvmErr")ex),t) /\~L t) \/
(exists pre,evaluate(prefix,h)=(None,pre) /\
(~Ready pre \/exists u target ev,caller_path funds_mark target u body h /\
memory_globals pre=memory_globals u /\Ready u /\paid_entry f h u t ev r)).

Lemma readable_paid_gap_at (start h t y:S) f r pl rows n bo arr log buf address lo:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->
evaluate(function_body f,h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some ex /\evaluate(frame_error_call,z)=(None,v) /\state_frame y=state_frame v)) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached(function_body f)h begin_generic en ->guest_arenas en) ->
~L t ->~L y ->readable_paid_gap f h t r.
Proof.
intros Kind M Run End Post Arena Lost Bad.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v & Eq & _)|(ex & z & q & Eq & _)];[left;now exists v|right;now exists ex]. }
destruct(funds_run h t f r bs (fun _=>True) Kind Flow Run (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Exec & Data & Path & At & Bind & Exit & _)].
{ left;exists ex;auto. }
right;exists pre;split;[exact Exec|].
destruct(classic(Ready pre))as[Ok|No];[right|now left].
pose proof(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(readable_prefix_ready_data bs tx msg fence first pre u Data
(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B)) Ok)as New.
destruct New as(Old & ev & rec & Fr & Gap & Stack).
exists u,target,ev;refine(conj Path(conj Data(conj (conj Old(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap Stack))))) _))).
assert(No:~local_refund ev rec u last).
{ intro W;apply Bad.
destruct End as[(v & _ & Eq)|(ex & z & v & _ & Z & Err & Catch & Fin)].
- exact(readable_refund start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post (proj1(proj1 Stack))(proj1(proj2(proj1 Stack)))
(refund_join ev rec u last y W(refund_equal ev rec last y (eq_trans Eq Exit)(proj1(proj1 W)))) Old).
- exact(readable_paid_refund_caught start y bs pl rows n bo arr tx log buf address msg fence first lo Post
u last z v ev rec ex (mapped_preserved _ _ _ _ Bind Mu) Stack W (eq_trans Z Exit) Err Catch Fin Old). }
enough(paid_entry f h u last ev r)as(en & mid & val & Eq & Reach & A & G & Gen & E & Addr).
{ exists en,mid,val;exact(conj Eq(conj Reach(conj A(conj G(conj Gen(conj (eq_trans Exit E) Addr)))))). }
destruct Kind as[->| ->].
- destruct call_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,call_tail_shape in At,Bind.
exact(paid_suffix _ h u last ev rec M Fr Gap Stack No call_reject call_pay r
(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Flow Arena).
- destruct cc_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,cc_tail_shape in At,Bind.
exact(paid_suffix _ h u last ev rec M Fr Gap Stack No cc_reject cc_pay r
(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Flow Arena).
Qed.
End Gap.


Definition readable_paid_or_create bs tx msg fence first op h t r:=
readable_active bs tx msg fence first op h t r /\
((op=241 \/op=242) ->readable_paid_gap bs tx msg fence first (opcode_decl op) h t r).

Lemma readable_paid_or_create_at (start s y:S) bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached frame_iteration s begin_generic en ->guest_arenas en) ->
~readable_launcher bs tx msg fence first y ->
launch_handler s y (readable_active bs tx msg fence first) ->
launch_handler s y (readable_paid_or_create bs tx msg fence first).
Proof.
intros M Post Arena Bad (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & Gap & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj Gap _) End))))))))).
intro Op.
pose proof(reached_trans _ _ _ _ _ _ Site Path)as At.
refine(readable_paid_gap_at bs tx msg fence first start h t y (opcode_decl(w2n b)) r pl rows n bo arr log buf address lo
_ (path_mapped _ _ _ _ M At) Run End Post (fun en R=>Arena en(reached_trans _ _ _ _ _ _ At R))
(proj2(proj2 Gap)) Bad).
destruct Op as[->| ->];[now left|now right].
Qed.
End Qz243c.

Module Qz243d.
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
Import Qz239c Qz238c Qz22b1 Qz21bc Qz2388 Qz239b Qz2399 Qz243b Qz242d Qz2222 Qz239a Qz2387 Qz2398 Qzdb Qz3 Qz4ac Qz2a5 Qz13ce Qz13ae Qzd91 Qz150 Qz46 Qz2b2 Qze5 Qz13af Qzdf8 Qz2e3 Qzd8a Qz39b Qz1176 Qz4aa Qz17 Qz13a3 Qzdc8 Qz2b4 Qz504 Qzef7 Qz2ff Qz1c3f Qz7e Qz50 Qz51 Qz1957 Qz4b7 Qzeba Qz5 Qz1181 Qz2cd Qz1c4b Qz96d Qz1217 Qz162 Qzde9 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition readable_nested_transfer_rows (en:S)msg:=exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
gas_cell en msg 16=panSem.Word sender /\gas_cell en msg 32=panSem.Word recipient /\
readable_key bs tx anchor fence first en sender /\readable_key bs tx anchor fence first en recipient.

Lemma missing_readable_launch_rows (s en site:S) msg hp:
table_heap_frame s en hp hp ->
FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->gas_cell en msg off=gas_cell site msg off) ->
transfer_arguments s site msg -> ~readable_nested_transfer_rows en msg ->~readable_launch_rows s.
Proof.
intros Frame J Cells Args Miss (bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & sender & recipient &
(R & Ix & Fld & Links) & Log & From & To & A & B).
apply Miss;exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact(indexed_table_heap_frame s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|].
destruct(Args sender recipient From To)as(Send & Recv).
assert(Lift:forall key,readable_key bs tx anchor fence first s key ->readable_key bs tx anchor fence first en key).
{ intros key [K|K];[now left|right].
refine(created_key_keep s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(relocation_heap s en bs tx anchor fence first hp hp Frame X Y)). }
rewrite J,Cells,Cells by lia;exact(conj Log(conj Send(conj Recv(conj (Lift sender A) (Lift recipient B))))).
Qed.

Definition readable_start_mode (entry:S) (child cr msg:word 64):Prop:=
readable_nested_transfer_rows entry msg /\scratch_order (w2n cr)(globals entry) /\
fresh_logs_above entry child (cr+n2w 103)%w.

Definition readable_child_entry_mode (s t:S) ev rec tail root stack:Prop:=
exists entry final child cr msg out,
reached begin_generic s(function_body guestFn_frame_start)entry /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final /\
active_child entry child /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
w2n child+280<=w2n msg /\w2n msg+176<=w2n rec /\
gas_cell entry child 112=panSem.Word msg /\readable_start_mode entry child cr msg /\
transfer_arguments s entry msg /\
gas_cell entry msg 152=gas_cell s ev 168 /\gas_cell entry msg 160=gas_cell s ev 176 /\
memory entry cr=panSem.Word ev /\gas_cell entry cr 8=panSem.Word rec /\
gas_cell entry cr 16=panSem.Word(n2w 1) /\
current_chain entry child cr ((ev,rec)::tail) /\
nested_frames root (cr::stack)((child,cr)::(ev,rec)::tail) /\
upper_switch s entry ev rec /\
(output_fits_call s ev ->holds(suspended_output ev cr)(memory entry)) /\
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a).

Theorem readable_child_entry_mode_at (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->message_site_mode false s t ev rec ->
readable_launch_rows s ->
readable_child_entry_mode s t ev rec tail root stack.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0 ((Ev & Old & Emp0 & _) & _) Between
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len) Rows.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S0;injection S0 as <-.
destruct(output_open_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:ordered_arenas hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply ordinary_aligned_cell;rewrite(proj2 Ms)in Valid;exact Valid).
unfold ordered_arenas;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(returned_frame_open_length en opened ev msg fp msg _ frame Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:continuation_word en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(frame_open_separation en opened ev fp msg frame (proj1 Me) Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(mapped_preserved _ _ _ _ Open Me)as Mo.
pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(resume_output_marks begin_generic s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(frame_open_saved_link en opened ev rec(n2w 1)msg _ (proj1 Me) Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(frame_open_disjoint_memory en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom(load_cell_word en msg 40)(load_cell_word en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(opening_heap_frame en opened ev (n2w 1) msg hp fp msg _ Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite (Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->gas_cell entry msg i=gas_cell site msg i).
{ intros i I;apply HighCell;rewrite frame_slot_offset by lia;lia. }
assert(Final:memory_globals t=memory_globals final).
{ transitivity(memory_globals last);[exact(f_equal (@memory_globals _) Outer)|rewrite Last;exact Fin]. }
assert(Ev':active_child entry child)by(unfold active_child;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:gas_cell entry child 112=panSem.Word msg).
{ unfold gas_cell;rewrite Above;[exact Msg|rewrite frame_slot_offset by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite (Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i & I & ->);rewrite frame_slot_offset in H by lia;lia. }
pose proof(opening_keeps_registered en opened entry s msg (proj1 Me) Gen Gentry _ Open)as Registered.
assert(Q:readable_start_mode entry child cr msg).
{
- split.
+ apply NNPP;intro Miss.
refine(missing_readable_launch_rows s entry site msg hp _ _ (fun i I=>Fields i ltac:(lia)) Args Miss Rows).
* constructor.
-- exact Hp.
-- unfold heap_ptr_at;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _ (or_intror(or_introl eq_refl))).
-- exact(Registered _ (or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check (strlit "journal")(preserves_key (strlit "journal") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check en opened _ (proj1 Me) Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(opened_child_handle_layout en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3) Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5) Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(fresh_log_fields_memory_frame opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite frame_slot_offset in Later by lia;lia. }
destruct(frame_open_operand_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
assert(Offs:forall j,j=0 \/j=8 \/j=16 ->gas_cell entry cr j=gas_cell opened cr j).
{ intros j J;rewrite(Marks j J);unfold gas_cell;now rewrite(f_equal memory AF:memory ready=memory opened). }
assert(Par:memory entry cr=panSem.Word ev).
{ pose proof(Offs 0 (or_introl eq_refl))as Z;unfold gas_cell in Z;rewrite !(proj1 WORD_ADD_0) in Z;exact(eq_trans Z Parent). }
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Cut _))))))))).
split;[lia|];split;[exact Ptr|];split;[exact Q|];split.
- intros a b A B;rewrite !Fields by lia;exact(Args a b A B).
- rewrite (Fields 152 ltac:(lia)),(Fields 160 ltac:(lia)),(Offs 8 ltac:(auto)),(Offs 16 ltac:(auto)).
assert(Guard:upper_switch s entry ev rec).
{ refine(upper_trans s site entry ev rec Up _).
apply(message_upper site entry ev rec rec Fr0 Gap0 (N.le_refl _) (log_between_switch _ _ _ _ Up Between)).
intros a H _;apply HighCell;lia. }
refine(conj Addr(conj Stor(conj Par(conj OldRec(conj Tag _))))).
split.
+ refine(conj Ev'(conj Cur' _)).
refine(spill_child _ _ _ ev rec (n2w 1) _ _ _ _ (upper_spill s entry ev rec tail root stack Chain Nest Guard)).
* discriminate.
* refine(conj Par(conj _ (conj _ (load_cell_word entry cr 40)))).
-- rewrite Offs by auto;exact OldRec.
-- rewrite Offs by auto;exact Tag.
+ split;[apply allocated_child;assumption ||lia|].
split;[exact Guard|].
split.
* refine(output_at_resume s site ready entry ev cr sp Fr0 ltac:(lia) Zero Mark Keys Len Slots Saved OffArg Sz _).
intros a H;apply HighCell;lia.
* exact(conj Registered OlderEntry).
Qed.

Lemma readable_paid_opening (pre en mid:S) ev rec tail root stack:
mapped en ->guest_arenas en ->memory_globals en=memory_globals pre ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state pre ev rec ->
current_chain pre ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
log_between pre ev rec ->readable_launch_rows en ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
readable_child_entry_mode en mid ev rec tail root stack.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(executing_stack_data pre en ev rec Data Stack)as St.
assert(L:log_between en ev rec).
{ unfold log_between,gas_cell;rewrite (f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:current_chain en ev rec tail).
{ exact(conj (proj1(proj1 St))(conj (proj1(proj2(proj1 St)))
(spill_chain_memory pre en ev rec _ (f_equal fst Data) (proj2(proj2 Chain))))). }
exact(readable_child_entry_mode_at en mid ev rec tail root stack C Nest M Arena Fr Sep St L
(reached_message_site_mode false en mid ev rec (proj1 M) Arena Fr Sep St L Logic.I Gen) Rows).
Qed.
End Qz243d.

Module Qz243e.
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
Import Qz239d Qz2425 Qz2437 Qz2388 Qz23dc Qz243d Qz242d Qz2398 Qzdb Qz3 Qz2f5 Qz4ac Qz1247 Qz2cb Qz12c7 Qz13cc Qz13cd Qz13ae Qz46 Qze5 Qzd8a Qz22 Qz39b Qz1b8a Qz2f0 Qz45b Qz17 Qz946 Qz1b89 Qz1aa7 Qz2ff Qz60f Qz4b3 Qz1b82 Qz1b33 Qz2ee Qz1ec9 Qz19d Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz1ce6 Qzd8b Qz1b24 Qz2db Qz96d Qz64.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma readable_paid_prologue_word input ctxt s0 k lower (entry en:S) cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_frame_start) entry ->
lower<=clock(snd(evaluate(function_body guestFn_frame_start,entry))) ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->readable_start_mode entry child cr msg ->
reached(function_body guestFn_frame_start)entry prologue en ->state_frame en=state_frame entry ->
forall a,w2n cr<=w2n a ->transfer_call_frame en a.
Proof.
intros D start U P At Time Ev Fr Ptr Lo (Rows & Order & _) R F a High.
destruct(evaluate(prologue,en))as[r last]eqn:Body.
pose proof(reached_return_time _ _ _ _ R)as End;rewrite Body in End;cbn[snd]in End.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(Cut:lower<=clock last)by lia.
assert(Ev1:active_child en child)by(change(active_child(state_frame en)child);now rewrite F).
assert(Ptr1:gas_cell en child 112=Word msg)by(change(gas_cell(state_frame en)child 112=panSem.Word msg);now rewrite F).
assert(Ord:scratch_order (w2n a)(globals en)).
{ rewrite(f_equal globals F:globals en=globals entry).
destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct Rows as(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & sender & recipient &
Tables & Journal & From & To & A & B).
pose proof(indexed_transfer_tables_same_data entry en _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) F)
(f_equal memaddrs F)(f_equal be F) Tables)as Live.
assert(Lift:forall key,readable_key bs tx anchor fence first entry key ->readable_key bs tx anchor fence first en key).
{ intro key;apply readable_key_keep;intros X;apply owning_state_frame;exact F. }
rewrite <-(f_equal globals F:globals en=globals entry)in Journal.
unfold gas_cell in From,To;rewrite <-(f_equal memory F:memory en=memory entry)in From,To.
assert(Above:scratchStart<=w2n a)by lia.
intros p caller args body ls rt Seen Call Enter outcome t Eval Flow.
destruct(creation_transfer_switch input ctxt s0 k lower en r last child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient
D U P Pro Body Cut Ev1 Fr Ptr1 Live Journal
From To
(Lift sender A) (Lift recipient B) p caller args body ls rt Seen Call Enter outcome t Eval Flow)as(_ & _ & Keep).
refine(Keep a Above _).
intros w y rv Hit Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Seen Call Enter)as Move.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ (path_code _ _ C0 _ _ Pro) _ _ Seen)as Cx.
assert(E:body=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body caller _ _ _ _ _ Cx Enter);reflexivity).
rewrite E in Move.
pose proof(reached_trans _ _ _ _ _ _ Move Hit)as Read.
exact(returning_prologue_witness_separate input ctxt s0 k en w y rv a lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Pro Read Above Ord Exit).
Qed.
Lemma readable_paid_start_links input ctxt s0 k lower (s t:S) child cr msg out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
unpaired_releases_from Qz1d.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1d.entry_call (set_clock k s0) lower ->
lower<=clock t ->
reached Qz1d.entry_call (set_clock k s0)(function_body guestFn_frame_start)s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell s child 112=panSem.Word msg ->readable_start_mode s child cr msg ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return out),t) ->
active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
(forall a,observed_link child cr a ->memory t a=memory s a) /\
(forall i,i=72 \/i=80 ->gas_cell t cr i=gas_cell s cr i) /\
gas_cell t child 112=gas_cell s child 112.
Proof.
intros D U P Time R Ev Cur Fr Lo Gap Ptr Q Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D R (or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Protect:forall a,w2n cr<=w2n a ->(w2n a<=w2n cr+103 \/w2n child<=w2n a) ->
precompile_observed_cell_lh child a ->
forall en z r,reached(function_body guestFn_frame_start)s prologue en ->
state_frame en=state_frame s ->evaluate(prologue,en)=(r,z) ->finish_or_error r ->
memory z a=memory en a).
{ intros a Low Band Obs en z r Rp Frame Body Flow.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=reached_trans _ _ _ _ _ _ R Rp).
assert(Ce:code en=guest_table)by exact(path_code _ _ (proj1 M) _ _ Rp).
assert(Even:active_child en child)by(change(active_child(state_frame en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite frame_slot_offset by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z r child (cr+n2w 103)%w a lower D
Site Even Fr _ ltac:(lia) ltac:(lia) Above ltac:(lia) Body Flow ltac:(lia) _ _).
- change(fresh_logs_above(state_frame en)child (cr+n2w 103)%w);rewrite Frame;exact(proj2(proj2 Q)).
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
exact(readable_paid_prologue_word input ctxt s0 k lower s en cr child msg D U P R
ltac:(rewrite Run;exact Time) Ev Fr Ptr Lo Q Rp Frame w
ltac:(destruct Later as[->|H];lia) site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=guest_table)by exact(path_code _ _ Ce _ _ AtY).
assert(Target:b=precompile_dispatch)by(rewrite(Qz1247.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(initialized_dispatch_keeps_observed_cell_lh input ctxt s0 k site y args ls rt child a o v D
(Qz1a3.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(modexp_division_frame a Above)Eval Good). }
assert(Watch:forall a,observed_link child cr a ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
assert(B:w2n cr<=w2n a /\ (w2n a<=w2n cr+103 \/w2n child<=w2n a)).
{ destruct(proj1 A)as[(i & I & ->)|Hi];[rewrite frame_slot_offset by lia|];lia. }
refine(startup_protected_cell s t child cr a out M Em Ev Cur Fr Gap _
(Protect a (proj1 B)(proj2 B)(or_introl(or_introl(observation_outside child cr a Gap (proj1 A))))) Run).
split;[|exact(proj2 A)];intros i I.
apply separated_live_slot;[exact(observation_outside child cr a Gap (proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(startup_active_child s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(startup_protected_cell s t child cr (cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply(f_equal (@w2n 64))in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia.
* intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ apply Protect;[rewrite frame_slot_offset by lia;lia|rewrite frame_slot_offset by lia;lia|].
left;left;left;rewrite frame_slot_offset by lia;lia.
- refine(proj2(startup_protected_cell s t child cr (child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
* intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ apply Protect;[rewrite frame_slot_offset by lia;lia|rewrite frame_slot_offset by lia;lia|].
right;exists 112;auto. }
refine(proj1(Watch (cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.

Theorem readable_paid_child_started input ctxt s0 k lower (s t:S) ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
unpaired_releases_from Qz1d.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1d.entry_call (set_clock k s0) lower ->
lower<=clock t ->evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
reached Qz1d.entry_call (set_clock k s0) begin_generic s ->
frame_record ev ->w2n rec+104<=w2n ev ->log_between s ev rec ->
readable_child_entry_mode s t ev rec tail root stack ->active_switch s t ev rec tail.
Proof.
intros D U P Time Gen R Fr0 Sep Log (entry & final & child & cr & msg & out & At & Run & End & Ev & Cur &
Fr & Lo & Gap & Above & Size & Ptr & Q & Args & _ & _ & _ & _ & Tag & Chain & Nest & Up & Output & _).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Gen Run)as Tf.
destruct(readable_paid_start_links input ctxt s0 k lower entry final child cr msg out D U P ltac:(lia)
(reached_trans _ _ _ _ _ _ R At) Ev Cur Fr Lo Gap Ptr Q Run)as(E & C & Keep & Extra & Msg).
pose proof(f_equal fst End:memory t=memory final)as Mem.
pose proof(f_equal snd End:globals t=globals final)as G.
assert(Same:forall a,observed_link child cr a ->memory t a=memory entry a)by(intros a A;rewrite Mem;exact(Keep a A)).
assert(High:forall a,w2n child+280<=w2n a ->memory t a=memory entry a).
{ intros a H;apply Same;split;[now right|].
intro Eq;subst a;rewrite frame_slot_offset in H by(pose proof(w2n_lt child);lia);lia. }
exists child,cr,msg.
split.
- split;[now rewrite G|split;[now rewrite G|]].
exact(transport_spill_links entry t child cr _ _ (proj2(proj2 Chain)) (proj1(nested_link_cells _ _ _ _ _ Nest)) Same).
- split.
+ refine(eq_trans (Same (cr+n2w 16)%w _) Tag).
split;[left;exists 16;split;[lia|reflexivity]|].
intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt child);lia);lia.
+ split.
* refine(upper_trans s entry t ev rec Up _).
apply(message_upper entry t ev rec rec Fr0 Sep (N.le_refl _) (log_between_switch _ _ _ _ Up Log)).
intros a H _;apply High;lia.
* split;[unfold gas_cell;rewrite Mem;exact(eq_trans Msg Ptr)|].
split.
2:{ refine(conj Above(conj Size _));intro Fits.
refine(holds_local _ _ _ _ (Output Fits)).
intros a [(i & I & ->)|(i & I & ->)].
- apply High;pose proof(w2n_lt ev);destruct Fr0 as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- destruct I as[<-|I].
+ apply Same;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt child);lia);lia.
+ rewrite Mem;apply Extra;cbn in I;lia. }
intros a b A B;unfold gas_cell;rewrite !High by(rewrite frame_slot_offset by(pose proof(w2n_lt rec);lia);lia).
exact(Args a b A B).
Qed.
End Qz243e.

Module Qz243f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2365 Qz2252 Qz1f44 Qz23a5 Qz225a Qz232e Qz23a6 Qz21c1 Qz2432 Qz242d Qz234b Qz2321 Qz2325 Qz2257 Qz224f Qz1f41 Qz181b Qzd62 Qz1ca3 Qzdb Qz3 Qz1 Qz1569 Qz436 Qze5 Qzd8a Qz473 Qz22 Qzd57 Qzf42 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz1a2 Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).


Lemma readable_argument op (h x:S) ev site args p ls rt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->readable_current_key h x ev bs tx msg fence first ->
exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\readable_key bs tx msg fence first x addr.
Proof.
intros Op M Fr Ev At Site Here (vs & Av & Look & _) (pm & addr & Ptr & Safe & Old & Now & Key).
pose proof(binding_spine_path sender_site sender_clear sender_closed _ (proj1(sender_check op Op)) h x site (proj1 M) At Site)as Path.
destruct(sender_addresses_at h x ev op site Op M Fr Ev Path)as(pm' & to & Ptr' & Msg & To & Mode).
rewrite Ptr in Ptr';injection Ptr' as <-.
assert(Args:binding_args sender_site (funds_setup op)=Some args).
{ rewrite(binding_args_path _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_ & <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[from_target]=Some args)in Args;injection Args as <-.
cbn[extra.OPT_MMAP]in Av;unfold from_target in Av;cbn[eval]in Av;rewrite(increment_eval _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold gas_cell in Now;rewrite Now in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as <-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as <-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.


Theorem readable_sender input ctxt s0 k sys lower kb (h:S) op ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body(opcode_decl op))h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->active_child h ev ->state_frame h=state_frame s ->
guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
paid_key_failure s bs pl rows n bo arr tx log buf address msg fence first lo h (opcode_decl op) ev ->
paid_alive_failure s bs pl rows n bo arr tx log buf address msg fence first lo h (opcode_decl op) ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc
(rec & a & site & f & args & x & p & ls & rt & val & z &
Fr & Gap & Clear & Hand & Cell & Names & Here & At & LiveX & Enter & Run & Bad & Site & Lost).
destruct Names as[->| ->].
- exfalso.
destruct(readable_argument op h x ev site args p ls rt Op Mh Fr Ev At (Site eq_refl) Here Enter
(located_readable_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target & Addr & [K|(Al & _ & owns & R & Own)]).
{ exact(Bad eq_refl(ex_intro _ target(conj Addr K))). }
apply Lost.
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
exact(proj1(proj2(resident_account input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)) Le Run))).
- exists rec,a,site,args,x,p,ls,rt,val,z;repeat first[assumption|split].
exact(funds_alive_operand op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga (proj1 Cell) Root)
site x args p ls rt At Here Enter).
Qed.
End Loss.
End Qz243f.

Module Qz2440.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2365 Qz21c5 Qz2366 Qz236b Qz225b Qz225a Qz232e Qz21c1 Qz2432 Qz243f Qz242d Qz2322 Qz234b Qz2257 Qz224f Qz1f41 Qzd62 Qz1ca3 Qzdb Qz3 Qz1 Qz1569 Qz436 Qz46 Qze5 Qz248 Qzd8a Qz473 Qz22 Qzd57 Qz1192 Qz1bed Qzf42 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz1a2 Qz5f Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem readable_paid_account_site input ctxt s0 k sys h op ev rec a lower kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->active_child h ev ->state_frame h=state_frame s ->
guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->Live ev rec a x ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z /\record_words x z rec /\gas_cell z ev 32=gas_cell x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- destruct(readable_argument bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At (Sender eq_refl) Here Enter
(located_readable_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al & _ & owns & R & Own)].
2:{ destruct(resident_account input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)) Le Run)as(_ & New & High).
split;[exact New|].
destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:lookup_key en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(paid_getter input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(getter_record input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Addr:has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(funds_alive_operand op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga (proj1 Cell) Root)
site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
split.
+ exact(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(alive_record input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Qz2440.

Module Qz2441.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz2252 Qz2316 Qz23b2 Qz23b9 Qz21c8 Qz23b8 Qz225a Qz232e Qz2323 Qz2375 Qz21c1 Qz2251 Qz236d Qz2255 Qz2440 Qz242d Qz2322 Qz232f Qz21c6 Qz23b7 Qz2257 Qz223f Qz2240 Qz224f Qz21c7 Qz1f41 Qz2c8 Qzd62 Qz1ca3 Qz17dc Qzdb Qz3 Qz1569 Qzf91 Qzf8d Qz13ce Qz436 Qz46 Qze5 Qz2bf Qzdf8 Qz248 Qzd8a Qz473 Qz113c Qz22 Qzd57 Qz45b Qz45f Qz1f24 Qzf1e Qzf42 Qz17 Qz971 Qzdfe Qz944 Qz2ff Qz23b1 Qz60f Qz31f Qz7e Qz461 Qz50 Qz51 Qz1a3 Qz5 Qz1d Qzf70 Qz1a2 Qz2075 Qz5f Qz64.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma readable_paid_joint input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->readable_target bs tx msg fence first s ev ->(Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec) /\sender_length_frame op h ev /\
(forall z,evaluate(before_mark paid_expand_mark(function_body f0),h)=(None,z) ->
active_child z ev /\gas_cell z ev 32=gas_cell h ev 32).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(paid_sites_at s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init (proj1 Seed) Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>funds_record_lookup input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Fr Gap)as Lookup.
assert(Ev:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(readable_paid_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec (ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct Layout as(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,setup_plain x z ev ->(Links ev x /\Tables x /\target_cells s x ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x z ev msg Saved(target_plain x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
assert(High32:scratchStart<=w2n(ev+n2w 32)%w).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo.
pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Step:forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
forall x p ls rt v z,reached(before_mark funds_mark(function_body f0))h site x ->
Live ev rec a x ->Qz7e.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(v,z) ->finish_or_error v ->
Live ev rec a z /\record_words x z rec /\(f<>strlit "extend_memory" ->gas_cell z ev 32=gas_cell x ev 32)).
{ intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ split;[|tauto];exact(record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

enough(Live ev rec a z /\record_words x z rec /\gas_cell z ev 32=gas_cell x ev 32)as(J0 & J1 & J2)by exact(conj J0(conj J1(fun _=>J2))).
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply member_name_in in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(before_mark funds_mark(function_body f0))h q y ->
Live ev rec a y ->Qz7e.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\gas_cell z' ev 32=gas_cell y ev 32).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|Other].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
exact(conj Lz(conj W Len)). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+ assert(Key:setup_key (set_locals ls(dec_clock x)) ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ refine(funds_other_warm op h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(funds_masked_argument op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init) site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj (fun _=>Cold) _)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga)) Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
destruct Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split;[|exact(conj(record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)(High _ High32))].
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark funds_mark(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words x y rec /\gas_cell y ev 32=gas_cell x ev 32) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E Dom B (Lu & Ru & Len);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split;[intros i I|];unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);[exact(Ru i I)|exact Len].
* intros u y Fresh (Lu & Ru & Len);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_ & _ & _ & _ & Hi).
split;[|exact(eq_trans(Hi _ High32)Len)];exact(record_trans x u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp).
exact(conj Ly Kp).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp).
exact(conj Lz Kp). }
assert(Writers:forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
preserves_invocation(before_mark funds_mark(function_body f0))h Inv site f args).
{ intros site f args Name Here Sender x p ls rt v z Visit (I0 & Rx) Enter Body Good.
destruct(Step site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good)as(Lz & W & _).
exact(conj Lz(record_trans s x z rec Rx W)). }
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split.
- exact(paid_record_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h pre f0 r Kind Mh Writers InitH Run Flow).
- split.
2:{ intros z Exec.
assert(Cut:before_mark paid_expand_mark(before_mark funds_mark(function_body f0))=
before_mark paid_expand_mark(function_body f0))by(apply paid_nested_cut;destruct Kind as[->| ->];vm_compute;reflexivity).
rewrite <-Cut in Exec.
assert(Init32:gas_cell h ev 32=gas_cell s ev 32)by(unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s)).
rewrite Init32.
unshelve epose proof(paid_length_step s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h z f0 None Kind Mh _
(conj(proj1 InitH)Init32) Exec Logic.I)as(Iz & Len).
- intros site f args Name Here x p ls rt v y At (I0 & Lx) Enter Body Good.
assert(N:f<>strlit "extend_memory" /\f<>strlit "get_account" /\
(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")).
{ destruct Name as[Name| ->];[apply member_name_in in Name;cbn in Name;destruct Name as[<-|[<-|[<-|[]]]]|];
(split;[discriminate|split;[discriminate|first[left;reflexivity|right;right;reflexivity]]]). }
destruct N as(Ne & Ng & F).
destruct(Step site f args F Here ltac:(tauto) x p ls rt v y At I0 Enter Body Good)as(Ly & _ & L).
exact(conj Ly(eq_trans (L Ne) Lx)).
- exact(conj(proj1(proj1(proj1(proj2(proj1(proj1 Iz))))))Len). }
intros site x args p ls rt val z Path Mark Here Enter Body.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(before_mark_state _ _ _ _ _ Path)as(y & Exec & Eq).
destruct(paid_cut_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h y f0 None sender_site
Kind Mh (or_introl eq_refl) Writers InitH Exec Logic.I)as(Iy & _).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x
Fr Gap Cls Before After (eq_sym Eq) (eq_trans(proj2 Mx)(eq_sym(proj2(mapped_preserved _ _ _ _ Exec Mh))))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte)) Iy)as Ix.
exact(proj2(proj2(Accounts Cls Cell site _ args x p ls rt val z (or_introl eq_refl) Here At Ix Enter Body (fun _=>Mark)))).
Qed.
End Loss.
End Qz2441.

Module Qz2442.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz21c2 Qz239c Qz23c1 Qz20b8 Qz20b7 Qz2388 Qz23a7 Qz2063 Qz23a5 Qz23bb Qz225a Qz232e Qz21c1 Qz23a4 Qz2432 Qz2430 Qz2441 Qz243f Qz2434 Qz2248 Qz2397 Qz23b7 Qz1f41 Qz21ae Qz2398 Qz1f42 Qz1f55 Qzd62 Qz1ca3 Qzdb Qz3 Qz13ce Qz436 Qz1bf Qz1c5 Qze5 Qz2e3 Qz248 Qzd8a Qz473 Qz113c Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz45f Qzf42 Qz191 Qz17 Qz13a3 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz162 Qz1175 Qz5f.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.


Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition readable_paid_setup (s:S):Prop:=
forall d op h pre r,
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
(op=241 \/op=242) ->reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(before_mark funds_mark(function_body(opcode_decl op)),h)=(r,pre) ->
launch_flow r ->
exists ev rec,frame_record ev /\w2n rec+104<=w2n ev /\
executing_stack_state s ev rec /\executing_stack_state pre ev rec /\
gas_cell pre ev 112=gas_cell s ev 112 /\preserves_regions s pre bs tx msg fence first /\
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
readable_launcher bs tx msg fence first pre /\
(readable_current_key h pre ev bs tx msg fence first /\indexed_transfer_tables pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\log_between pre ev rec /\
(exists tail root stack,current_chain pre ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
(exists hp,heap_ptr_at pre hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\w2n hp<=scratchStart /\paid_tables bs pl rows n bo arr tx log buf msg fence first pre)) /\
(forall target u t rv,caller_path funds_mark target u(function_body(opcode_decl op))h ->
evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return rv),t) ->
paid_output_ready u ev) /\
(forall t,readable_switch_evidence pre t bs tx msg fence first ->readable_launcher bs tx msg fence first t).

Lemma reached_readable_paid_setup input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
transaction_fields_after_record x tx ->readable_launcher bs tx msg fence first (dec_clock x) ->
log_ready x bs tx msg fence first ->
(forall h,state_frame h=state_frame x ->copy_ready h) ->readable_paid_setup (dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) Joint TxOrder Old Logs Range
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(storage_layout_frame start x (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(active_child x ev)in Ev;unfold active_child in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold active_child in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite (f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite (f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(initialized_dispatch_key_order input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(paid_lookup (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qzf42.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder (proj1(proj2 Old))):
paid_tables bs pl rows n bo arr tx log buf msg fence first (dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:quiet_prefix_ok (dec_clock x) pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(no_paid_alive (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(readable_sender (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(reduce_paid_getter (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(paid_accounts_only (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(reduce_paid_price (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(paid_loss (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }
destruct(readable_paid_joint (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op r ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow
Before After Buf Arena Fr Gap (proj1 Xs) LayoutTick Init Safe Seed Target)
as(((((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _) & Keep) & Sender & Watch).
exists ev,rec;refine(conj Fr(conj Gap(conj (proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(setup_upper (dec_clock x) pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell (dec_clock x) msg i).
{ intros i [<-|I];[exact Msg|].
refine(saved_handles (dec_clock x) pre ev msg (proj2(proj2 Linked)) (proj2(proj2 New)) _ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up)) j ltac:(cbn;lia)). }
split.
- refine(readable_local (dec_clock x) pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack) _
(regions_to_reserved _ _ _ _ _ _ _ Pres) Handles (fun i I=>Keep i ltac:(lia)) Slot (fun _=>Marks) Old).
intros q ([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws & item & L & _ & _ & _ & _ & _ & _ & Rows).
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo L
(proj1(proj2 Ok)L Rows) (proj1 IxPre) OrderPre Marks)as(Tables & Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exact(located_readable_current_key (dec_clock x) h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target (conj Msg High) Pres). }
split;[exact(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj (proj1(proj1 Stack))(conj (proj1(proj2(proj1 Stack)))
(upper_spill (dec_clock x) pre ev rec tail root stack (conj Ev(conj Cur Spill)) Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1 & _ & _ & _ & Hp1 & _ & Hi1 & _ & AA & BB & CC & DD & _).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _ (conj _ (conj Hi1 (conj IxPre(conj OrderPre Marks))))));lia. }
split.
{ intros target u t rv Path Run.
refine(paid_output_at_funds op h t u ev rv target Op Mh Fr Eh _ _ (Range h H) Run Watch Path _).
- change(placed_frame_buffer(state_frame h)ev);rewrite H;exact Buf.
- change(guest_arenas(state_frame h));rewrite H;exact Arena.
- intros next;exact(length_to_funds op h next u ev rec target Op (proj1 Mh) Fr Gap Sender). }
intro t.
exact(readable_setup_switch (dec_clock x) pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (reserved_log_transfer x (dec_clock x) _ _ _ _ _ _ eq_refl (Logs ev Ev))
(proj1 Stack) Up Pres Handles Old).
Qed.
End Setup.
End Qz2442.

Module Qz2443.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz239d Qz231f Qz2388 Qz2399 Qz1f44 Qz23bb Qz243a Qz2432 Qz243b Qz2430 Qz243c Qz243e Qz243d Qz2442 Qz2438 Qz2434 Qzd62 Qz1ca3 Qzdb Qz3 Qz1c5 Qz2e3 Qz248 Qzd8a Qz473 Qz191 Qz17 Qz90 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz96d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Definition readable_actual_launch bs tx msg fence first y op (h t:S) r:Prop:=
let body:=function_body(opcode_decl op) in
readable_active bs tx msg fence first op h t r /\
((op=241 \/op=242) ->
exists pre u target ev en mid value,
evaluate(before_mark funds_mark body,h)=(None,pre) /\
caller_path funds_mark target u body h /\memory_globals pre=memory_globals u /\
readable_prefix_ready bs tx msg fence first u /\r=Some(panSem.Return value) /\
reached body h begin_generic en /\active_child en ev /\memory_globals en=memory_globals u /\
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
state_frame t=state_frame mid /\state_frame y=state_frame mid /\
paid_addresses u en /\(paid_output_ready u ev ->output_fits_call en ev) /\readable_launch_rows en /\
(exists rec tail root stack,current_chain pre ev rec tail /\
readable_child_entry_mode en mid ev rec tail root stack /\active_switch en mid ev rec tail) /\
~readable_switch_evidence pre mid bs tx msg fence first).

Lemma readable_actual_launch_at input ctxt s0 k lower (s y:S) bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_iteration s ->
lower<=clock(snd(evaluate(frame_iteration,s))) ->
(forall en,reached frame_iteration s begin_generic en ->guest_arenas en) ->
mapped s ->readable_paid_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
launch_handler s y (readable_paid_or_create bs tx msg fence first) ->
launch_handler s y (readable_actual_launch bs tx msg fence first y).
Proof.
intros D start U P Iter Time Arenas M Setup (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Rest & Gap) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj Rest _) End))))))))).
intro Op.
destruct(Gap Op)as[(ex & Early & Bad)|(pre & Exec & Cases)].
{ destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Early eq_refl)
as(ev & rec & _ & _ & _ & _ & _ & _ & _ & Now & _);exact(False_rect _ (Bad Now)). }
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)
as(ev & rec & Fr & Sep & Old & Stack & _ & _ & _ & Now & (Input & T & J & _) & Log & (tail & root & stack & Chain & Nest & _) & _ & Recover).
destruct Cases as[NotReady|(u & target & e & Origin & Data & Ready & en & mid & value &
Ret & Reach & Act & Eq & Gen & Out & Addresses & Output)].
{ exfalso;apply NotReady;split;[exact Now|exists ev,rec;auto]. }
assert(Y:state_frame y=state_frame mid).
{ destruct End as[(v & _ & F)|(ex & z & v & Err & _)];[exact(eq_trans F Out)|congruence]. }
exists pre,u,target,e,en,mid,value.
refine(conj Exec(conj Origin(conj Data(conj Ready(conj Ret(conj Reach(conj Act(conj Eq
(conj Gen(conj Out(conj Y(conj Addresses(conj Output _))))))))))))).
assert(Rows:readable_launch_rows en).
{ refine(handler_readable_launch_rows _ _ _ _ _ _ Exec Reach Data (eq_trans Eq(eq_sym Data)) Addresses _).
refine(readable_input_rows h pre u ev (opcode_decl(w2n b)) target bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first _ (path_mapped _ _ _ _ M
(reached_trans _ _ _ _ _ _ Site Path)) Fr _ Origin T J Input).
+ destruct Op as[->| ->];[now left|now right].
+ change(active_child(state_frame h)ev);rewrite E;exact(proj1(proj1 Old)). }
split;[exact Rows|split].
- assert(Same:memory_globals en=memory_globals pre)by exact(eq_trans Eq(eq_sym Data)).
assert(A:active_child en ev).
{ unfold active_child;rewrite(f_equal snd Same:globals en=globals pre);exact(proj1(proj1 Stack)). }
unfold active_child in Act,A;rewrite A in Act;injection Act as <-.
pose proof(reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path Reach))as R.
pose proof(readable_paid_opening pre en mid ev rec tail root stack (path_mapped _ _ _ _ M R) (Arenas en R)
Same Fr Sep Stack Chain Nest Log Rows Gen)as Opened.
exists rec,tail,root,stack;refine(conj Chain(conj Opened _)).
pose proof(reached_return_time _ _ _ _ R)as Bound;rewrite Gen in Bound;cbn[snd]in Bound.
refine(readable_paid_child_started input ctxt s0 k lower en mid ev rec tail root stack D U P ltac:(lia)
Gen (reached_trans _ _ _ _ _ _ Iter R) Fr Sep _ Opened).
unfold log_between,gas_cell;rewrite(f_equal fst Same:memory en=memory pre);exact Log.
- intro Sw;apply(proj2(proj2 Rest)).
exact(readable_same bs tx msg fence first mid t Out (Recover mid Sw)).
Qed.
End Qz2443.

Module Qz2444.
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
Import Qzf61 Qz239d Qz239f Qz2437 Qz1f45 Qz21c0 Qz21bc Qz2399 Qz1f44 Qz21c1 Qz2432 Qz2434 Qz242d Qz2322 Qz1a59 Qz2387 Qzd59 Qz1ca3 Qzdb Qz3 Qz2f5 Qz1 Qz46 Qze5 Qz2e3 Qzd8a Qz1176 Qz99a Qz191 Qz17 Qz7e Qz51 Qz1957 Qz1a51 Qz5 Qz1181 Qz96d Qz162 Qzde9 Qz889.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition readable_paid_keys (pre en:S) bs tx msg fence first:Prop:=
exists sender recipient,has_word en(strlit "caller")sender /\has_word en(strlit "to")recipient /\
readable_key bs tx msg fence first pre sender /\readable_key bs tx msg fence first pre recipient.

Lemma paid_keys_from_path (h pre u en:S)ev f tgt bs tx anchor fence first:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->frame_record ev ->active_child h ev ->
caller_path funds_mark tgt u(function_body f)h ->memory_globals pre=memory_globals u ->
paid_addresses u en ->readable_current_key h pre ev bs tx anchor fence first ->
readable_paid_keys pre en bs tx anchor fence first.
Proof.
intros Kind M Fr Ev Path Data (sender & recipient & From & Dest & LocalTo & Case)
(pm & addr & Ptr & Safe & Old & New & Key).
assert(A:handler_addresses h u ev).
{ destruct Kind as[->| ->].
- exact(funds_addresses h u ev 241 tgt(or_introl eq_refl)M Fr Ev Path).
- exact(funds_addresses h u ev 242 tgt(or_intror eq_refl)M Fr Ev Path). }
destruct A as(p & to & P & Msg & To & Cases).
rewrite Ptr in P;injection P as <-.
assert(R:readable_key bs tx anchor fence first pre recipient).
{ unfold has_word in LocalTo,To;rewrite To in LocalTo;injection LocalTo as <-.
destruct Cases as[->|Field];[left;exact(frame_buffer_separated ev bs Fr)|].
specialize(Field Safe);rewrite Old in Field;now injection Field as <-. }
exists sender,recipient;refine(conj From(conj Dest(conj _ R))).
destruct Case as[->|Field];[exact R|].
specialize(Field pm Msg);unfold gas_cell in New,Field;rewrite (f_equal fst Data:memory pre=memory u),Field in New.
now injection New as <-.
Qed.

Lemma readable_paid_entry_tables (pre en entry:S) cm bs pl rows n bo arr tx log builder msg fence first:
mapped en ->memory_globals en=memory_globals pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached begin_generic en(function_body guestFn_frame_start)entry ->
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->readable_paid_keys pre en bs tx msg fence first ->
indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
switch_heap pre entry bs tx msg fence first /\
indexed_transfer_tables entry bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\
exists sender recipient,gas_cell entry cm 16=panSem.Word sender /\gas_cell entry cm 32=panSem.Word recipient /\
readable_key bs tx msg fence first entry sender /\readable_key bs tx msg fence first entry recipient.
Proof.
intros M E D B Reach Keys Low Args
(sender & recipient & From & To & A & C)
(R & Ix & Fld & Links) J.
pose proof R as(hp & old & fresh & warm & Ptr & Al & Lim & _ & _ & _ & Size & High & _).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I;rewrite(Keys _ I);now rewrite(f_equal snd E:globals en=globals pre). }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a).
{ intros a H;rewrite(Low a ltac:(lia));now rewrite(f_equal fst E:memory en=memory pre). }
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold heap_ptr_at;rewrite (K _ (or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _ (or_intror(or_introl eq_refl))).
- exact(K _ (or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(indexed_table_heap_frame pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(runtime_tables_heap_frame pre entry _ _ _ _ _ _ Rt D B K L)|split].
+ intros i I;apply L;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+ destruct Tables as(_ & _ & _ & Post);split;apply Post;cbn[Qz889.tx_rows List.In];tauto.
- split;[exact Tables|split].
+ assert(Q:keeps_key(strlit "journal")after_init_name begin_generic=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ (proj1 M) Q Reach)),
(f_equal snd E:globals en=globals pre);exact J.
+ destruct(Args sender recipient From To)as(Snd & Rec).
exists sender,recipient;refine(conj Snd(conj Rec _)).
assert(P:preserves_reservations pre entry bs tx msg fence first).
{ intros owns Rt;exact(runtime_tables_heap_frame pre entry _ _ _ _ _ _ Rt D B K L). }
exact(conj(readable_key_keep pre entry _ _ _ _ _ sender P A)(readable_key_keep pre entry _ _ _ _ _ recipient P C)).
Qed.

Lemma readable_paid_switch_evidence (pre en t:S) ev rec tail bs pl rows n bo arr tx log buf msg fence first:
memory_globals pre=memory_globals en ->current_chain pre ev rec tail ->
paid_tables bs pl rows n bo arr tx log buf msg fence first pre ->readable_paid_keys pre en bs tx msg fence first ->
active_switch en t ev rec tail ->output_fits_call en ev ->
switch_heap pre t bs tx msg fence first ->readable_switch_evidence pre t bs tx msg fence first.
Proof.
intros Data Chain Tables
(sender & recipient & From & To & _ & Key)
(child & cr & cm & Now & Tag & Up & Slot & Args & Low & High & Out)
Fits (Pres & Msg & Marks).
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj (Out Fits)(conj _ _)))))))).
- unfold upper_switch,above_active_frame,record_words,gas_cell.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,recipient;refine(conj Slot(conj (proj2(Args sender recipient From To))(conj (readable_key_keep pre t bs tx msg fence first recipient Pres Key)(or_intror _)))).
rewrite frame_slot_offset by(pose proof(w2n_lt rec);lia);lia.
- rewrite Tag;discriminate.
Qed.
End Qz2444.

Module Qz2445.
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
Import Qz239f Qz2425 Qz2437 Qz21bc Qz23e8 Qz23e2 Qz23e5 Qz23e4 Qz2444 Qz243e Qz243d Qz1a59 Qzd62 Qzdb Qz3 Qz13ae Qz46 Qze5 Qzdf8 Qzd8a Qz22 Qz2f0 Qz45b Qz17 Qz2ff Qz60f Qz2ee Qz31f Qz7e Qz9ff Qz50 Qz51 Qz1957 Qz1a3 Qz5 Qz1181 Qz1d Qz96d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).



Lemma readable_paid_prologue_tables input ctxt s0 k lower (en entry p:S) child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start begin_generic en ->
memory_globals en=memory_globals pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached begin_generic en(function_body guestFn_frame_start)entry ->
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->readable_paid_keys pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word cm ->
reached(function_body guestFn_frame_start)entry prologue p ->state_frame p=state_frame entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
Ready p /\
forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
Ready t.
Proof.
intros D start U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(readable_paid_entry_tables pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root) Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
split;[exact Seed|].
destruct Seed as(Tp & R & K & Links).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
destruct(creation_transfer_switch input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Whole Time ltac:(unfold active_child;rewrite G;exact Ev) Fr (eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C) site s args body ls rt
Reach Here Enter outcome t Run Good)as(Tt & (Rt & Kt & Lt) & _).
split;[exact Tt|split;[intros owns Init;exact(Rt owns(R owns Init))|]].
split;[intros i I;exact(eq_trans(Kt i I)(K i I))|exact Lt].
Qed.
Lemma readable_paid_child_heap input ctxt s0 k lower (en t:S) ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start begin_generic en ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys pre en bs tx msg fence first ->readable_child_entry_mode en t ev rec tail root stack ->
memaddrs t=memaddrs en ->be t=be en ->Ready t.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Older) Dt Bt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).
apply(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first final t End
(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(paid_start_post pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(reached_return_time _ _ _ _ Pro))as TimeP.
destruct(readable_paid_prologue_tables
input ctxt s0 k lower en entry p child cm D U P Root Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(paid_prologue_writers pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ Seed Body Flow TimeP Move
(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End Prologue.
End Qz2445.

Module Qz2446.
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
Import Qz231f Qz2245 Qz20b7 Qz20fe Qz2097 Qz2063 Qz243a Qz2430 Qz2443 Qz243c Qz2445 Qz2444 Qz2442 Qz22f6 Qz1f41 Qz1f55 Qzd62 Qz3 Qz436 Qz1c5 Qz1c6 Qzdf8 Qzd8a Qz473 Qz22 Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz90 Qz2ff Qz60f Qz63b Qz7e Qz9ff Qz50 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz1175 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition readable_creation_only bs tx msg fence first op (h t:S) (_:option(result 64)):Prop:=
(op=240 \/op=245) /\readable_launcher bs tx msg fence first h /\~readable_launcher bs tx msg fence first t.

Lemma readable_paid_residual_at input ctxt s0 k lower (s y:S) bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_iteration s ->
lower<=clock(snd(evaluate(frame_iteration,s))) ->
readable_paid_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
launch_handler s y (readable_actual_launch bs tx msg fence first y) ->
launch_handler s y (readable_creation_only bs tx msg fence first).
Proof.
intros D start U P Iter Time Setup (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Rest & Gap) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj _ (proj2 Rest)) End))))))))).
destruct(proj1 Rest)as[Create|[Create|Op]];[now left|now right|exfalso].
destruct(Gap Op)as(pre & u & target & ev & en & mid & value & Exec & Origin & Data & Ready &
Ret & Reach & Act & Eq & Gen & Out & Y & Addresses & Output & Rows & Switch & Bad).
destruct Switch as(rec & tail & root & stack & Chain & Entry & Active).
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)
as(e & c & Fr & _ & Old & Stack & _ & _ & _ & _ & (Input & Indexed & Journal & Low) & _ &
(l & a & j & _ & _ & hp & _ & _ & _ & _ & Tables) & Bound & _).
assert(Same:e=ev).
{ assert(A:active_child pre e)by exact(proj1(proj1 Stack)).
unfold active_child in A;rewrite(proj1 Chain)in A;now injection A. }
subst e;rewrite Ret in Run.
pose proof(reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path Reach))as R.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre).
{ rewrite Dp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Iter (reached_trans _ _ _ _ _ _ Site Path)))as Mh.
now rewrite(proj2(path_mapped _ _ _ _ Mh Reach)),(proj2 Mh). }
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
assert(Keys:readable_paid_keys pre en bs tx msg fence first).
{ refine(paid_keys_from_path h pre u en ev (opcode_decl(w2n b)) target _ _ _ _ _
_ (path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Iter (reached_trans _ _ _ _ _ _ Site Path)))
Fr _ Origin Data Addresses Input).
- destruct Op as[->| ->];[now left|now right].
- change(active_child(state_frame h)ev);rewrite E;exact(proj1(proj1 Old)). }
pose proof(proj2(readable_paid_child_heap pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
input ctxt s0 k lower en mid ev rec tail root stack D U P (reached_trans _ _ _ _ _ _ Iter R)
(eq_trans Eq(eq_sym Data)) De Be (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ R)) Low Indexed Journal
Keys Entry Dt Bt))as Heap.
apply Bad.
exact(readable_paid_switch_evidence pre en mid ev rec tail bs pl rows n bo arr tx log buf msg fence first
(eq_trans Data(eq_sym Eq)) Chain Tables Keys Active (Output (Bound target u t value Origin Run)) Heap).
Qed.
Theorem readable_paid_step input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb (x y:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
(forall en,reached Qz1d.entry_call start frame_loop en ->cut<=clock en ->guest_arenas en) ->
past_meter head cut ->
(forall z,Qzf43.driver_prefix head z ->cut<clock z ->
transaction_fields_after_record z tx /\
log_ready z bs tx msg fence first /\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
let H:=fun z=>separated_head start bs pl rows n bo arr tx log buf address msg fence first lo z /\
banked_buffer_head start z /\joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock z) in
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->cut<=clock y ->clock y<clock x ->
H x ->H y ->readable_launcher bs tx msg fence first (dec_clock x) ->~readable_launcher bs tx msg fence first y ->
record_launch (dec_clock x) y ->
launch_handler (dec_clock x) y (readable_creation_only bs tx msg fence first).
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Earlier H Path On Run Low Less
(Sep & Bank & J) Post Old Bad Launch.
destruct(Earlier x Path ltac:(lia))as(Fields & Logs & Layout).
pose proof(reached_trans _ _ _ _ _ _ Route(buffer_prefix_reached head x Path))as Loop.
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(reached_trans _ _ _ _ _ _ Sys Iter)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mx.
pose proof(reached_readable_paid_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower x kb D U P Sys Iter Time Floor Key Before After
(Arena x (reached_trans _ _ _ _ _ _ Sys Loop) ltac:(lia)) Layout Sep Bank J Fields Old Logs
(fun h Eq=>proj1(meter_ranges x h (Credit x Path On ltac:(lia)) Eq)))as Setup.
assert(Bound:lower<=clock(snd(evaluate(frame_iteration,dec_clock x))))by exact(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Iter)).
assert(Arenas:forall en,reached frame_iteration (dec_clock x) begin_generic en ->guest_arenas en).
{ intros en R.
pose proof(reached_trans _ _ _ _ _ _ Iter R)as At.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys At) _).
exact(N.le_trans _ _ _ Time (reached_exit_clock _ _ _ _ At)). }
refine(readable_paid_residual_at input ctxt s0 k lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D U P Root Bound Setup _).
refine(readable_actual_launch_at input ctxt s0 k lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D U P Root Bound Arenas Mx Setup _).
refine(readable_paid_or_create_at start _ _ bs pl rows n bo arr tx log buf address msg fence first lo Mx (proj1 Post) Arenas Bad _).
exact(readable_launch_step input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb x y
D Sys Route U P Time Floor Before After Key Arena Credit Earlier Path On Run Low Less (conj Sep(conj Bank J)) Post Old Bad Launch).
Qed.
End Qz2446.

Module Qz2447.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz232b Qz2327 Qz2324 Qz235d Qz232a Qz2326 Qz2329 Qz231f Qz2435 Qz2430 Qz2446 Qz242d Qz1843 Qzdb Qz1c2a Qz3 Qz1 Qz1cad Qz1cae Qz18c1 Qz1bf Qz46 Qz1c5 Qz2b2 Qze5 Qz1c2 Qz7f Qzd8a Qz1a8a Qz1cab Qz191 Qz17 Qz944 Qz90 Qz2ff Qz7e Qz50 Qz51 Qz5 Qzfbf Qz1a2 Qz64.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Definition readable_creation_gap bs tx msg fence first op (h t:S) r:Prop:=
readable_launcher bs tx msg fence first h /\~readable_launcher bs tx msg fence first t /\
((op=240 /\creation_trace h t false r) \/ (op=245 /\creation_trace h t true r)).

Lemma readable_creation_gap_at (s y:S) bs tx msg fence first:
mapped s ->launch_handler s y (readable_creation_only bs tx msg fence first) ->
launch_handler s y (readable_creation_gap bs tx msg fence first).
Proof.
intros M (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Op & Good & Bad) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Site) Path)as Mh.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v & Eq & _)|(ex & z & q & Eq & _)];[left;now exists v|right;now exists ex]. }
refine(conj Good(conj Bad _)).
destruct Op as[Op|Op];rewrite Op in Run.
- left;exact(conj Op(creation_run h t false r Mh Flow Run)).
- right;exact(conj Op(creation_run h t true r Mh Flow Run)).
Qed.
Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Definition readable_create_loss (s h t:S) second r:Prop:=
exists pre u ls rt mid,
evaluate(creation_prefix second,h)=(None,pre) /\memory_globals pre=memory_globals u /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body(set_locals ls(dec_clock u)) /\
creation_outcome u(set_locals ls(dec_clock u))mid t r /\
readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo s h pre second.

Definition readable_create_residual (s:S) op (h t:S) r:Prop:=
readable_launcher bs tx msg fence first h /\~readable_launcher bs tx msg fence first t /\
((op=240 /\readable_create_loss s h t false r) \/ (op=245 /\readable_create_loss s h t true r)).

Lemma reached_readable_create_loss (s y:S):
readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
launch_handler s y (readable_creation_gap bs tx msg fence first) ->
launch_handler s y (readable_create_residual s).
Proof.
intros Setup (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Good & Bad & Cases) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
assert(Step:forall second,reached frame_dispatch_call (frame_call_state(before_selection s)pc)(creation_body second)h ->
creation_trace h t second r ->readable_create_loss s h t second r).
{ intros second Hit [(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Origin & Enter & Root & Outcome)].
- destruct(Setup _ second _ _ _ Site eq_refl Hit E Early eq_refl)as(ev & rec & _ & _ & _ & _ & _ & _ & _ & Ok & _).
contradiction.
- exists pre,u,ls,rt,mid.
exact(conj Exec(conj Data(conj Origin(conj Enter(conj Root(conj Outcome
(Setup _ second _ _ _ Site eq_refl Hit E Exec Logic.I))))))). }
destruct Cases as[(Op & Trace)|(Op & Trace)];rewrite Op in Path.
- left;exact(conj Op(Step false Path Trace)).
- right;exact(conj Op(Step true Path Trace)).
Qed.
End Loss.
Lemma readable_sender_path (en x:S) ev bs tx msg fence first:
code en=guest_table ->frame_record ev ->active_child en ev ->empty_word en ->
readable_target bs tx msg fence first en ev ->w2n msg+176<=scratchStart ->
caller_path account_mark sender_site x gc_body en ->
clear_step en x ev /\exists addr,has_word x(strlit "sender_address")addr /\(readable_key bs tx msg fence first en addr /\exists pm,gas_cell en ev 112=panSem.Word pm /\gas_cell en pm 32=panSem.Word addr).
Proof.
intros C Fr Ev (w & Empty) (pm & addr & Ptr & Field & Key & Loc) Bound Path.
rewrite sender_shape in Path.
destruct(Qz18c1.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
pose proof(if_raise_skip _ _ _ _ _ Guard)as ->.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & _ & P1).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & Emp & P2).
destruct(Qz18c1.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
unfold sender_read in P3.
destruct(caller_path_dec _ _ _ _ _ _ _ _ P3 eq_refl)as(m & Read & P4).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P4 eq_refl)as(v & ReadAddr & Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
subst x.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _).
destruct(creation_clear_data (set_var(strlit "empty")empty(set_var(strlit "call_data")cd en)) y ev w C Ev Empty Clear)as(G & W).
change(globals y=globals en)in G.
change(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory y a=memory en a)in W.
split;[exact(conj G(conj D(conj B W)))|].
assert(Ey:active_child y ev)by(unfold active_child;rewrite G;exact Ev).
assert(P:gas_cell y ev 112=panSem.Word pm).
{ unfold gas_cell;rewrite W;[exact Ptr|].
intros i I Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
assert(A:gas_cell y pm 32=panSem.Word addr).
{ unfold gas_cell;rewrite W;[exact Field|].
intros i I Eq;apply(f_equal (@w2n 64))in Eq.
destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;cbn in I.
rewrite (frame_slot_offset ev i)in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Loc as[->|Top];[rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;change(scratchStart)with 2952790016 in Bound;lia)|];lia. }
pose proof(Qz1a8a.loaded_word y _ _ pm m (gas_address_eval y _ _ 112 Ey) P Read)as ->.
set(z:=set_var(strlit "msg")(ValWord pm)y)in *.
assert(M:has_word z(strlit "msg")pm)by(unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Qz1a8a.loaded_word z _ _ addr v (increment_eval z _ _ (n2w 32) M) A ReadAddr)as ->.
exists addr;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Key(ex_intro _ pm(conj Ptr Field)))].
Qed.
Definition readable_sender_getter (en mid:S) ev bs tx msg fence first r:Prop:=
exists x ls rt z val last addr,
caller_path account_mark sender_site x gc_body en /\reached gc_body en sender_site x /\clear_step en x ev /\
Qz7e.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt /\
reached gc_body en(function_body guestFn_get_account)(set_locals ls(dec_clock x)) /\
has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\(readable_key bs tx msg fence first en addr /\exists pm,gas_cell en ev 112=panSem.Word pm /\gas_cell en pm 32=panSem.Word addr) /\
evaluate(function_body guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
reached gc_body en after_sender(set_var(strlit "sender")val(set_locals(locals x)z)) /\
evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\
state_frame mid=state_frame last.

Lemma readable_sender_getter_run (en mid:S) ev msg bs tx fence first r:
mapped en ->frame_record ev ->active_child en ev ->empty_word en ->
readable_target bs tx msg fence first en ev ->w2n msg+176<=scratchStart ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
sender_run en mid r ->readable_sender_getter en mid ev bs tx msg fence first r.
Proof.
intros M Fr Ev Emp Target Bound Flow (x & y & Path & Site & Bind & Exit).
destruct(readable_sender_path en x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target Bound Path)as(Clear & addr & A & Key).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
rewrite sender_binding in Bind.
enough(exists b ls rt z val last,Qz7e.entry_call x(strlit "get_account")sender_args b ls rt /\
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\
state_frame y=state_frame last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ pose proof Entry as(vs & Args & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
exists x,ls,rt,z,val,last,addr.
refine(conj Path(conj Site(conj Clear(conj Entry(conj _ (conj _ (conj Key(conj Run(conj _ (conj Tail(eq_trans Exit End))))))))))).
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ x _ _ _ Entry)).
- cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-;reflexivity|discriminate Look].
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Run Shape Ty)). }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(Qz1cae.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(Qz1cae.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:evm_quiet_fn(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(b,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ sender_args b ls rt(proj1 Mx)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).

Definition readable_sender_loss (s h t:S) second r:Prop:=
exists pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) /\state_frame pre=state_frame en /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body en /\creation_outcome u en mid t r /\
Ready s h pre second /\evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ev,active_child pre ev ->readable_sender_getter en mid ev bs tx msg fence first o).

Lemma readable_sender_loss_at (s h t:S) second r:
mapped h ->~Launch t ->
readable_create_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->
readable_sender_loss s h t second r.
Proof.
intros M Bad (pre & u & ls & rt & mid & Exec & _ & Path & Entry & Site & Out & Setup).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path)as(z & E & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof Setup as(ev & rec & Fr & _ & _ & ((Ev & _ & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail & root & stack & _ & _ & hp & _ & _ & Room & Cap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Good)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame t=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Run].
- exfalso;apply Bad;exact(readable_same _ _ _ _ _ en t(eq_trans (Throw ex Fail)Back)Le).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold active_child in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Run). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.

Definition readable_sender_residual (s:S) op (h t:S) r:Prop:=
Launch h /\~Launch t /\
((op=240 /\readable_sender_loss s h t false r) \/ (op=245 /\readable_sender_loss s h t true r)).

Lemma reached_readable_sender_loss (s y:S):
mapped s ->launch_handler s y (readable_create_residual bs pl rows n bo arr tx log buf address msg fence first lo s) ->
launch_handler s y (readable_sender_residual s).
Proof.
intros M (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Good & Bad & Cases) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Site) Path)as Mh.
destruct Cases as[(Op & Trace)|(Op & Trace)].
- left;exact(conj Op(readable_sender_loss_at s h t false r Mh Bad Trace)).
- right;exact(conj Op(readable_sender_loss_at s h t true r Mh Bad Trace)).
Qed.
End Loss.
End Qz2447.

Module Qz2448.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz993 Qzefc Qzf0a Qz3 Qz1 Qzf16 Qz436 Qze5 Qz22 Qz17 Qze93 Qz2ff Qz60f Qz7e Qzf17 Qz50 Qzeff Qz684 Qz2041 Qz11a1 Qzd6c Qz5 Qz1cca Qz9fd Qzf76 Qz1d Qz6b0 Qz1194.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Local Opaque guestAst guest_table evaluate.
Theorem resident_access_rows {scope:prog 64} input ctxt s0 k sys en mark after result target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys scope en ->
reached scope en (after_account_mark(function_body guestFn_get_account_optional))after ->
runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first ->table_resident_key_at mark tx 8 20 target ->
mapped mark ->has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->frame_record child ->child_message_links mark child msg ->child_access_rows mark floor child a b ->w2n bs<=w2n(table_address a) ->w2n bs<=w2n(table_address b) ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
exists next,child_access_rows result next child a b.
Proof.
intros D start Sys Active After R Phase M Key Mark Sp Cap Fr Links Rows LA LB Floor U P Time Tail.
pose proof(returning_transaction_mark_keeps_resident_key mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" 20 target (or_introl eq_refl) ltac:(vm_compute;discriminate) M R Phase Key Mark)as(Ra & Next).
destruct(rebase_child_rows mark bs pl rows n bo arr tx log builder msg fence first child floor a b R Rows (proj1 Links)(proj2 Links))as(h & H & Al & Lim & Rm0).
set(row:=Build_record_table 8 20 24 32).
pose proof(transaction_read_mark_child_rows mark after bs pl rows n bo arr tx log builder msg fence first h child a b row target "addr" M R H Fr Rm0 (proj1 Links)(proj2 Links)(or_introl eq_refl) Key Mark)as RowA.
pose proof(transaction_mark_links mark after bs pl rows n bo arr tx log builder msg fence first row "addr" target child R (or_introl eq_refl) M Key Mark Fr Links)as LinkA.
pose proof(transaction_read_mark_layout mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")setter_layout_keys)by(unfold setter_layout_keys;cbn[List.map List.In];tauto).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Sys) Active) After)as Ma.
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- exists h;exact(child_access_rows_frame after result _ _ _ _ Hit RowA).
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(returning_transaction_mark_keeps_resident_key m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" 20 target (or_introl eq_refl) ltac:(vm_compute;discriminate) M2 Rm (table_resident_key_frame after m tx 8 20 target Fm Next) K2 Write)as(Rz & _).
pose proof(child_message_links_frame after m _ _ (f_equal (@memory _ _) Fm) LinkA)as Lm.
destruct(rebase_child_rows m bs pl rows n bo arr tx log builder msg fence first child h a b Rm (child_access_rows_frame after m _ _ _ _ Fm RowA) (proj1 Lm)(proj2 Lm))as(hm & Hm & Am & Fitm & Rm').
pose proof(transaction_read_mark_child_rows m z bs pl rows n bo arr tx log builder msg fence first hm child a b row target "addr" M2 Rm Hm Fr Rm' (proj1 Lm)(proj2 Lm)(or_introl eq_refl) K2 Write)as RowZ.
pose proof(transaction_mark_links m z bs pl rows n bo arr tx log builder msg fence first row "addr" target child Rm (or_introl eq_refl) M2 K2 Write Fr Lm)as Lz.
pose proof(transaction_read_mark_layout m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(state_frame m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
destruct(reached_initialized_block_access_rows input ctxt s0 k sys en z last target v child hm a b sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Sz Cap Fr RowZ Lz LA LB Floor U P Time Read)as(next & RowsT).
exists next;exact(child_access_rows_frame last result _ _ _ _ Final RowsT).
Qed.
End Qz2448.

Module Qz2449.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz993 Qzd6b Qz2f9 Qz2a0 Qz2448 Qz2337 Qz2339 Qz233a Qzf0a Qzdb Qz3 Qz1 Qz185f Qz437 Qz436 Qz46 Qze5 Qz22 Qz11a3 Qz1ccd Qzf1e Qz1ccc Qz11da Qz17 Qzdfe Qz11d3 Qz195 Qz2ff Qz60f Qz60 Qzeb5 Qz7e Qz9ff Qz50 Qz51 Qz843 Qzc2c Qza12 Qz2041 Qz1a3 Qz5 Qz67b Qzae9 Qz1d Qzde9.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Local Opaque guestAst guest_table evaluate.
Theorem resident_exact_rows input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let opt:=function_body guestFn_get_account_optional in
reached Qz1d.entry_call start main sys ->reached main sys opt en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->has_word en(strlit "addr")target ->table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
frame_record child ->linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order (Ix & Handles) Key Tk Bk Fr (_ & (floor & Rows) & Links) Sp Cap Run.
pose proof(proj1 Ix)as R.
pose proof(resident_indexes input ctxt s0 k sys en t rv target lower bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Time Floor ltac:(pose proof(proj1 Order);lia) Ix Tk Bk Key Run)as It.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
pose proof(reached_return_time _ _ _ _ Site)as End;rewrite Run in End;cbn[snd]in End.
assert(Low:lower<=clock t)by lia.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Low Floor target Tk Bk Key R O R BsR TxR MsgR P88)as(_ & _ & Keep).
pose proof R as(hp & _ & _ & _ & Hp & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
assert(W:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory en)msg off).
{ intros off Fit;unfold load_table;apply f_equal;apply Keep;split.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- exists fence,(w2n first-w2n fence);split;[exact MsgR|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[split;[exact It|unfold Qz11a3.ordered_message_handles;rewrite !W by lia;exact Handles]|].
pose proof Fr as(F & B & Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Exec.
unfold opt in Exec;rewrite(proj1 installed_account_marks)in Exec.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Exec)as(after & Mark & Tail).
assert(A:reached opt en (after_account_mark opt)after).
{ unfold opt at 1;rewrite(proj1 installed_account_marks);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Mark)]. }
split;[exact(proj1 It)|split].
- unfold Qz11a3.ordered_message_handles in Handles.
apply(resident_access_rows input ctxt s0 k sys en en after t target rv child floor rowA rowB sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Tk Me Key Mark Sp Cap Fr Links Rows);try assumption.
+ rewrite(proj1 Rows),(proj1 Links);exact(proj1 Handles).
+ rewrite(proj1(proj2 Rows)),(proj2 Links);exact(proj2 Handles).
- assert(High:forall off,off<=176 ->load_table(memory t)child off=load_table(memory en)child off).
{ intros off Bound;unfold load_table;apply f_equal.
apply(resident_high input ctxt s0 k en t target rv (child+n2w off)%w sp lower bs pl rows n bo arr tx log builder msg fence first
D At R Tk Key Sp);try assumption;rewrite frame_slot_offset by lia;lia. }
unfold child_message_links;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.



Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.


Theorem resident_exact_post input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let opt:=function_body guestFn_get_account in
reached Qz1d.entry_call start main sys ->reached main sys opt en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->has_word en(strlit "addr")target ->table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
frame_record child ->linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order Ix Key Tk Bk Fr Links Sp Cap Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(reached_optional_return_high input ctxt s0 k en t rv D Root Run)as(args & ls0 & result & z & A0 & L0 & Get0 & HighK).
unfold opt in Site,Run;rewrite get_account_shape in Site,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qz195.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).
destruct(resident_exact_rows input ctxt s0 k sys e z target result child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB
D Sys Read U P Time Floor Order (lookup_handles_data en e _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) K
(table_resident_key_frame en e tx 8 20 target eq_refl Tk) (table_resident_key_frame en e bs 72 20 target eq_refl Bk) Fr
(linked_driver_same_data en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Links) Sp Cap Get0)as(Iz & G & (floor & Rows) & L).
pose proof G as(hp & _ & _ & _ & Ptr & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
set(b:=set_var(strlit "a")result(set_locals(locals en)z))in *.
destruct(returning_sequence empty_test final_account b last rv eq_refl Tail)as(u & Test & End).
assert(Eq:state_frame t=state_frame u)by exact(eq_trans Frame(direct_return_frame _ _ _ _ End)).
assert(Heap:exists top,table_heap_frame z u hp top).
{ destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->].
2:{ exists hp;constructor;try assumption;try reflexivity;try(split;[lia|exact Lim]);intros;reflexivity. }
assert(At:reached main sys empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(returning_empty_account_heap_frame start b u hp Map (Qz437.declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Sys At)Ptr Al Lim ltac:(lia) Empty)as(next & H & _).
exists next;destruct H;constructor;assumption. }
destruct Heap as(top & Hframe);destruct Hframe as[H Ht Align Span BG TG Dom Byte Older].
pose proof(lookup_handles_interval z u bs pl rows n bo arr tx log builder msg fence first hp top Iz Ptr Ht Align Span BG TG Dom Byte (fun a _=>Older a))as Iu.
pose proof(lookup_handles_data u t _ _ _ _ _ _ _ _ _ _ _ _ Iu (f_equal (@memory_globals HostMemory)Eq)
(f_equal (@memaddrs 64 HostMemory)Eq)(f_equal (@be 64 HostMemory)Eq))as It.
split;[exact It|split;[exact(proj1(proj1 It))|]].
assert(Slots:forall off,off=168 \/off=176 ->gas_cell t child off=gas_cell z child off).
{ intros off Dis;unfold gas_cell;apply HighK;destruct Fr as(F & B & _);change scratchEnd with 2965299200 in B;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(interval_child_rows z t bs pl rows n bo arr tx log builder msg fence first child floor rowA rowB hp G Ptr Rows L
(eq_trans(f_equal (@memaddrs 64 HostMemory)Eq)Dom)(eq_trans(f_equal (@be 64 HostMemory)Eq)Byte)
(fun a _ Bound=>eq_trans(f_equal (fun x=>memory x a)Eq)(Older a Bound))Slots)as(Rt & Lt).
split;[exists hp;exact Rt|exact Lt].
Qed.
End Qz2449.

Module Qz244a.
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
Import Qz1cb5 Qz1a6b Qz3 Qz1 Qz1cb4 Qz17 Qz1aa4 Qz60f Qz7e Qz40a Qzd6c Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


(* A lookup may borrow scratch below the saved cursor. Only the live
   portion of the scratch arena has to survive a setter. *)
Definition setter_protected {F}(x y:state 64 F):Prop:=
forall sp,FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
(forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory y a=memory x a) /\
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\memaddrs y=memaddrs x /\
(forall low,allocated_through low(globals x) ->allocated_through low(globals y)).

Lemma setter_full {F}(s t:state 64 F):epilogue_protected s t ->setter_protected s t.
Proof. intros(H & Rest) sp _;split;[intros a A _;exact(H a A)|exact Rest]. Qed.

Lemma setter_protected_trans {F}(s t u:state 64 F):
setter_protected s t ->setter_protected t u ->setter_protected s u.
Proof.
intros P Q sp S;destruct(P sp S)as(H & K & D & L).
destruct(Q sp ltac:(rewrite K by(cbn;tauto);exact S))as(H' & K' & D' & L').
split;[intros a A B;rewrite(H' a A B);exact(H a A B)|].
split;[intros k I;rewrite(K' k I);exact(K k I)|].
split;[exact(eq_trans D' D)|intros low E;exact(L' low(L low E))].
Qed.

Theorem getter_protected input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
account_key_phase true s tx key ->has_word s(strlit "addr")key ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
setter_protected s t.
Proof.
intros D start Site M R Phase Addr U P Run Time sp Sp.
split;[intros a A B;exact(get_account_high_k input ctxt initial k s t ret a sp lower bs pl rows n bo arr tx log builder msg fence first D Site R key Phase Addr Sp B A U P Run Time)|].
split.
- intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
+ rewrite Sp;exact(get_account_returns_scratch s t sp ret M Sp Run).
+ apply(get_account_frame_keys s t _ (proj1 M)Run);cbn in I;intuition congruence.
- split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low A;exact(get_account_heap_grows s t low ret (proj1 M) A Run).
Qed.
End Qz244a.

Module Qz244b.
Import Base.
Import words.
Import panSem.
Import Qz1a59 Qzf0b Qz67b Qz162 Qz16f4.
Open Scope N_scope.

(* After relocation the suspended parent's packet can have words below the
   scratch arena. Preserve their contents as well as their reservation. *)
Definition setter_words {F}(x y:state 64 F)bs tx msg fence first:Prop:=
forall owns,runtime_tables_owning x bs tx msg fence first owns ->
forall b len,owns b len ->w2n msg+176<=w2n b ->
forall a,contained_word b len a ->memory y a=memory x a.

Lemma setter_words_trans {F}(x y z:state 64 F)bs tx msg fence first:
preserves_reservations x y bs tx msg fence first ->
setter_words x y bs tx msg fence first ->setter_words y z bs tx msg fence first ->
setter_words x z bs tx msg fence first.
Proof.
intros P A B owns R b len O L a W.
exact(eq_trans(B owns(P owns R)b len O L a W)(A owns R b len O L a W)).
Qed.

Lemma setter_words_heap {F}(x y:state 64 F)bs tx msg fence first hp:
heap_ptr_at x hp ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
setter_words x y bs tx msg fence first.
Proof.
intros H K owns (h & os & fs & ws & P & _ & _ & B & T & Fm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
b len O L a W.
destruct(Bounds b len O)as(_ & _ & Top).
rewrite(heap_fold x hp h H P) in Top.
unfold contained_word in W;apply K;lia.
Qed.
End Qz244b.

Module Qz244c.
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
Import Qzd6b Qz2f9 Qz2a0 Qz21e4 Qz1a59 Qz2337 Qz2338 Qz233b Qz233a Qz244a Qz244b Qzdb Qz3 Qz1 Qz185f Qz437 Qz436 Qz46 Qze5 Qz1cb4 Qz22 Qz1ccd Qzf1e Qz1ccc Qz11da Qz17 Qzdfe Qz11d3 Qz195 Qz1aab Qz2ff Qz60f Qz60 Qzeb5 Qz7e Qz9ff Qz50 Qz51 Qzc2c Qza12 Qz2041 Qz1a3 Qzf0b Qz5 Qz67b Qzae9 Qz1d Qzde9 Qz1175.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.


Theorem resident_setter_post input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let opt:=function_body guestFn_get_account in
reached Qz1d.entry_call start main sys ->reached main sys opt en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->has_word en(strlit "addr")target ->table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
transaction_fields_after_record en tx ->
frame_record child ->linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\
(exists a b,linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first child a b) /\
(forall i,i=152 \/i=160 ->gas_cell t msg i=gas_cell en msg i) /\
setter_protected en t /\preserves_reservations en t bs tx msg fence first /\
call_records en t tx msg /\setter_words en t bs tx msg fence first.
Proof.
intros D start main opt Sys Site U P Time Floor Order Ix Key TK BK Fields Fr Links Sp Cap Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(reached_optional_return_high input ctxt s0 k en t rv D Root Run)as(args & ls0 & result & z & A0 & L0 & Get0 & HighK).
pose proof Run as Whole.
unfold opt in Site,Run;rewrite get_account_shape in Site,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qz195.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).
pose proof(table_resident_key_frame en e tx 8 20 target eq_refl TK)as Tk.
pose proof(table_resident_key_frame en e bs 72 20 target eq_refl BK)as Bk.
pose proof(reached_trans _ _ _ _ _ _ Sys Read)as AtOpt.
pose proof(reached_return_time _ _ _ _ Read)as Bound;change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
assert(Low:lower<=clock z)by lia.
pose proof(lookup_handles_data en e _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ie.
pose proof(proj1(proj1 Ie))as Re.
destruct(resident_read_post input ctxt s0 k sys e z target result child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB
D Sys Read U P Time Floor Order (lookup_handles_data en e _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) K
Tk Bk Fr
(linked_driver_same_data en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Links) Sp Cap Get0)as(Iz & ra & rb & G & (floor & Rows) & L).
pose proof G as(hp & _ & _ & _ & Ptr & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
set(b:=set_var(strlit "a")result(set_locals(locals en)z))in *.
destruct(returning_sequence empty_test final_account b last rv eq_refl Tail)as(u & Test & End).
assert(Eq:state_frame t=state_frame u)by exact(eq_trans Frame(direct_return_frame _ _ _ _ End)).
assert(Heap:exists top,table_heap_frame z u hp top).
{ destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->].
2:{ exists hp;constructor;try assumption;try reflexivity;try(split;[lia|exact Lim]);intros;reflexivity. }
assert(At:reached main sys empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(returning_empty_account_heap_frame start b u hp Map (Qz437.declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Sys At)Ptr Al Lim ltac:(lia) Empty)as(next & H & _).
exists next;destruct H;constructor;assumption. }
destruct Heap as(top & Hframe);pose proof Hframe as[H Ht Align Span BG TG Dom Byte Older].
pose proof(lookup_handles_interval z u bs pl rows n bo arr tx log builder msg fence first hp top Iz Ptr Ht Align Span BG TG Dom Byte (fun a _=>Older a))as Iu.
pose proof(lookup_handles_data u t _ _ _ _ _ _ _ _ _ _ _ _ Iu (f_equal (@memory_globals HostMemory)Eq)
(f_equal (@memaddrs 64 HostMemory)Eq)(f_equal (@be 64 HostMemory)Eq))as It.
split;[exact It|].
split.
{ exists ra,rb;split;[exact(proj1(proj1 It))|].
assert(Slots:forall off,off=168 \/off=176 ->gas_cell t child off=gas_cell z child off).
{ intros off Dis;unfold gas_cell;apply HighK;destruct Fr as(F & B & _);change scratchEnd with 2965299200 in B;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(interval_child_rows z t bs pl rows n bo arr tx log builder msg fence first child floor ra rb hp G Ptr Rows L
(eq_trans(f_equal (@memaddrs 64 HostMemory)Eq)Dom)(eq_trans(f_equal (@be 64 HostMemory)Eq)Byte)
(fun a _ Bound=>eq_trans(f_equal (fun x=>memory x a)Eq)(Older a Bound))Slots)as(Rt & Lt).
split;[exists hp;exact Rt|exact Lt].
}
assert(Seen:forall own,runtime_tables_owning e bs tx msg fence first own ->
forall b len,own b len ->forall a,contained_word b len a ->w2n bs<=w2n a ->memory z a=memory e a).
{ intros own R b0 len Hold a C Fit.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr size=>base ptr size \/own ptr size).
pose proof(join_reservations e bs tx msg fence first base own Re R)as Tables.
destruct(resident_layout input ctxt s0 k e z result lower bs pl rows n bo arr tx log builder msg fence first
D AtOpt U P Get0 Low Floor target Tk Bk K Re O Tables
ltac:(left;left;left;left;split;reflexivity) ltac:(left;left;right;split;reflexivity)
ltac:(left;right;split;reflexivity) ltac:(left;left;left;right;right;right;right;right;split;reflexivity))as(_ & _ & Frozen).
exact(Frozen a(conj Fit(ex_intro _ b0(ex_intro _ len(conj(or_intror Hold)C))))). }
assert(Msg:forall i,i+8<=176 ->gas_cell z msg i=gas_cell e msg i).
{ intros i Fit;unfold gas_cell;refine(Seen _ Re fence (w2n first-w2n fence) (or_intror(conj eq_refl eq_refl)) _ _ _);
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Last:forall a,w2n a+8<=w2n hp ->memory t a=memory z a).
{ intros a A;exact(eq_trans(f_equal(fun x=>memory x a)Eq)(Older a A)). }
split.
{ intros i I;rewrite <-(Msg i ltac:(lia):gas_cell z msg i=gas_cell en msg i);unfold gas_cell;apply Last.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
{ intros p P0;split.
- intros a A B;rewrite HighK by exact A.
exact(resident_high input ctxt s0 k e z target result a p lower bs pl rows n bo arr tx log builder msg fence first
D AtOpt Re Tk K P0 B A U P Get0 Low).
- split.
+ intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
* rewrite P0;exact(get_account_returns_scratch en t p rv Me P0 Whole).
* apply(get_account_frame_keys en t _ (proj1 Me)Whole);cbn in I;intuition congruence.
+ split;[exact(proj1(evaluate_invariants _ _ _ _ Whole))|].
intros low A;exact(get_account_heap_grows en t low rv (proj1 Me) A Whole). }
assert(Pass:preserves_reservations en z bs tx msg fence first).
{ exact(preserve_reservations_trans en e z bs tx msg fence first (preserve_reservations_frame en e _ _ _ _ _ eq_refl)
(resident_reservations input ctxt s0 k e z result lower bs pl rows n bo arr tx log builder msg fence first
D AtOpt U P Get0 Low Floor target Tk Bk K Re)). }
split.
{ intros own R;exact(preserve_reservations_frame u t _ _ _ _ _ Eq own
(owning_heap_frame z u bs tx msg fence first own hp top (Pass own R) Hframe)). }
split.
- refine(call_records_trans en z t tx msg _ (call_records_heap z t bs pl rows n bo arr tx log builder msg fence first hp
G (proj1(proj1 It)) Ptr (eq_trans(f_equal (@memaddrs 64 HostMemory)Eq)Dom)
(eq_trans(f_equal (@be 64 HostMemory)Eq)Byte)(fun a _=>Last a))).
split;[exact(Msg 32 ltac:(lia))|].
intros Links0;exact(proj2(proj2(proj2(resident_paid_effect input ctxt s0 k e z result lower bs pl rows n bo arr tx log builder msg fence first
D AtOpt U P Get0 Low Floor target Tk Bk K Re) Fields (proj2(call_records_frame en e tx msg eq_refl) Links0)))).
- refine(setter_words_trans en z t bs tx msg fence first Pass _ (setter_words_heap z t _ _ _ _ _ hp Ptr(fun a _=>Last a))).
intros own R b0 len Own Fit a C.
refine(Seen own (preserve_reservations_frame en e _ _ _ _ _ eq_refl own R) b0 len Own a C _).
unfold contained_word in C;lia.
Qed.
End Qz244c.

Module Qz244d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz21c5 Qz23a1 Qz23a3 Qz232a Qz23a2 Qz22b1 Qz2316 Qz225a Qz232e Qz242d Qz2449 Qz234b Qz244c Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qz436 Qz46 Qze5 Qz1cb4 Qz22 Qzd57 Qz17 Qzdfe Qzed4 Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz843 Qzf83 Qz1a3 Qz1a51 Qz5 Qz1d6a Qz1d Qz162 Qz64.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).



Theorem readable_post_getter input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached Qz1d.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
state_frame pre=state_frame en ->Live ev rec a pre ->clear_step en x ev ->
reached gc_body en(function_body guestFn_get_account)g ->
has_word g(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
Live ev rec a post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\
(forall i,(i=168 \/i=176) \/i=88 ->gas_cell post ev i=gas_cell pre ev i) /\
gas_cell post ev 216=gas_cell x ev 216 /\
preserves_regions pre post bs tx msg fence first /\
(forall key,warm_relative_key pre(load_table(memory pre)ev 168)key ->
warm_relative_key post(load_table(memory post)ev 168)key).
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:clear_step pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold clear_step;rewrite(f_equal globals E:globals pre=globals en),(f_equal (@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal (@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(clear_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct Mode as[Mode|Mode].
{ exact(post_getter s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run). }
assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Run)as(_ & Lz & High).
split.
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a z post
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lz).
- destruct Le as(((Reg & St & _) & _ & (Ix & Fields & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(created_key_reads g bs tx msg fence first target Key Read)as(Tk & Bk).
destruct L as((_ & (_ & aa & ak & Linked) & _) & _).
pose proof(clear_linked_rows pre g bs pl rows n bo arr tx log builder msg fence first ev aa ak Fr Frame Linked)as AtG.
destruct(executing_scratch_ptr g ev rec St)as(sp & Sp & Low & Cap).
destruct(resident_setter_post input ctxt s0 k sys g z target val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr AtG Sp ltac:(lia) Run)as(_ & _ & _ & _ & Preserve & _).
split.
+ intros q I;transitivity(memory x q).
* change(memory z q=memory g q);apply High;lia.
* apply(proj2(proj2(proj2 Frame)));intros i J Eq.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
subst q;cbn in J;rewrite frame_slot_offset in I by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split.
2:{ split.
{ change(memory z (ev+n2w 216)%w=memory g (ev+n2w 216)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- intros owns R.
assert(Rg:=runtime_tables_heap_frame pre g bs tx msg fence first owns R (proj1(proj2 Frame)) (proj1(proj2(proj2 Frame)))
ltac:(intros key _;rewrite <-(proj1 Frame);reflexivity)
ltac:(intros q B;apply(proj2(proj2(proj2 Frame)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia])).
exists owns;exact(conj(owning_state_frame z post bs tx msg fence first owns eq_refl (Preserve owns Rg))(fun _ _ H=>H)).
- intros key Safe.
destruct(resident_exact_post input ctxt s0 k sys g z target val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fr AtG Sp ltac:(lia) Run)as(_ & AtZ).
pose proof(proj1 Linked)as(hp & _ & _ & _ & H & _ & Hi & _).
assert(Hg:heap_ptr_at g hp)by(change(heap_ptr_at x hp);unfold heap_ptr_at;rewrite(proj1 Frame);exact H).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Path))as Mg.
destruct(get_account_heap_grows g z (w2n hp) val (proj1 Mg)
(ex_intro _ hp(conj Hg(conj(N.le_refl _)Hi)))Run)as(stop & Ptr & Grow & _).
exact(warm_row_grows pre z _ _ _ _ _ _ _ _ _ _ _ _ ev aa ak hp stop key Linked AtZ H Ptr Grow Safe). }
intros i J;unfold gas_cell;transitivity(memory x (ev+n2w i)%w).
* change(memory z (ev+n2w i)%w=memory g (ev+n2w i)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* apply(proj2(proj2(proj2 Frame)));intros j Small Eq.
apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in Small;lia.
Qed.
End Loss.
End Qz244d.

Module Qz244e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz21c2 Qz239f Qz21c5 Qz22b1 Qz23fe Qz2437 Qz2345 Qz234a Qz2316 Qz23f1 Qz23f2 Qz225b Qz225a Qz232e Qz242d Qz1a59 Qz234b Qz244c Qz1f41 Qz1f42 Qzd62 Qz3 Qz2a5 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qze5 Qz1cb1 Qz1baa Qzd57 Qz1192 Qz17 Qzdfe Qz1aa7 Qz60f Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz67b Qz1d6a Qz1181 Qz1d Qz889 Qz64.
Open Scope N_scope.




Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Theorem readable_nonce_read input ctxt s0 k sys lower kb ev rec (x t:S) rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=function_body guestFn_increment_nonce in
reached Qz1d.entry_call start main sys ->reached main sys nonce x ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
mapped x ->has_word x(strlit "addr")addr ->readable_key bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(function_body guestFn_modify_state_commit)u /\has_word u(strlit "addr")addr /\
readable_key bs tx msg fence first u addr /\Live ev rec a u /\(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode L (owns & R & Own) Run.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(function_body guestFn_get_account)g ->
state_frame g=state_frame x ->has_word g(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\preserves_regions g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Key.
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Get)as(_ & Lz & High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg & St & _) & (_ & aa & ak & Linked) & (Ix & Fields & _) & _) & _).
destruct(created_key_reads g bs tx msg fence first addr Key (proj2(proj2(proj1 Ix))))as(Tk & Bk).
destruct(executing_scratch_ptr g ev rec St)as(sp & Sp & Low & Cap).
destruct(resident_setter_post input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia) Get)as(_ & _ & _ & _ & Preserve & _).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(paid_getter input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(key_facts_of_lookup g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(account_region_frame input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Get ltac:(lia) St RM Floor addr Kp Kb Addr). }
unshelve epose proof(nonce_to_commit x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(fresh_paid s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(owning_state_frame x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:readable_key bs tx msg fence first u addr).
{ apply(readable_key_keep z u _ _ _ _ _ addr Keep).
apply(readable_key_regions bs tx msg fence first g z addr Preserve).
exact(readable_key_keep x g _ _ _ _ _ addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj (ex_intro _ more(conj (Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End))))))).
destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
Local Example commit_keys:forallb(fun key=>call_global_check key (preserves_key key 14)
(function_body guestFn_modify_state_commit)) frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem readable_nonce_commit input ctxt s0 k d kb ev rec (u t:S) v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_modify_state_commit)u ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped u ->has_word u(strlit "addr")addr ->readable_key bs tx msg fence first u addr ->
Live ev rec (ev+n2w 112)%w u ->
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state t ev rec /\
switch_heap u t bs tx msg fence first /\
(forall q,scratchStart<=w2n q ->memory t q=memory u q).
Proof.
intros D start Site Path Order Before After Layout Fr Gap M Arg [Sep|Key] LiveU Run.
{ exact(nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D Site Path Order Before After Layout Fr Gap M Arg Sep LiveU Run). }
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct LiveU as(((_ & Stack & _) & ((Rows & _) & _) & ((Ix & _) & Fields & Links) & _) & _).
pose proof(Rows L Seed)as At.
destruct(row_transfer_tables u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
destruct At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
destruct(creation_commit u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Key Run)
as(New & NewIndexes & NewFloor & NewLinks & Pass & High & Message).
refine(conj (conj New(conj NewIndexes(conj NewFloor NewLinks))) (conj _(conj _ High))).
{ refine(executing_stack_high_keys u t ev rec Fr Gap _ _ Stack).
- intros key I;pose proof commit_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound key _ (preserves_key_sound key 14) _ (Check key I) u t _ (proj1 M) Run).
- destruct(executing_scratch_ptr u ev rec Stack)as(sp & _ & Low & Cap').
intros q BoundQ;apply High;lia. }
split.
- exact Pass.
- split.
+ intros i I;apply Message;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia.
+ split;apply NewLinks;cbn[Qz889.tx_rows List.In];tauto.
Qed.
End Loss.
End Qz244e.

Module Qz244f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e4 Qz239f Qz23f4 Qz23ee Qz235c Qz2344 Qz2342 Qz232b Qz2437 Qz2318 Qz23ef Qz225a Qz2430 Qz244e Qz242d Qz2322 Qz1a59 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qze5 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d6a Qz1181 Qz1d.
Open Scope N_scope.





Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).


Definition readable_nonce_entry (post last:S) ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell en ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_readable_nonce (x z last:S) ls rt val addr ev rec ca o:
code x=guest_table ->
Qz7e.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
collision_run s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
readable_nonce_entry post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(collision_sender x z p ls rt val addr C Ent A (proj1 M) At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp (proj1(proj1 St)) F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
assert(K:has_word u(strlit "sender_address")addr)by(unfold has_word;rewrite Loc by(right;reflexivity);exact Sender).
destruct(nonce_run u stop hit addr o (path_mapped _ _ _ _ Mp To) K F Arm)
as(en & fin & rv & after & Site & Init & Arg & Body & Out & Names & Next & Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G & D & B & W).
refine(conj(eq_trans(f_equal (@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal (@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal (@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le & _ & Hold).
destruct(gas_positions p p en ev rec Fr Gap (fun _ _=>eq_refl) G)as(Re & Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
Definition readable_nonce_exit (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_readable_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
readable_nonce_entry post last ev rec ca o ->
exists hit,readable_nonce_exit post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(readable_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key L R Run)
as(u & t & v & At & A & KeyU & Lu & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After Layout
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans (Hi i (proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans (Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(indexed_transfer_tables_same_data t after _ _ _ _ _ _ _ _ _ _ _ _ Data (f_equal memaddrs E)(f_equal be E) Tables)|].
split;[exact(executing_stack_data t after ev rec Data St)|].
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

Lemma readable_noncollision (post last:S) ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(forall u z,Live ev rec (ev+n2w 112)%w u ->record_words post u rec ->
(forall i,i=168 \/i=176 ->gas_cell u ev i=gas_cell post ev i) ->
executing_stack_state z ev rec ->
(forall q,w2n rec<=w2n q ->memory z q=memory u q) ->
switch_heap u z bs tx msg fence first ->readable_launcher bs tx msg fence first z) ->
(forall z,executing_stack_state z ev rec ->readable_launcher bs tx msg fence first z ->local_refund ev rec z last ->False) ->
(exists hit,readable_nonce_exit post last ev rec ca o hit) ->readable_nonce_exit post last ev rec ca o false.
Proof.
intros M Fr Gap Flow Resume Bad ([] & Case);[|exact Case].
destruct Case as(u & after & stop & addr & Lu & Rec & Handles & _ & _ & St & Hi & Heap & _ & _ & _ & Next & Run & End).
exfalso;apply(Bad after St (Resume u after Lu ltac:(intros i I;apply Rec;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia) (fun i I=>Handles i (or_introl I)) St Hi Heap)).
pose proof(collision_refund after stop ev rec o (path_mapped _ _ _ _ M Next) Fr Gap St Flow Run)as R.
exact(refund_join ev rec after stop last R (refund_equal ev rec stop last End (proj1(proj1 R)))).
Qed.
End Loss.
End Qz244f.

Module Qz2450.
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
Import Qz2341 Qz234e Qz235c Qz232c Qz2344 Qz232b Qz2327 Qz2361 Qz2324 Qz2362 Qz2382 Qz235d Qz232a Qz2326 Qz2384 Qz2330 Qz2386 Qz231f Qz2318 Qz2063 Qz225a Qz235f Qz2431 Qz2447 Qz244d Qz2435 Qz2430 Qz244f Qz243c Qz242d Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz437 Qz13ce Qz16f4 Qz436 Qz1bf Qz46 Qz1c5 Qz2b2 Qze5 Qz1c2 Qzd8a Qz22 Qzd57 Qz1c94 Qz400 Qz1cab Qz45f Qz191 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz843 Qzf83 Qz1a3 Qz5 Qz1d Qz162 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Local Abbreviation Ready:=(readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(readable_launcher bs tx msg fence first).

Definition readable_after_loss (h t:S) second r:Prop:=
exists pre u ls rt mid o ev rec x ls' z val last,
let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\state_frame pre=state_frame en /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body en /\creation_outcome u en mid t r /\
Ready s h pre second /\evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
active_child pre ev /\frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state pre ev rec /\
caller_path account_mark Qz2327.sender_site x gc_body en /\
reached gc_body en(function_body guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(function_body guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached gc_body en after_sender post /\evaluate(after_sender,post)=(o,last) /\state_frame mid=state_frame last /\
(Live ev rec (ev+n2w 112)%w post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post /\creation_warming post last o /\
(forall i,(i=168 \/i=176) \/i=88 ->gas_cell post ev i=gas_cell pre ev i) /\gas_cell post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec (ev+n2w 112)%w prior /\heap_ptr_at prior ca /\aligned 3 ca /\
w2n ca+24<=w2n(heap_next ca(n2w 24)) /\w2n(heap_next ca(n2w 24))<=w2n heap_limit /\
has_word post(strlit "contract_address")ca /\clear_step en x ev /\
heap_ptr_at pre(heap_next ca(n2w 24)) /\warm_relative_key post(load_table(memory post)ev 168)ca /\
readable_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o false).

Definition readable_after_residual op (h t:S) r:Prop:=
Launch h /\~Launch t /\
((op=240 /\readable_after_loss h t false r) \/ (op=245 /\readable_after_loss h t true r)).

Definition readable_getter_bridge:Prop:=forall y base,
separated_head base bs pl rows n bo arr tx log buf address msg fence first lo y ->~Launch y ->
launch_handler s y (readable_sender_residual bs pl rows n bo arr tx log buf address msg fence first lo s) ->
launch_handler s y readable_after_residual.

Theorem readable_getter_bridge_at input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->readable_getter_bridge.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout y base Head Lost
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Good & Bad & Cases) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Iter Site) Path)as Hit.
assert(Step:forall second,reached frame_dispatch_call (frame_call_state(before_selection s)pc)(creation_body second)h ->
reached main sys(creation_body second)h ->
readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->readable_after_loss h t second r).
{ intros second Via Handler (pre & u & ls & rt & mid & o & Exec & Eq & Origin & Entry & At & Out & Setup & Body & Flow & Get).
pose proof Setup as(ev & rec & Fr & Gap & Stack & PreStack & Slot & _ & _ & _ & (Current & _) & _ & _ & LivePre & Early & Resume & Commit & _).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & (Key & pm & Ptr & MsgAt) & Read & Post & Tail & Exit).
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ pose proof(readable_same bs tx msg fence first h s (eq_sym E) Good)as Initial.
destruct(proj1 Initial ev (proj1(proj1 Stack)))as(pm0 & addr0 & P0 & A0 & K0 & _).
destruct Current as(pm1 & addr1 & P1 & _ & A1 & B1 & _).
unfold gas_cell in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite <-(f_equal memory Eq:memory pre=memory(set_locals ls(dec_clock u)))in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
rewrite P0 in P1;injection P1 as <-.
rewrite A0 in A1;injection A1 as <-.
rewrite B1 in MsgAt;now injection MsgAt as <-. }
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys (reached_trans _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L & Record & Fields & Zero & Preserve & Transfer).
assert(Rpre:forall i,i<=96 ->gas_cell (set_var(strlit "sender")val(set_locals(locals x)z)) rec i=gas_cell pre rec i).
{ intros i I;apply Record;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre (fun i I=>Fields i (or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(NoRefund:forall a,executing_stack_state a ev rec ->Launch a ->local_refund ev rec a last ->False).
{ intros a StA GoA Reject.
exfalso;apply Lost.
assert(Fl:launch_flow r)by(destruct End as[(v & -> & _)|(ex & w & q & -> & _)];[exact I|reflexivity]).
pose proof(creation_refund_exit _ _ _ _ _ _ ev rec r Me Fr Gap Fl Out Exit Reject)as Back.
destruct End as[(v & _ & Fin)|(ex & w & q & _ & Frame & Err & Catch & Fin)].
- exact(readable_refund base _ y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Head (proj1(proj1 StA)) (proj1(proj2(proj1 StA)))
(refund_join ev rec _ t y Back(refund_equal ev rec t y Fin(proj1(proj1 Back)))) GoA).
- exact(readable_paid_refund_caught base y bs pl rows n bo arr tx log buf address msg fence first lo Head
_ t w q ev rec ex (mapped_preserved _ _ _ _ Run Mh) StA Back Frame Err Catch Fin GoA). }
destruct(insufficient_refund _ _ ev rec o Mp Fr Gap St Flow Tail)as[Reject|Warm].
{ exfalso;exact(NoRefund _ St Go Reject). }
assert(Cap:gas_cell x ev 216=panSem.Word(n2w 0)).
{ refine(creation_sender_zero _ _ _ (proj1 Me) _ _ Caller).
- unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals (set_locals ls(dec_clock u)));exact Act.
- unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals (set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj (conj L(conj Record(conj Go(conj Warm(conj Fields(eq_trans Zero Cap)))))) _).
destruct(contract_allocation h u x z second ls rt val Mh Origin Entry Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj (Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals E:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first
Mh ScratchH Origin Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak
Mh ScratchH Origin Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).
refine(conj Allocated(conj (Transfer ca Safe) _)).
pose proof(reach_alive s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow
(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack
Before After LocalKey (Transfer ca Safe) L Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Warm))as Alive.
destruct(reach_deploy s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Before After Flow Alive)as[(v & Lv & Rec & Handles & Reject)|Done].
2:{ refine(readable_noncollision s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Flow _ NoRefund _).
{ intros a endstate La Ra Ha;refine(Commit a endstate La _ _).
- intros i I;exact(eq_trans(Ra i I)(Rpre i I)).
- intros i I;exact(eq_trans(Ha i I)(Fields i (or_introl I))). }
refine(reach_readable_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o
D Sys (reached_trans _ _ _ _ _ _ Iter Site)
(reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At Post))
U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(reach_readable_nonce s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Gap Before After Flow _).
refine(reach_collision s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Before After
Layout Mp Fr Gap Stack Align _).
exact(reach_checks s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ Handler (reached_trans _ _ _ _ _ _ At Post)) U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow Done). }
exfalso;refine(NoRefund v (proj1(proj2(proj1(proj1 Lv)))) (Resume v Lv _ _) Reject).
- intros i I;refine(eq_trans _ (Rpre i I));apply Rec;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
- intros i I;exact(eq_trans(Handles i (or_introl I))(Fields i (or_introl I))). }
destruct Cases as[(Op & Trace)|(Op & Trace)];rewrite Op in Hit,Path.
- left;exact(conj Op(Step false Path Hit Trace)).
- right;exact(conj Op(Step true Path Hit Trace)).
Qed.
End Loss.
End Qz2450.

Module Qz2451.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz239f Qz235d Qz22b1 Qz2404 Qz2405 Qz23fb Qz23f9 Qz240a Qz23f7 Qz2408 Qz23f8 Qz240c Qz2414 Qz2388 Qz23ef Qz225a Qz2450 Qz2435 Qz2430 Qz242d Qz1a59 Qz2397 Qz1f41 Qz2387 Qz2272 Qzd62 Qzdb Qz2b9 Qz3 Qz1 Qz13cd Qz13ce Qz1bf Qz46 Qze5 Qzdf8 Qz2e3 Qzd8a Qz1ebf Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz7e Qz50 Qz51 Qz2041 Qz1a3 Qz1a51 Qz5 Qz67b Qz1181 Qz1d Qz2db Qz1c8.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma readable_saves_nonce (s pre u a:S) ev rec tail:
frame_record ev ->w2n rec+104<=w2n ev ->log_between pre ev rec ->
upper_switch s pre ev rec ->
(forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell s msg i) ->
readable_saves_on_push bs tx msg fence first ev rec tail s ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w u ->
(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory pre q) ->
(forall i,i=168 \/i=176 \/i=88 ->gas_cell u ev i=gas_cell pre ev i) ->
(forall q,w2n rec<=w2n q ->memory a q=memory u q) ->
switch_heap u a bs tx msg fence first ->
readable_saves_on_push bs tx msg fence first ev rec tail a.
Proof.
intros Fr Gap Between Up Handles Save
((_ & (_ & ap & bp & Lp) & _ & _ & _) & _)
(((Reg & _ & _ & Field) & (_ & au & bu & Lu) & _ & Msg & High) & _)
Band Slots After (Keep & Words & _).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Ev:forall i,i<=176 ->gas_cell a ev i=gas_cell u ev i).
{ intros i I;apply After;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(readable_saves_prefix bs tx msg fence first ev rec tail s a Save _
(preserve_reservations_trans _ _ _ _ _ _ _ _ (regions_to_reserved _ _ _ _ _ _ _ Reg) Keep) _).
- destruct Up as(_ & Records & Logs & Old).
split;[intros q B;exact(eq_trans(After q ltac:(lia))(High q B))|].
assert(Inside:forall q,w2n rec<=w2n q<w2n ev ->memory a q=memory pre q).
{ intros q I;exact(eq_trans(After q (proj1 I))(Band q I)). }
split.
+ intros i I;refine(eq_trans _ (Records i I));apply Inside.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
+ split.
* intros l L i I;refine(eq_trans _ (Logs l L i I)).
destruct(Between l (eq_trans(Old 88 (or_introl eq_refl)) L))as(B & T).
apply Inside;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
* intros i I;rewrite Ev by(cbn in I;lia).
destruct I as[<-|[<-|I]].
-- rewrite Slots by lia;apply Old;now left.
-- exact Field.
-- rewrite Slots by(cbn in I;lia);apply Old;right;right;exact I.
- intros i I;refine(eq_trans(Words i I)_).
destruct I as[<-|I];[exact Msg|].
refine(eq_trans(saved_handles pre u ev msg (proj2(proj2 Lp)) (proj2(proj2 Lu))
(fun j J=>Slots j ltac:(lia)) i ltac:(cbn in I;lia)) (Handles i(or_intror I))).
Qed.
End Setup.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).



Definition readable_creation_parent (a:S) ev rec:Prop:=
(forall y,executing_stack_state y ev rec ->
(forall q,w2n rec<=w2n q ->memory y q=memory a q) ->
switch_heap a y bs tx msg fence first ->readable_launcher bs tx msg fence first y) /\
readable_launcher bs tx msg fence first a /\log_between a ev rec /\
gas_cell a ev 216=panSem.Word(n2w 0) /\
exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
readable_saves_on_push bs tx msg fence first ev rec tail a.

(* The address is neither a block input nor a scratch pointer. In the
   child it must be handled using the reservation that survives commit. *)
Theorem readable_address_after_nonce h t second r:
readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after stop o ev rec ca sender,creation_exit t r stop o /\
reached(creation_body second)h (nonce_tail false)after /\
evaluate(nonce_tail false,after)=(o,stop) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
has_word after(strlit "sender_address")sender /\readable_key bs tx msg fence first after sender /\
has_word after(strlit "contract_address")ca /\created_key after bs tx msg fence first ca /\
~separated_block_account_key bs ca /\
(table_resident_key_at after tx 8 20 ca /\table_resident_key_at after bs 72 20 ca) /\
readable_creation_parent after ev rec.
Proof.
intros(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
_ & _ & _ & _ & At & Out & Setup & Generic & Flow & _ & Fr & Gap & Pre & _ & _ & _ & Post & _ & Back & (LivePost & Rec & _ & _ & Log & Zero) &
prior & ca & _ & LiveP & Hp & Al & _ & _ & _ & _ & _ & _ &
entry & after & stop & sender & LiveU & Record & Fields & R & Tables & Stack & High & Heap & CA & Sender & Key & Next & Run & Final).
pose proof LiveP as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(creation_exit_run _ _ _ _ _ _ _ Out Generic (eq_trans Back Final))|].
split;[exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
split;[exact(created_key_in_heap after bs tx msg fence first ca Owner)|].
split;[exact(created_key_reads after bs tx msg fence first ca Owner (proj1(proj2 Tables)))|].
destruct Setup as(p & c & _ & _ & _ & Old & _ & _ & _ & _ & _ & Between &
(tail & root & stack & (_ & _ & Chain) & Nest & hp & _ & _ & _ & _ & _ & Up & Handles & Save) & LivePre & _ & _ & Commit & _).
pose proof(proj1 Pre)as(E & C & _);pose proof(proj1 Old)as(E' & C' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite C in C';injection C' as <-.
assert(Band:forall q,w2n rec<=w2n q<w2n ev ->memory entry q=memory pre q).
{ intros i I;exact(eq_trans(Record i I)(Rec i I)). }
assert(Keep:forall i,i<=96 ->gas_cell entry rec i=gas_cell pre rec i).
{ intros i I;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
assert(Resume:=Commit entry).
assert(Fixed:forall i,i=168 \/i=176 ->gas_cell entry ev i=gas_cell pre ev i).
{ intros i I;exact(eq_trans(Fields i(or_introl I))(Log i(or_introl I))). }
split.
{ intros y Sy Hy (Ky & My & Links).
destruct Heap as(Ka & Ma & _).
refine(Resume y LiveU Keep Fixed Sy (fun q B=>eq_trans(Hy q B)(High q B)) _).
exact(conj (preserve_reservations_trans _ _ _ _ _ _ _ _ Ka Ky)
(conj (fun i I=>eq_trans(My i I)(Ma i I)) Links)). }
split.
- exact(Resume after LiveU Keep Fixed Stack High Heap).
- assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+ intros l L;rewrite Hi,Fields,(Log 88 (or_intror eq_refl)) in L by lia;exact(Between l L).
+ split;[rewrite Hi,Fields by lia;exact Zero|].
exists tail,root,stack;split.
2:{ split;[exact Nest|].
refine(readable_saves_nonce bs pl rows n bo arr tx log buf address msg fence first lo
s pre entry after ev rec tail Fr Gap Between Up Handles Save LivePre LiveU Band _ High Heap).
intros i I;exact(eq_trans(Fields i ltac:(lia))(Log i ltac:(lia))). }
pose proof(proj1 Stack)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(transport_spill_links pre after ev rec _ _ Chain (proj1(nested_link_cells _ _ _ _ _ Nest)) _).
intros q ([(i & Small & ->)|Above] & _).
* rewrite High;[apply Keep;lia|rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia].
* rewrite High by lia.
destruct LivePre as((_ & _ & _ & _ & Hpre) & _).
destruct LiveU as((_ & _ & _ & _ & Hu) & _).
exact(eq_trans(Hu q Above)(eq_sym(Hpre q Above))).
Qed.
End Loss.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).




Theorem readable_begin_from_loss h t second r:
mapped h ->readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m site last o,creation_exit t r last o /\
reached(creation_body second)h (nonce_tail false)after /\
reached(nonce_tail false)after creation_begin site /\
create_flow o /\evaluate(creation_begin,site)=(o,last) /\
has_word site(strlit "cm")m /\has_word site(strlit "contract_address")ca /\
has_word site(strlit "child_mark")sp /\has_word site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals site=globals after |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 16=panSem.Word sender /\gas_cell site m 32=panSem.Word ca /\
gas_cell site m 152=gas_cell after ev 168 /\gas_cell site m 160=gas_cell after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
readable_key bs tx msg fence first after sender /\created_key site bs tx msg fence first ca /\
~separated_block_account_key bs ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
readable_creation_parent bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(readable_address_after_nonce s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Loss)
as(a & stop & o & ev & rec & ca & sender & Return & Path & Run & Flow & Fr & Gap & Stack & Tables & Sender & Key & Ca & New & NotLow & _ & Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
destruct(creation_marks a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(creation_message_run x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)
ltac:(rewrite G;exact Sp) ltac:(rewrite G;exact Fp) Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold gas_cell in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ (conj NotLow (conj Sp (conj Fp Family)))))))))).
refine(created_key_keep a site bs tx msg fence first ca _ New).
intros owns R.
refine(runtime_tables_heap_frame a site bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Loss.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).





Theorem readable_kind_from_loss h t second r:
mapped h ->readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m en fin o,
state_frame t=state_frame fin /\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h (nonce_tail false)after /\
reached(nonce_tail false)after (function_body guestFn_start_child)en /\
create_flow o /\evaluate(function_body guestFn_start_child,en)=(o,fin) /\
has_word en(strlit "cm")m /\has_word en(strlit "kind")(n2w 2) /\
has_word en(strlit "contract_address")ca /\has_word en(strlit "child_mark")sp /\
has_word en(strlit "child_mem_mark")fp /\has_word en(strlit "out_start")(n2w 0) /\
has_word en(strlit "out_size")(n2w 0) /\scalar_locals en resume_args /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals after |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell en m 16=panSem.Word sender /\gas_cell en m 32=panSem.Word ca /\
gas_cell en m 152=gas_cell after ev 168 /\gas_cell en m 160=gas_cell after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
readable_key bs tx msg fence first after sender /\created_key en bs tx msg fence first ca /\
~separated_block_account_key bs ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
readable_creation_parent bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(readable_begin_from_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)
as(a & ev & rec & ca & sender & sp & fp & m & site & last & v & Return & Path & Next & Flow & Tail &
Cm & Ca & Ms & Fs & Low & Bound & Room & Parent & G & From & To & A & B & Outside & Fr & Gap &
Stack & Tables & Key & New & Bad & Ptr).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Path) Next)as Msite.
destruct(creation_kind site last m sp fp ca v (proj1 Msite) Cm Ms Fs Ca Flow Tail)
as(en & fin & o & At & Eq & Msg & Kind & Mark & Mem & Start & Size & Contract & Scalar & Run & End & Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back & Exit).
split;[exact Back|split;[exact Exit|]].
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_ & V)|(ex & -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal (@memory 64 _) Eq:memory en=memory site)as W.
unfold gas_cell;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ (conj Bad Ptr))))))).
exact(created_key_keep site en bs tx msg fence first ca (preserve_reservations_frame site en _ _ _ _ _ Eq) New).
Qed.
End Loss.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Lemma readable_creation_frame_tables (x y:S) ca:
state_frame y=state_frame x ->Tables x ->Key x ca ->Tables y /\Key y ca.
Proof.
intros Eq Tbl K;split.
- exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(created_key_keep x y bs tx msg fence first ca(preserve_reservations_frame x y _ _ _ _ _ Eq)K).
Qed.

Definition readable_creation_initial (h:S) second (en:S) ca o (last t:S) (r:option(result 64)):Prop:=
exists after ev rec sender sp fp m fin,state_frame fin=state_frame last /\
state_frame t=state_frame fin /\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h (nonce_tail false)after /\
reached(nonce_tail false)after (function_body guestFn_start_child)en /\
create_flow o /\evaluate(function_body guestFn_start_child,en)=(o,fin) /\
has_word en(strlit "cm")m /\has_word en(strlit "kind")(n2w 2) /\
has_word en(strlit "contract_address")ca /\has_word en(strlit "child_mark")sp /\
has_word en(strlit "child_mem_mark")fp /\has_word en(strlit "out_start")(n2w 0) /\
has_word en(strlit "out_size")(n2w 0) /\scalar_locals en resume_args /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals after |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell en m 16=panSem.Word sender /\gas_cell en m 32=panSem.Word ca /\
gas_cell en m 152=gas_cell after ev 168 /\gas_cell en m 160=gas_cell after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
readable_key bs tx msg fence first after sender /\created_key en bs tx msg fence first ca /\
~separated_block_account_key bs ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
readable_creation_parent bs tx msg fence first after ev rec.

Theorem readable_creation_mark_entry input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca c endmark e f z last o,
readable_creation_initial h second en ca o last t r /\creation_locals en z /\creation_keys en c /\reached(creation_body second)h(function_body guestFn_start_child)en /\
reached frame_dispatch_call d (function_body guestFn_mark_account_created)c /\
mapped c /\Tables c /\Key c ca /\transfer_step en c bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory c a=memory en a) /\
(forall a,contained_word msg 176 a ->memory c a=memory en a) /\
creation_invocation en ca (function_body guestFn_mark_account_created)c endmark /\
state_frame e=state_frame endmark /\creation_invocation en ca (function_body guestFn_increment_nonce)e f /\
state_frame z=state_frame f /\reached(function_body guestFn_start_child)en create_guard z /\
create_flow o /\evaluate(create_guard,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(readable_kind_from_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)
as(x & ev & rec & ca & sender & sp & fp & m & en & fin & o & Facts).
pose proof Facts as(_ & _ & At & Next & Flow & Run & Cm & Kind &
_ & _ & _ & _ & _ & _ & Low & _ & _ & _ & Gl & _ & Cell & _ & _ & Outside & _ & _ & _ & T & _ & K & _).
pose proof(creation_tables x en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as Dispatch.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(creation_trace_run en fin m ca o (proj1 Me) Cm Kind Cell Flow Run)
as(z & last & Loc & (a & b & c & v & e & f & A & (Del & _ & ret & Done) & B & Mark & E & Inc & F) & Guard & Rest & Exit).
destruct(readable_creation_frame_tables en a ca A Te K)as(Ta & Ka).
destruct(creation_destroy input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Site (reached_trans _ _ _ _ _ _ Dispatch Del) Eq Layout (path_mapped _ _ _ _ Me Del) Ta Ka SK Before After Done)
as(Tb & Kb & Step & High & Msg).
destruct(readable_creation_frame_tables b c ca B Tb Kb)as(Tc & Kc).
exists en,ca,c,v,e,f,z,last,o.
split;[exists x,ev,rec,sender,sp,fp,m,fin;exact(conj Exit Facts)|].
split;[exact Loc|].
split.
{ intros k0 Mem;rewrite(f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals en).
exact(creation_writer_keys a b guestFn_destroy_storage ret (proj1(path_mapped _ _ _ _ Me Del)) (or_introl eq_refl) Done k0 Mem). }
refine(conj Reach(conj(reached_trans _ _ _ _ _ _ Dispatch(proj1 Mark))(conj(path_mapped _ _ _ _ Me(proj1 Mark))
(conj Tc(conj Kc(conj _(conj _(conj _(conj Mark(conj E(conj Inc(conj F(conj Guard(conj Flow Rest)))))))))))))).
- refine(transfer_trans en a c _ _ _ _ _ _ (transfer_trans a b c _ _ _ _ _ Step _)).
+ exact(transfer_data en a _ _ _ _ _ (f_equal memory_globals A)(f_equal memaddrs A)(f_equal be A)).
+ exact(transfer_data b c _ _ _ _ _ (f_equal memory_globals B)(f_equal memaddrs B)(f_equal be B)).
- intros q H;rewrite(f_equal memory B:memory c=memory b),High by exact H;now rewrite(f_equal memory A:memory a=memory en).
- intros q H;rewrite(f_equal memory B:memory c=memory b),Msg by exact H;now rewrite(f_equal memory A:memory a=memory en).
Qed.
End Entry.
End Qz2451.

Module Qz2452.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz21b6 Qz243e Qz243d Qz21ba Qz21b7 Qzdb Qz3 Qz2f5 Qz1 Qz352 Qz46 Qz2b2 Qze5 Qz1c4c Qz1b09 Qzd8a Qz22 Qz1b1a Qz2f0 Qz17 Qz1c46 Qz1b00 Qz2ff Qz60f Qz1b33 Qz2ee Qz1b8e Qz7e Qz50 Qz40a Qzeed Qzeba Qz5 Qz1d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Resume stores are all below the child's packet. The prologue may transfer
   value, but its writes are framed by the readable account tables. *)
Theorem creation_start_no_loss input ctxt s0 k lower (op opened entry final:S) child cr msg out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body guestFn_frame_open)op ->
guest_arenas op ->has_word op(strlit "msg")msg ->has_word op(strlit "kind")(n2w 2) ->
evaluate(function_body guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->
reached Qz1d.entry_call start(function_body guestFn_frame_start)entry ->
globals entry=globals opened ->active_child entry child ->
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word msg ->readable_start_mode entry child cr msg ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->~packet_loss_shape final.
Proof.
intros D start U P Reach Arena M K Open Re Gentry Ev' Cur' Keep Fr Bottom Gap Ptr Mode Body Time.
assert(Mtop:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Mtop Reach)as Me.
pose proof(path_mapped _ _ _ _ Mtop Re)as Men.
pose proof(mapped_preserved _ _ _ _ Open Me)as Mo.
pose proof(open_preserves_arenas op opened _ Me Arena Open Logic.I)as Post.
assert(Emp:empty_word entry)by exact(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Re (or_introl eq_refl)).
assert(EmO:empty_word opened)by(unfold empty_word;rewrite <-Gentry;exact Emp).
assert(Cur:FLOOKUP(globals opened)(strlit "cur_cont")=Some(ValWord cr))by(now rewrite <-Gentry).
destruct(installed_full_packet input ctxt s0 k op opened(n2w 2)msg(ValWord child)D Reach K M Open Post EmO)as(c1 & r1 & R1 & Cur1 & _ & Full1).
injection R1 as <-;rewrite Cur in Cur1;injection Cur1 as <-.
pose proof(Full1 ltac:(destruct Fr as(_ & Rf & _);lia))as Po.
destruct(frame_open_where input ctxt s0 k op opened(n2w 2)msg(ValWord child)D Reach K M Open Post EmO)as(c2 & r2 & R2 & Cur2 & Wo).
injection R2 as <-;rewrite Cur in Cur2;injection Cur2 as <-.

pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Room:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(Ko:forall a,owned_packet_cell opened child a ->memory entry a=memory opened a).
{ intros a A;apply Above;destruct(Wo a A)as[->|[->|(Lo & _)]];try rewrite frame_slot_offset by lia;lia. }
assert(Pkc:full_packet entry child cr).
{ apply(full_packet_frame opened entry child cr Po(mapped_addrs opened entry Mo Men));[intros low Lw;unfold allocated_through in *;rewrite Gentry;exact Lw|exact Ko].
}
assert(Wc:forall a,owned_packet_cell entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n cr+104<=w2n a /\w2n a<w2n child)).
{ intros a A;exact(Wo a(owned_cell_transfer opened entry child cr a Po Ko A)).
}

assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply frame_slot_offset;lia).
assert(ScrE:forall a,owned_packet_cell entry child a ->scratchStart<=w2n a)
by(intros a A;destruct(Wc a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,owned_packet_cell entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)
by(intros a A;destruct(Wc a A)as[E|[E|(_ & Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).

assert(MoveC:forall en,reached(function_body guestFn_frame_start)entry prologue en ->state_frame en=state_frame entry ->
forall a,owned_packet_cell entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->transfer_call_frame en a).
{ intros en R Eq a Own.
apply(readable_paid_prologue_word input ctxt s0 k lower entry en cr child msg D U P Re
ltac:(rewrite Body;exact Time) Ev' Fr Ptr Bottom Mode R Eq).
destruct Own as[A|[->| ->]];[destruct(Wc a A)as[->|[->|H]]| |];try rewrite Off by lia;lia. }
pose proof(proj2(proj2 Mode))as Frc.
assert(Starter:starter_log final child).
{ refine(frame_start_starter input ctxt s0 k entry final child cr out (cr+n2w 103)%w D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE
MoveC Body Frc _).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(frame_start_keeps_packet input ctxt s0 k entry final child cr out D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE
MoveC Body)as(_ & Ocf & _).
assert(ActF:active_child final child).
{ unfold active_child;rewrite<-Ev';exact(run_keeps_key _ _ (proj1 active_writer_table)(function_body guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity) _ _ Body). }
exact(starter_no_loss final child ActF Starter (fun a A=>ScrE a(Ocf a A))).
Qed.
End Qz2452.

Module Qz2453.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz239f Qz235d Qz22b1 Qz2428 Qz23fe Qz2403 Qz23fa Qz2404 Qz241d Qz23fb Qz2429 Qz23f9 Qz242a Qz23f7 Qz2425 Qz241e Qz241f Qz23f8 Qz241c Qz2437 Qz23ef Qz23e8 Qz23e2 Qz23e5 Qz23e4 Qz2450 Qz2451 Qz2430 Qz243e Qz243d Qz242f Qz242d Qz1a59 Qz2416 Qz1f41 Qz2387 Qzd59 Qzd62 Qzdb Qz2b9 Qz3 Qz4ac Qz1 Qz1247 Qz12c7 Qz13cd Qz13ce Qz13ae Qz436 Qz150 Qz1bf Qz46 Qz2b2 Qze5 Qzdf8 Qz2e3 Qz1cb1 Qzd8a Qz22 Qz39b Qz1baa Qzd57 Qz2f0 Qz17 Qz946 Qzdfe Qz13a3 Qz2ff Qz60f Qz1ec9 Qz19d Qzf5b Qz7e Qz9ff Qz50 Qz51 Qzeed Qz1a3 Qz5 Qz67b Qz1d6a Qz1181 Qz1d Qz1217 Qz162 Qz1c8 Qz889 Qz5f.
Import Qz2452 Qz21b6 Qz21bd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Theorem readable_creation_nonce_entry input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca e f z last o,
readable_creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\creation_locals en z /\creation_keys en e /\
reached(creation_body second)h(function_body guestFn_start_child)en /\
reached frame_dispatch_call d (function_body guestFn_increment_nonce)e /\
mapped e /\Tables e /\Key e ca /\preserves_reservations en e bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory e a=memory en a) /\
(forall a,contained_word msg 176 a ->memory e a=memory en a) /\
has_word e(strlit "addr")ca /\(exists ret,evaluate(function_body guestFn_increment_nonce,e)=(Some(panSem.Return ret),f)) /\
state_frame z=state_frame f /\reached(function_body guestFn_start_child)en create_guard z /\
create_flow o /\evaluate(create_guard,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(readable_creation_mark_entry s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r
D Site Path Eq Layout SK Before After M Loss)
as(en & ca & c & v & e & f & z & last & o & Init & Loc & Keys & Reach & _ & Mc & Tc & Kc & Step & High & Msg &
(_ & Addr & ret & Mark) & E & (Visit & Arg & Run) & F & Guard & Flow & Tail).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca ret Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & Words).
pose proof(created_key_keep c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first v e ca E Tv Kv)as(Te & Ke).
pose proof(reached_trans _ _ _ _ _ _ Reach Visit)as ToNonce.
exists en,ca,e,f,z,last,o.
split;[exact Init|split;[exact Loc|]].
split.
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals v),<-(Keys k0 Mem).
exact(creation_writer_keys c v guestFn_mark_account_created ret (proj1 Mc) (or_intror(or_introl eq_refl)) Mark k0 Mem). }
refine(conj Reach(conj(reached_trans _ _ _ _ _ _ Path ToNonce)(conj(path_mapped _ _ _ _ M ToNonce)
(conj Te(conj Ke(conj _(conj _(conj _(conj Arg(conj Run(conj F(conj Guard(conj Flow Tail))))))))))))).
- intros X R;exact(preserve_reservations_frame v e _ _ _ _ _ E X(Keep X(proj1(proj2 Step X R)))).
- intros q H;rewrite(f_equal memory E:memory e=memory v),Hi,High;[reflexivity|exact H|exact H].
- intros q H;rewrite(f_equal memory E:memory e=memory v),Words,Msg;assumption || reflexivity.
Qed.
End Entry.

Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).


Theorem readable_creation_guard_tables input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o,
readable_creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\creation_locals en z /\creation_keys en z /\
(forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory en a) /\
reached(creation_body second)h(function_body guestFn_start_child)en /\
Tables z /\Key z ca /\preserves_reservations en z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory en a) /\
reached(function_body guestFn_start_child)en create_guard z /\
create_flow o /\evaluate(create_guard,z)=(o,last).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(readable_creation_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r
D Site Route Eq Layout SK Before After M Loss)
as(entry & ca & e & f & z & last & o & Init & Loc & Keys & Reach & At & Me & Te & Ke & Pass & High & Msg & Arg & (ret & Run) & F & Guard & Flow & Tail).
pose proof(reached_return_time _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(creation_commit_entry input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D (reached_trans _ _ _ _ _ _ Site At) U P Me Te Arg Ke Floor Run (N.le_trans _ _ _ Time Bound))
as(en & fin & v & Visit & Addr & (R & Ix & Order & Links) & Kc & Own & Message & Scratch & Body & End).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(heap & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj1 journal_globals_fixed)) in J.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj2 journal_globals_fixed)) in Cap.
destruct(creation_commit en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit) R Ix Order Links SK K Before After J Cap Addr Kc Body)
as(New & Idx & Fields & All & Keep & Hi & Words).
pose proof(eq_trans F End)as Final.
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first fin z ca Final
(conj New(conj Idx(conj Fields All))) (created_key_keep en fin _ _ _ _ _ _ Keep Kc))as(Tz & Kz).
exists entry,ca,z,last,o.
split;[exact Init|split;[exact Loc|]].
assert(Sp:forall sp,FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp)).
{ intros sp H;rewrite Keys;[exact H|cbn[frame_keys List.map List.In];auto 8]. }
split.
{ destruct Init as(x & ev & rec & sender & sp & fp & m & fin0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gl & _).
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(apply Sp;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(creation_writer_keys en fin guestFn_modify_state_commit v (proj1(path_mapped _ _ _ _ Me Visit))
(or_intror(or_intror eq_refl)) Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
{ intros sp H q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch sp (Sp sp H))q Low Above);exact(High q Low). }
refine(conj Reach(conj Tz(conj Kz(conj _(conj _(conj Guard(conj Flow Tail))))))).
- intros X H;exact(preserve_reservations_frame fin z _ _ _ _ _ Final X(Keep X(Own X(Pass X H)))).
- intros a In;rewrite(f_equal memory Final:memory z=memory fin),Words,Message,Msg;assumption || reflexivity.
Qed.
End Entry.

Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).


Theorem readable_creation_opening input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o m,
readable_creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
creation_locals en z /\creation_keys en z /\has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
has_word z(strlit "contract_address")ca /\scalar_locals z(strlit "csnap"::resume_args) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\gas_cell z m 32=panSem.Word ca /\
reached frame_dispatch_call d create_guard z /\
Tables z /\Key z ca /\preserves_reservations en z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory en a) /\
state_frame t=state_frame last /\
((exists x,r=o /\o=Some(Exception(strlit "EvmErr")x) /\state_frame last=state_frame z) \/
(exists v depth w,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\gas_cell z m 128=panSem.Word depth /\w2n depth<=1024 /\
reached frame_dispatch_call d open_target z /\evaluate(open_target,z)=(o,last))).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(readable_creation_guard_tables s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & Init & Loc & Keys & Hi & At & T & K & Keep & Words & Guard & Flow & Run).
pose proof Init as(x & ev & rec & sender & sp & fp & m & fin & Back & Out & Result & _ & _ & _ & _ & Cm & Kind & Ca &
_ & _ & _ & _ & Scalars & Low & Start & Room & _ & Gl & _ & Target & _).
assert(Ptr:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(High:forall a,w2n m<=w2n a ->memory z a=memory en a)by(intros;apply(Hi m Ptr);lia).
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Route At) Guard)as G.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Guard)as Mz.
pose proof Loc as(Snap & Names).
exists en,ca,z,last,o,m.
split;[exact Init|split;[exact Loc|split;[exact Keys|]]].
split;[unfold has_word;rewrite Names by auto;exact Cm|].
split;[unfold has_word;rewrite Names by auto;exact Kind|].
split;[unfold has_word;rewrite Names by (right;right;cbn[resume_args List.map List.In];auto 8);exact Ca|].
split.
{ intros key [<-|In];[exact Snap|].
destruct(Scalars key In)as(w & H);exists w;unfold has_word;rewrite Names by auto;exact H. }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
pose proof(w2n_lt sp)as Bound.
split;[lia|split;[lia|split;[exact High|]]].
split.
{ unfold gas_cell;rewrite High;[exact Target|rewrite frame_slot_offset by lia;lia]. }
refine(conj G(conj T(conj K(conj Keep(conj Words _))))).
split;[exact(eq_trans Out Back)|].
destruct(creation_depth en z last m o (proj1 Mz) Loc Cm Flow Run)as[Bad|(v & dep & Ret & Cell & Depth & Next & Tail)].
- destruct Bad as(x0 & Err & Same).
destruct Result as[(v & w & V & _)|(ex & _ & R)];[rewrite Err in V;discriminate|].
left;exists x0;auto.
- destruct Result as[(rv & w & _ & R)|(ex & X & _)];[|rewrite Ret in X;discriminate].
right;exists v,dep,w;split;[exact R|];exact(conj Ret(conj Cell(conj Depth(conj(reached_trans _ _ _ _ _ _ G Next)Tail)))).
Qed.
End Entry.
Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).




Lemma readable_creation_child_heap input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body guestFn_frame_start)entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
Ready final.
Proof.
intros D start U P R Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(paid_start_post pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(created_key_keep entry p _ _ _ _ _ _ (preserve_reservations_frame entry p _ _ _ _ _ E) C)as Key.
pose proof(creation_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
refine(paid_prologue_writers pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ Seed Body Flow Cut _
(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).


Theorem readable_creation_dispatch_start input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped h ->readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists en ca z last o m,
readable_creation_initial bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r /\
creation_locals en z /\creation_keys en z /\has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
has_word z(strlit "contract_address")ca /\scalar_locals z(strlit "csnap"::resume_args) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=dimword 64 /\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\gas_cell z m 32=panSem.Word ca /\
reached frame_dispatch_call d create_guard z /\
Tables z /\Key z ca /\preserves_reservations en z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory en a) /\
state_frame t=state_frame last /\
((exists x,r=Some(Exception(strlit "EvmErr")x) /\state_frame t=state_frame z /\readable_launcher bs tx msg fence first t) \/
(exists v depth w ev rec sp,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\
gas_cell z m 128=panSem.Word depth /\w2n depth<=1024 /\
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
has_word z(strlit "child_mark")sp /\
exists open_en opened child cr entry final out,
(paid_heap_at z bs pl rows n bo arr tx log builder msg fence first final /\
Key final ca /\paid_heap_at z bs pl rows n bo arr tx log builder msg fence first t /\Key t ca /\
(exists a,reached(creation_body second)h (nonce_tail false)a /\
executing_stack_state a ev rec /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
(forall q,w2n sp<=w2n q ->memory t q=memory a q) /\
readable_launcher bs tx msg fence first a /\switch_heap a t bs tx msg fence first /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
upper_switch a t ev rec /\current_chain t child cr ((ev,rec)::tail) /\
frame_link t cr ev rec(n2w 2)m /\holds(suspended_output ev cr)(memory t) /\
readable_saved bs tx msg fence first t)) /\
active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
gas_cell t child 112=panSem.Word m /\gas_cell t m 32=panSem.Word ca /\
(forall a,observed_link child cr a ->memory t a=memory entry a) /\
(forall i,i=72 \/i=80 ->gas_cell t cr i=gas_cell entry cr i) /\
(forall a,w2n m<=w2n a ->memory t a=memory z a) /\
scratch_order(w2n cr)(globals entry) /\fresh_logs_above entry child (cr+n2w 103)%w /\
~packet_loss_shape t) /\
(frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\
gas_cell entry child 112=panSem.Word m /\gas_cell entry m 32=panSem.Word ca /\
(forall a,w2n m<=w2n a ->memory entry a=memory z a) /\
(forall a,w2n a<scratchStart ->memory entry a=memory z a) /\
(forall hp,heap_ptr_at z hp ->heap_ptr_at entry hp) /\
switch_heap z entry bs tx msg fence first /\Tables entry /\Key entry ca /\
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals z)(strlit "journal")) /\
reached frame_dispatch_call d(function_body guestFn_frame_open)open_en /\state_frame open_en=state_frame z /\
has_word open_en(strlit "msg")m /\has_word open_en(strlit "kind")(n2w 2) /\
evaluate(function_body guestFn_frame_open,open_en)=(Some(panSem.Return(ValWord child)),opened) /\
reached frame_dispatch_call d(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals opened /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child /\frame_link entry cr ev rec(n2w 2)m /\
gas_cell entry cr 48=panSem.Word sp /\gas_cell entry cr 72=panSem.Word(n2w 0) /\
gas_cell entry cr 80=panSem.Word(n2w 0) /\gas_cell entry cr 88=panSem.Word ca /\
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final)).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(readable_creation_opening s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & m & Init & Loc & Keys & Cm & Kind & Ca & Sc & Ptr & Low & Bound &
High & Target & Guard & Tbl & K & Keep & Words & Back & Cases).
exists en,ca,z,last,o,m.
refine(conj Init(conj Loc(conj Keys(conj Cm(conj Kind(conj Ca(conj Sc _))))))).
refine(conj Ptr(conj Low(conj Bound(conj High(conj Target(conj Guard _)))))).
refine(conj Tbl(conj K(conj Keep(conj Words(conj Back _))))).
destruct Cases as[(x & R & Err & Same)|(v & depth & w & R & Ret & Cell & Depth & Reach & Eval)].
- left;exists x;refine(conj(eq_trans R Err)(conj(eq_trans Back Same)_)).
refine(readable_same bs tx msg fence first z t (eq_trans Back Same) _).
destruct Init as(a & ev & rec & sender & sp & fp & m0 & fin & _ & _ & _ & Earlier & ToEn & _ & _ &
Msg0 & _ & _ & _ & _ & _ & _ & _ & FpLow & Ord & Room & Parent & Gl &
_ & _ & _ & _ & Outside & Fr & Sep & Stack & Ta & _ & _ & _ & OldSp & FpAt & Resume & _).
assert(Ptr0:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m0))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
rewrite Keys in Ptr by(cbn[frame_keys List.map List.In];auto 8).
rewrite Ptr in Ptr0;injection Ptr0 as <-.
destruct(executing_scratch_ptr a ev rec Stack)as(top & TopPtr & _ & Cap).
rewrite OldSp in TopPtr;injection TopPtr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite High by lia;apply Outside;right;lia. }
refine(Resume z (guarded_creation_stack a en z ev rec m fp Fr Sep Gl Keys FpAt Ord ltac:(lia) Hi Stack) Hi _).
refine(creation_guard_heap a en z z _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp
ToEn Ta Gl FpLow Outside Keep Words _).
split;[intros owns T;exact T|split;[intros;reflexivity|]].
destruct Tbl as(_ & _ & _ & Fields);split;apply Fields;cbn[Qz889.tx_rows List.In];tauto.
- right.
pose proof Init as(a & ev & rec & sender & sp & fp & m0 & fin & _ & _ & _ & Earlier & ToEn & _ & _ &
_ & _ & _ & Mark & _ & Off & Size & _ & FpLow & _ & Room & Parent & Gl &
From & _ & _ & _ & Outside & Fr & Sep & Stack & Ta & Sender & _ & _ & OldSp & FpAt & Family).
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
destruct(executing_scratch_ptr a ev rec Stack)as(top & TopPtr & _ & Cap).
rewrite OldSp in TopPtr;injection TopPtr as <-.
assert(Ez:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev. }
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur. }
assert(Args:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I H;unfold has_word;rewrite(proj2 Loc)by auto;exact H. }
pose proof(Args (strlit "child_mark") _ ltac:(left;reflexivity) Mark)as Sp.
exists v,depth,w,ev,rec,sp.
refine(conj R(conj Ret(conj Cell(conj Depth(conj Ez(conj Cz(conj Sp _))))))).
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Top Site) Reach)as Mz.
rewrite Ret in Eval.
destruct(creation_start_site frame_dispatch_call d z last m ca ev rec sp v Mz Cm Kind Sc Sp
(Args (strlit "out_start") _ ltac:(cbn[resume_args List.map List.In];auto 8) Off)
(Args (strlit "out_size") _ ltac:(cbn[resume_args List.map List.In];auto 8) Size) Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Facts).
exists op,opened,child,cr,entry,final,out.
rewrite <-and_assoc;split.
2: rewrite(f_equal (@memory_globals _) Back:memory_globals t=memory_globals last);exact Facts.
destruct Facts as(Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ & Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Empty:empty_word z).
{ exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em. }
assert(Ident:m=m0).
{ rewrite Keys in Ptr by(cbn[frame_keys List.map List.In];auto 8).
rewrite Gl,FLOOKUP_UPDATE in Ptr;cbn in Ptr;injection Ptr as ->;reflexivity. }
subst m0.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact Target) Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:switch_heap z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns (preserve_reservations_frame z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold gas_cell;now rewrite Me. }
split.
2:{ refine(conj Fc(conj Bottom(conj Gap(conj Cut(conj Link(conj To(conj Upper(conj Lower(conj Hp _))))))))).
exact(conj Sw(conj Te(conj Ke J))). }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Guard (proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper,High by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ refine(readable_key_keep a entry bs tx msg fence first sender _ Sender).
exact(proj1(creation_guard_heap a en z entry _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp
ToEn Ta Gl FpLow Outside Keep Words Sw)). }
pose proof(readable_creation_child_heap z bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower entry final child cr m sender ca out
D U P (reached_trans _ _ _ _ _ _ Site At) Call TimeE
(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor)
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke)as Post.
assert(Start:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(readable_paid_start_links input ctxt s0 k lower entry final child cr m out D U P TimeE
(reached_trans _ _ _ _ _ _ Site At) Act C Fc Bottom Gap Link Start Call)
as(Active & Continuation & Watch & Extra & ChildMsg).
pose proof(eq_trans (f_equal (@memory_globals _) Back:memory_globals t=memory_globals last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(Above:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite frame_slot_offset in I by lia;lia. }
split;[exact Post|split;[exact(created_key_keep z final _ _ _ _ _ _ (proj1(proj2 Post)) K)|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
assert(Dt:memaddrs t=memaddrs final).
{ rewrite(f_equal memaddrs Back:memaddrs t=memaddrs last),Dl,Df,
(reached_domain _ _ _ _ At),(reached_domain _ _ _ _ Reach);reflexivity. }
assert(Bt:be t=be final).
{ rewrite(f_equal be Back:be t=be last),Bl,Bf,
(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Reach);reflexivity. }
pose proof(paid_heap_data z bs pl rows n bo arr tx log builder msg fence first final t Exit Dt Bt Post)as Pt.
split;[exact Pt|split;[exact(created_key_keep z t _ _ _ _ _ _ (proj1(proj2 Pt)) K)|]].
split.
{ assert(H:forall q,w2n sp<=w2n q ->memory t q=memory a q).
{ intros q I;rewrite Above,High by lia;apply Outside;right;exact I. }
exists a;refine(conj Earlier(conj Stack(conj Room(conj Cap(conj H _))))).
destruct Family as(_ & Launch & Log & Zero & tail & root & stack & Chain & Nest & Save).
split;[exact Launch|].
pose proof(creation_guard_heap a en z t _ _ bs pl rows n bo arr tx log builder msg fence first _ fp sp
ToEn Ta Gl FpLow Outside Keep Words (proj2 Pt))as GuardHeap.
split;[exact GuardHeap|].
exists tail,root,stack;split;[exact Chain|split;[exact Nest|]].
enough (Done:upper_switch a t ev rec /\current_chain t child cr ((ev,rec)::tail) /\
frame_link t cr ev rec(n2w 2)m /\
(gas_cell a ev 216=panSem.Word(n2w 0) ->holds(suspended_output ev cr)(memory t))).
{ destruct Done as(Up & Ch & Lk & Out);destruct GuardHeap as(Reserv & MsgKeep & _).
exact(conj Up(conj Ch(conj Lk(conj(Out Zero)(Save t child cr Ch Up Reserv MsgKeep (Out Zero)))))). }
refine(creation_active a entry t ev rec tail root stack child cr m sp Chain Nest Fr Sep Log Cap Gap H
_ _ Record SavedMark Output _ _).
- unfold active_child;rewrite(f_equal snd Exit:globals t=globals final);exact Active.
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- now rewrite Memory.
- unfold gas_cell;rewrite Memory;exact Extra. }
unfold active_child;rewrite(f_equal snd Exit:globals t=globals final).
split;[exact Active|split;[exact Continuation|]].
split;[unfold gas_cell;rewrite Memory;exact(eq_trans ChildMsg Link)|].
split;[unfold gas_cell;rewrite Above;[exact Target|rewrite frame_slot_offset by lia;lia]|].
split;[now rewrite Memory|split;[unfold gas_cell;rewrite Memory;exact Extra|]].
refine(conj Above(conj Order(conj Fresh _))).
intro Bad.
exact(creation_start_no_loss input ctxt s0 k lower op opened entry final child cr m out
D U P (reached_trans _ _ _ _ _ _ Site Path)
ltac:(change(guest_arenas(state_frame op));now rewrite E) Msg Tag Open
(reached_trans _ _ _ _ _ _ Site At) G Act C Other Fc Bottom Gap Link Start Call TimeE
(packet_loss_data t final Exit Bad)).
Qed.
End Entry.
End Qz2453.

Module Qz2454.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235d Qz22b1 Qz2313 Qz231f Qz2450 Qz2453 Qz2430 Qz1f41 Qzd62 Qz3 Qz436 Qz1bf Qz46 Qz1c5 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz1a3 Qz5 Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).


Theorem readable_creation_excluded input ctxt s0 k d kb h t second r lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
state_frame d=state_frame s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
~readable_launcher bs tx msg fence first t ->mapped h ->readable_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
False.
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After Lost M Loss.
destruct(readable_creation_dispatch_start s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)
as(en & ca & z & last & o & m & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound &
_ & _ & _ & _ & _ & _ & _ & _ & [(ex & _ & _ & L)|
(v & depth & w & ev & rec & sp & R & _ & _ & _ & _ & _ & _ &
open_en & opened & child & cr & entry & final & out &
(_ & _ & (Tb & _) & K &
(a & Earlier & _ & _ & _ & _ & Launch & Heap & tail & root & stack & Chain & Nest & Up & Ch & Link & Output & Saved) &
_ & _ & Child & Target & _) & (_ & _ & _ & Room & _) & _)]).
- contradiction.
- apply Lost.
destruct Launch as(_ & _ & _ & Links).
destruct Heap as(_ & _ & Marks).
destruct Link as(_ & _ & _ & Frame).
destruct Up as(High & Keep & _ & Slots).
refine(conj _(conj Marks(conj Saved _))).
+ intros q Act;pose proof(proj1 Ch)as E;unfold active_child in Act,E;rewrite E in Act;injection Act as <-.
exists m,ca;refine(conj Child(conj Target(conj (or_intror K)(or_intror _)))).
rewrite frame_slot_offset by lia;lia.
+ refine(creation_push a t ev rec tail root stack child cr Chain Nest Ch _ (Slots 112 ltac:(cbn;tauto)) _ Links).
* intros q ([(i & Small & ->)|Above] & _);[apply Keep;lia|exact(High q Above)].
* intros _;now rewrite Child,Frame.
Qed.

Theorem readable_handler_excluded input ctxt s0 k sys lower kb y:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
launch_handler s y (readable_after_residual s bs pl rows n bo arr tx log buf address msg fence first lo) ->
False.
Proof.
intros D start main Sys Iter U P Time Floor Layout SK Before After
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & Case & End).
destruct Case as(_ & Lost & Cases).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as Clock.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Path)as Mh.
destruct Cases as[(Op & Loss)|(Op & Loss)];rewrite Op in Path.
- exact(readable_creation_excluded input ctxt s0 k _ kb h t false r lower D At Path U P ltac:(lia) Floor eq_refl Layout SK Before After Lost Mh Loss).
- exact(readable_creation_excluded input ctxt s0 k _ kb h t true r lower D At Path U P ltac:(lia) Floor eq_refl Layout SK Before After Lost Mh Loss).
Qed.
End Entry.
End Qz2454.

Module Qz2455.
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
Import Qz231f Qz20b7 Qz20fe Qz2063 Qz2450 Qz2447 Qz2454 Qz2435 Qz2430 Qz2446 Qz1f41 Qz21ae Qz1f55 Qzd62 Qz3 Qz436 Qz1c5 Qz1c6 Qz22 Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf Qz17 Qz2a3 Qzdfe Qz2c4 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz1175 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem readable_creation_step input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb (x y:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
(forall en,reached Qz1d.entry_call start frame_loop en ->cut<=clock en ->guest_arenas en) ->
past_meter head cut ->
(forall z,Qzf43.driver_prefix head z ->cut<clock z ->
transaction_fields_after_record z tx /\
log_ready z bs tx msg fence first /\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
let H:=fun z=>separated_head start bs pl rows n bo arr tx log buf address msg fence first lo z /\
banked_buffer_head start z /\joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock z) in
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->cut<=clock y ->clock y<clock x ->
H x ->H y ->readable_launcher bs tx msg fence first (dec_clock x) ->~readable_launcher bs tx msg fence first y ->
storage_key_order bs tx ->
launch_handler (dec_clock x) y (readable_creation_only bs tx msg fence first) ->False.
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Earlier H Path On Run Low Less
(Sep & Bank & J) Post Old Bad Order Launch.
destruct(Earlier x Path ltac:(lia))as(Fields & Logs & Layout).
pose proof(reached_trans _ _ _ _ _ _ Route(buffer_prefix_reached head x Path))as Loop.
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(reached_trans _ _ _ _ _ _ Sys Iter)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mx.
pose proof(reached_readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower x kb D U P Sys Iter Time Floor Key Before After
(Arena x (reached_trans _ _ _ _ _ _ Sys Loop) ltac:(lia)) Layout Sep Bank J Fields Old Logs)as Setup.
assert(Tick:storage_layout start (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo kb)
by exact(storage_layout_frame start x (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout).
refine(readable_handler_excluded (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb y D Sys Iter U P Time Floor Tick Order Before After _).
refine(readable_getter_bridge_at (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb D Sys Iter U P Time Floor Order Before After Tick y start (proj1 Post) Bad _).
refine(reached_readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) y Mx _).
refine(reached_readable_create_loss bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) y Setup _).
exact(readable_creation_gap_at (dec_clock x) y bs tx msg fence first Mx Launch).
Qed.
End Qz2455.

Module Qz2456.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 BBCopy Qz1d6c Qz21c2 Qz224b Qz21c4 Qz1d78 Qz1d81 Qz22c5 Qz1d82 Qz20c0 Qz22c4 Qz20c5 Qz20c6 Qz21c5 Qz1d84 Qz21ab Qz1d77 Qz224a Qz22c6 Qz1d6d Qz2395 Qz1d72 Qz21c3 Qz1918 Qz1c0d Qz11a8 Qzd62 Qzdff Qzdb Qz3 Qz1c12 Qz1 Qz1cad Qze7e Qz437 Qz2df Qz2da Qzf95 Qz1d83 Qz436 Qz1bf Qz46 Qze5 Qzd8a Qz93e Qz113c Qz22 Qz11f8 Qz1bb9 Qzd57 Qz45b Qz1bed Qz45f Qz1c9a Qzf1e Qzf23 Qz11f6 Qz17 Qz946 Qzdfe Qz13a3 Qz90 Qzed6 Qz11d3 Qz1c0b Qz1aab Qz2ff Qz60f Qz10 Qzef9 Qz31f Qz7e Qz9ff Qz461 Qz50 Qz51 Qz13e8 Qz1919 Qz684 Qz1a3 Qz5 Qz1d30 Qz1d6a Qz1cd2 Qze5f Qz1d Qzc Qz1197 Qz9ec Qzed0 Qz162 Qz1a2 Qz5f Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Parameters.
Import SourceSemantics.

Import extra.



Definition saved_copy_clear (ev rec addr:word 64):=
saved_slot ev rec addr /\operand_untouched ev addr /\w2n rec<=w2n addr /\
addr<>(ev+n2w 32)%w /\addr<>(ev+n2w 40)%w.

Lemma saved_watch_stack {F} stmt(h s t:state 64 F)ev rec fuel r bs tx msg fence first addr:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->saved_copy_clear ev rec addr ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
copy_watch h s bs tx msg fence first ev rec addr ->copy_watch h t bs tx msg fence first ev rec addr.
Proof.
intros Static M Fr Gap (Cls & _) Run Flow (R & Cell).
exact(conj(regions_stack stmt h s t ev rec fuel r _ _ _ _ _ Static M Fr (proj1(proj1 Cell)) Run Flow R)
(saved_slot_phrase stmt s t ev rec fuel r addr _ Static M Fr Gap Cls Cell Run Flow)).
Qed.

Lemma saved_copy_expand_watch {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
saved_copy_clear ev rec addr ->copy_watch o x bs tx msg fence first ev rec addr ->
copy_watch o t bs tx msg fence first ev rec addr.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
intros (_ & _ & Rx & N32 & N40) (R & _ & Bank & Cell).
split.
- refine(regions_compose o x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp & _ & _ & _ & H & A & Max & _).
refine(owning_heap_frame x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+ unfold heap_ptr_at;rewrite(K (strlit "heap_ptr") ltac:(cbn;tauto));exact H.
+ intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|exact(eq_trans(Hz addr Rx N32 N40)Cell)]].
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/ i=232 ->gas_cell t ev i=gas_cell x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
intros p c P C;rewrite B in P,C by auto;exact(Bank p c P C).
Qed.

Theorem saved_copy_charge_watch input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
saved_copy_clear ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\copy_watch h t bs tx msg fence first ev rec addr \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\copy_watch h u bs tx msg fence first ev rec addr /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Clear Lo Cell Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Zero:preserves_regions h h bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof Clear as(Cls & Unt & Rx & _).
destruct(copy_binding_cells h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|split].
- exact(regions_operand h h t _ _ _ _ _ H Zero).
- exact(operand_cell_step h t ev rec addr _ Fr Unt Cell (proj1(proj1(proj1(proj2 Done)))) K). }
assert(W3:copy_watch h u3 bs tx msg fence first ev rec addr).
{ split;[exact(regions_operand h h u3 _ _ _ _ _ H3 Zero)|].
exact(operand_cell_step h u3 ev rec addr _ Fr Unt Cell (proj1(proj1(proj1(proj2 B3)))) K3). }
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ exact(watch_frame h l3 t _ _ _ _ _ _ _ _ F3
(saved_watch_stack copy_charge h u3 l3 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Lf W3)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(saved_watch_stack copy_charge h u3 u4 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Logic.I W3)as W4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1d.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
pose proof(bal_warm_regions u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc")
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5)as Reg5.
pose proof(copy_warm_above u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5)as High.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
pose proof(proj2(buffered_phrase copy_charge u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
split;[exact(regions_compose h u4 u5 _ _ _ _ _ (proj1 W4) Reg5)|].
apply(high_cell_step u4 u5 ev rec addr _ Fr Gap Rx (proj2 W4)(proj1(proj1 I5))).
intros x A;apply High;change(w2n heap_limit)with scratchStart;lia.
Qed.

Theorem saved_copy_lookup_watch input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let fb:=function_body guestFn_op_extcodecopy in
reached Qz1d.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
saved_copy_clear ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\copy_watch h t bs tx msg fence first ev rec addr \/
writer_seen fb h ev(strlit "warm_after_charge") /\writer_seen fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h copy_after_code u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\copy_watch h u bs tx msg fence first ev rec addr /\
evaluate(copy_after_code,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Clear Lo Cell Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(saved_copy_charge_watch input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ left;exact Done. }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached Qz1d.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(saved_copy_expand_watch start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr
C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
destruct(copy_expand_reads start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(bal_inv_frame h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(reached_return_time _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(ext_code_regions input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D Sys CodeSite U P (N.le_trans _ _ _ Time Ct) Sponge KeyGap After
(proj1(proj1(proj1(proj2 Ben)))) RM CodeCache Idx Order Kaddr Hi Fit Body)as RegZ.
pose proof(ext_high_record input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D (reached_trans _ _ _ _ _ _ Sys CodeSite) U P (N.le_trans _ _ _ Time Ct) Sponge N (proj1(proj2 Ben))
RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
destruct(buffered_code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys (reached_trans _ _ _ _ _ _ At In) U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az & Keep & aa & ak & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof Ben as(_ & _ & ((_ & _ & _ & Stack) & _) & Ix & _).
destruct(reached_initialized_ext_frame_fields input ctxt s0 k sys en en z (ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_trans _ _ _ _ _ _ At In) (reached_root _ _) U P Time Sponge Ix Order Kaddr (or_introl(conj Hi Fit)) Stack Fr Body)as(Cells & _).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
assert(WatchZ:copy_watch h z bs tx msg fence first ev rec addr).
{ split;[exact(regions_compose h en z _ _ _ _ _ (proj1 WatchEn) RegZ)|].
exact(high_cell_step en z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) (proj2 WatchEn)
(proj1(proj1(proj1(proj2 Bz)))) HighZ). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(bal_inv_frame h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|]]].
exact(conj(watch_frame h z u _ _ _ _ _ _ _ _ eq_refl WatchZ)(conj Tail(eq_trans F Ft))).
Qed.

Lemma saved_copy_buffer_watch {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r addr:
saved_copy_clear ev rec addr ->
copy_watch h x bs tx msg fence first ev rec addr ->panSem.code x=guest_table ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->copy_span x ev args ->
Qz7e.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\copy_watch h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch Cy (N & J & LF & LH) Buf Span En Body Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_entry_frame x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
split;[exact(regions_operand h x z _ _ _ _ _ (conj G(conj D(conj B Low))) (proj1 Watch))|].
exact(high_cell_step x z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) (proj2 Watch)
(proj1(proj1(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High))) High). }
split;[exact N|split;[exact(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(lookup_handles_heap_words x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma saved_copy_tail_watch {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r addr:
saved_copy_clear ev rec addr ->
copy_watch h x bs tx msg fence first ev rec addr ->mapped x ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\copy_watch h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch M B Buf Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_frame_buffer u ev /\copy_watch h u bs tx msg fence first ev rec addr).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & G);split;[exact(bal_inv_data h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)|].
split;[exact(buffer_data_transfer s t ev E Fp)|split].
- exact(regions_operand h s t _ _ _ _ _ (conj(f_equal snd E)(conj D(conj H (fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))) (proj1 G)).
- exact(cellP_data s t ev rec addr _ E (proj2 G)). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(saved_copy_buffer_watch u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o addr Clear K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy Cells)). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Watch))E Lf)as(I & _ & K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Watch))E Logic.I)as(I & _ & K).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+ exact(proj1(proj1(proj2(proj2(balance_phrase h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+ exact(saved_watch_stack copy_pc h y z ev rec 3 r _ _ _ _ _ addr CheckPC My Fr Gap Clear R Lf K).
Qed.

Theorem saved_extcopy_body_watch input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready h ->placed_frame_buffer h ev ->
reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_extcodecopy)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
saved_copy_clear ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->
evaluate(function_body guestFn_op_extcodecopy,h)=(r,y) ->finish_or_error r ->
copy_watch h y bs tx msg fence first ev rec addr.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Clear Lo Cell Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(saved_copy_lookup_watch input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Sys Site Time Order Bh Live Floor U V Before KeyGap After Clear Lo Cell Run Good Ty)
as[(Done & Saved)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & Tail & Frame)].
- exact Saved.
- assert(Span:forall site args v,reached copy_guard u site v ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
placed_frame_buffer v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(copy_ready_span h ev rec Ms Fr Gap (proj1(proj1 J)) Bh Ready h eq_refl
(seen_journal_cells h ev (proj1 Ms) Warm Code) u Su site args v Here AtCall Bv). }
destruct(saved_copy_tail_watch u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r addr Clear Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(watch_frame h last y _ _ _ _ _ _ _ _ Frame Cl).
Qed.

Theorem saved_extcopy_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready s ->placed_frame_buffer s ev ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
saved_copy_clear ev rec addr ->handler_outside ev rec addr ->cellP s ev rec addr(memory s addr) ->
preserves_regions s t bs tx msg fence first /\memory t addr=memory s addr.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=60).
assert(Byte:List.In op simple_ops)by(unfold op;cbn;auto 8).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys (function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
copy_watch s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as LF.

change(reached main sys (function_body guestFn_op_extcodecopy)h)in Site.
change(evaluate(function_body guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(buffer_data_transfer s h ev(f_equal (@memory_globals _)Eq)Buf)as Bh.
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
assert(E:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite E;exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _)Eq) Cell)).
destruct(saved_extcopy_body_watch input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Rh Bh Sys Site U V Time Floor Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Before KeyGap After Clear Lo Ch Run Good)as(Reg & Cy).
split;[|now rewrite E in Cy].
refine(regions_compose s h y _ _ _ _ _ (regions_frame s s h _ _ _ _ _ Eq _) Reg).
intros owns Q;exists owns;auto. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->copy_watch s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main sys en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin (BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main sys en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin (BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t (n2w op) kk(proj1 Ms)Fetch Call W)as(z & j & Work & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Action z _ Run Logic.I)as(Reg & _ & _ & Keep).
split;[exact(regions_frame s z (set_locals(locals s)z) _ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg & Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
split.
+ refine(regions_frame s u t _ _ _ _ _ End _).
refine(regions_compose s z u _ _ _ _ _ Reg _).
destruct(exception_catalog_footprint entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(owning_heap_frame z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+ rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qz2456.

Module Qz2457.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz22e6 Qz2390 Qz21c2 Qz20c8 Qz22c9 Qz22d6 Qz2392 Qz2316 Qz2063 Qz2430 Qz22d5 Qz2397 Qz2396 Qz2456 Qz2395 Qz2312 Qz1f41 Qzd62 Qzdb Qz3 Qz436 Qz1bf Qz46 Qzd8a Qz1ba9 Qzd57 Qz1ad0 Qz1c9a Qz90 Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Theorem readable_account_dispatch input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
(op=49 \/op=63 \/op=59) ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
(ws & item & items & _ & _ & _ & _ & _ & _ & Rows) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
destruct(account_dispatch_packet input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt & _ & Obs) & _) & _ & et & rt & atab & ktab & _ & _ & _ & Stt & _ & _ & Links).
pose proof(proj1(proj1 Xt))as(Et & _);pose proof(proj1 Stt)as Epost.
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
pose proof(account_dispatch_records input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as Records.
refine(readable_local s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) N (proj1(proj2(proj1(proj2 X)))) (proj1(proj1 Xt)) Obs _ _ _ _ _ Saved).
- apply regions_to_reserved.
exact(account_dispatch_regions input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first (n2w 0) address lo items
D Kind Root Site U P Time Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call).
- intros i I;destruct I as[<-|I].
+ exact(proj1(proj2 Records)).
+ refine(saved_handles s t ev msg (proj2(proj2 L)) Links _ i ltac:(cbn in I;lia)).
intros j Choice;destruct(saved_handle_site s ev rec j Fr Gap Live Choice)as(Cls & Hand & Unt & Rx & Cell).
exact(account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call).
- intros i Choice;destruct(short_saved_words ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
exact(saved_account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak a
D Kind Root Site U P Time Floor Order N Lo J Ix L Slot Hand Unt ltac:(lia) (saved_slot_apart s ev rec a _ Slot(conj Live eq_refl)) Fetch Call).
- destruct(creation_site s ev rec 112 Fr Gap Live eq_refl)as(Cls & Hand & Unt & Rx & Cell).
exact(account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call).
- exact(proj2(proj2 Records)).
Qed.

Theorem readable_extcopy_dispatch input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
destruct(extcopy_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt & _ & Obs) & _) & _ & et & rt & atab & ktab & _ & _ & _ & Stt & _ & _ & Links).
pose proof(proj1(proj1 Xt))as(Et & _);pose proof(proj1 Stt)as Epost.
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;apply frame_slot_offset;pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
change(dimword 64)with 18446744073709551616;lia. }
assert(Watch:forall j,j=168 \/j=176 ->preserves_regions s t bs tx msg fence first /\gas_cell t ev j=gas_cell s ev j).
{ intros j Choice;destruct(saved_handle_site s ev rec j Fr Gap Live Choice)as(Cls & Hand & Unt & Rx & Cell).
refine(extcopy_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After
(conj Cls(conj Unt(conj Rx _))) Hand Cell).
split;intro Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia. }
pose proof(extcopy_dispatch_records input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as Records.
refine(readable_local s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) N (proj1(proj2(proj1(proj2 X)))) (proj1(proj1 Xt)) Obs _ _ _ _ _ Saved).
- apply regions_to_reserved;exact(proj1(Watch 168(or_introl eq_refl))).
- intros i I;destruct I as[<-|I].
+ exact(proj1(proj2 Records)).
+ exact(saved_handles s t ev msg (proj2(proj2 L)) Links (fun j H=>proj2(Watch j H)) i ltac:(cbn in I;lia)).
- intros i Choice;destruct(short_saved_words ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:saved_copy_clear ev rec a).
{ refine(conj Slot(conj Unt(conj (proj1 Slot) _))).
split;intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia. }
exact(proj2(saved_extcopy_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak a
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand
(saved_slot_apart s ev rec a _ Slot(conj Live eq_refl)))).
- destruct(creation_site s ev rec 112 Fr Gap Live eq_refl)as(Cls & Hand & Unt & Rx & Cell).
refine(proj2(extcopy_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After
(conj Cls(conj Unt(conj Rx _))) Hand Cell)).
split;intro Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
- exact(proj2(proj2 Records)).
Qed.
End Qz2457.

Module Qz2458.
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

Import Qz2f9 Qzed7 Qz1f59 Qz1f5a Qz20b0 Qz1d7f Qz2395 Qz2317 Qz1918 Qzdb Qz3 Qz1 Qz2df Qz2da Qz13d6 Qz13ce Qzf95 Qz1b19 Qzfad Qz1bf Qz46 Qze5 Qz2bf Qz1b09 Qzd8a Qz113c Qz1bb9 Qz45b Qz1c13 Qz45f Qz1c23 Qz1c15 Qz1c26 Qz1c19 Qz17 Qz13a3 Qz63 Qz90 Qz1c0b Qz1adc Qz2ff Qz10 Qz100e Qz20ac Qz31f Qz7e Qz461 Qz50 Qz51 Qz40a Qz1919 Qz1a3 Qz5 Qz1afc Qz1d Qzc Qz1197 Qz1b14 Qzed0 Qz1a2 Qz5f Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* Track the saved output words beyond the 64-byte link prefix. *)
Definition saved_log_watch (ev rec a:word 64):=
(exists off,off<104 /\a=(rec+n2w off)%w) \/w2n ev<=w2n a.

Lemma saved_log_watch_owned {F}(s:state 64 F) ev rec:
frame_record ev ->scratchStart<=w2n rec ->full_packet s ev rec ->
owned_merge_log s ev(saved_log_watch ev rec).
Proof.
intros Fe Rlo (tab & keys & nodes & ord & cap & size & stride & P136 & Rd & Order & Own & Rb & Lh & Cl).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct Own as(l & data & count & c & L88 & Words & Sl & Lp & Pos & Fit & Span & Disj).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Lh l L88)as Lt.
pose proof(w2n_lt l)as Ll.
exists l,data,count,c;split;[exact L88|split;[exact Words|split;[exact Sl|split;[exact Lp|split;[exact Pos|split;[exact Fit|split;[exact Span|]]]]]]].
assert(Ro:forall off,off<104 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;lia).
assert(Lo:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i)by(intros i I;apply frame_slot_offset;cbn in I;change(dimword 64)with 18446744073709551616 in *;intuition lia).
assert(Small:c<dimword 64)by(change(dimword 64)with 18446744073709551616 in *;lia).
destruct(Cl l data c L88(proj1 Words)(proj2(proj2 Words))Small)as(S1 & S2).
intros a X W;destruct W as[(i & Ii & ->)|(Dlo & Dhi)];destruct X as[(off & Off & E)|Hi].
- apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
- rewrite Lo in Hi by assumption;cbn in Ii;intuition lia.
- subst a;rewrite Ro in * by assumption.
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Low|High].
+ destruct(S2 Low (c-1)ltac:(lia))as((hp & _ & End & Limit) & _).
change(w2n heap_limit)with scratchStart in Limit;lia.
+ specialize(S1 High);lia.
- lia.
Qed.

Lemma saved_header {F}(s t:state 64 F)ev rec l:
owned_merge_log s ev(saved_log_watch ev rec) ->gas_cell s ev 88=panSem.Word l ->
gas_cell t ev 88=panSem.Word l ->
(forall i,List.In i [0;8;16] ->gas_cell t l i=gas_cell s l i) ->
owned_merge_log t ev(saved_log_watch ev rec).
Proof.
intros (l0 & data & count & cap & Old & (V0 & V8 & V16) & Rest) L T Keep.
rewrite L in Old;injection Old as <-.
exists l,data,count,cap;split;[exact T|split;[|exact Rest]].
split;[rewrite Keep by(cbn;auto);exact V0|split;rewrite Keep by(cbn;auto);assumption].
Qed.



Definition log_slot {F}(en:state 64 F) ev rec l a (s:state 64 F):=
log_meter en ev rec l s /\owned_merge_log s ev(saved_log_watch ev rec) /\memory s a=memory en a.

Lemma log_slot_calls {F}(start en:state 64 F) ev rec l a:
mapped start ->reached Qz1d.entry_call start(function_body guestFn_op_log)en ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->
forall site f args,log_boundary f=true ->calls_here site f args ->
preserves_invocation(function_body guestFn_op_log)en(log_slot en ev rec l a)site f args.
Proof.
intros Ms Root M Fe Gap Slot site f args B Here x p ls rt r t At (Meter & Own & Old) Enter Body Fl.
pose proof(log_meter_calls start en ev rec l Ms Root M Fe Gap site f args B Here x p ls rt r t At Meter Enter Body Fl)as Mt.
split;[exact Mt|].
destruct Meter as((Sx & (Low & _) & Pl & L) & Bf & Ba & _).
pose proof(proj2(proj2(proj2(proj1 Mt))))as Lt.
pose proof(proj1 Ms)as Cs.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Header:(forall i,List.In i [0;8;16] ->gas_cell t l i=gas_cell x l i) ->owned_merge_log t ev(saved_log_watch ev rec))
by exact(saved_header x t ev rec l Own L Lt).
assert(Same:memory t=memory x ->owned_merge_log t ev(saved_log_watch ev rec) /\memory t a=memory en a).
{ intro Mem;split;[apply Header;intros;unfold gas_cell;now rewrite Mem|now rewrite Mem]. }
assert(Stack:(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->owned_merge_log t ev(saved_log_watch ev rec) /\memory t a=memory en a).
{ intros Name.
assert(Se:stack_effect f=true)by(destruct Name as[->|[->| ->]];reflexivity).
split.
2:{ exact(proj2(saved_writer_cell _ en ev rec a _ M Fe Gap (or_introl(proj2(proj2 Slot))) site f args Se Here x p ls rt r t At(conj Sx Old) Enter Body Fl)). }
apply Header.
destruct Own as(l0 & d & n & c & P & _ & _ & Top & _);rewrite L in P;injection P as <-.
intros i I.
assert(A:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);cbn in I;intuition lia).
assert(K:kept_class ev rec(l+n2w i)%w).
{ split;[right;lia|intros j J E;apply(f_equal w2n)in E;rewrite A,Off in E by(cbn in J;intuition lia);cbn in I;intuition lia]. }
assert(Bank:bank_apart x ev(l+n2w i)%w).
{ intros base cap H T;destruct(Pl base cap H T);cbn in I;intuition lia. }
exact(proj2(proj2(packet_stack_writer _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
}
apply member_name_in in B;cbn in B.
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- apply Stack;auto.
- exact(Same(proj1(reader_keep x t _ args p ls rt r log_reader_names(proj1 Mx)Enter Body))).
- apply Stack;auto.
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(safe_entry_no_err _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(bytes & -> & Arg & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1 & _ & _ & _ & _ & Mem & G).
exact(Same Mem).
- set(u:=set_locals ls(dec_clock x))in *.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).
destruct Slot as(Lo & Hi & _).
split.
+ apply Header;intros i I;unfold gas_cell.
destruct Own as(l0 & d & n & c & P & _ & _ & Top & _);rewrite L in P;injection P as <-.
assert(A:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);cbn in I;intuition lia).
apply Hz;[lia|..];intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;cbn in I;intuition lia.
+ rewrite <-Old;apply Hz;[exact Lo|..];intro Eq;subst a;rewrite Off in Hi by lia;lia.
- exact(Same(proj1(reader_keep x t _ args p ls rt r static_check_reader(proj1 Mx)Enter Body))).
- apply Stack;auto.
Qed.

Lemma log_slot_high {F}(en x t:state 64 F) ev rec l a:
frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->globals t=globals x ->
(forall b,scratchStart<=w2n b ->memory t b=memory x b) ->
log_slot en ev rec l a x ->log_slot en ev rec l a t.
Proof.
intros Fe Gap (Lo & _) G K (Meter & Own & Old).
pose proof(log_meter_high en x t ev rec l Fe Gap G K Meter)as Mt.
pose proof(executing_stack_floor x ev rec (proj1(proj1 Meter)))as Low.
destruct(proj2(proj1 Meter))as((H & _) & _ & L).
split;[exact Mt|split;[|rewrite K by lia;exact Old]].
refine(saved_header x t ev rec l Own L (proj2(proj2(proj2(proj1 Mt)))) _).
destruct Own as(l0 & d & n & c & P & _ & _ & Top & _);rewrite L in P;injection P as <-.
intros i I;apply K;rewrite frame_slot_offset by(pose proof(w2n_lt ev);cbn in I;intuition lia);lia.
Qed.

Lemma log_slot_body {F}(start en:state 64 F)ev rec l nt gas height a:
mapped start ->reached Qz1d.entry_call start(function_body guestFn_op_log)en ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->has_word en(strlit "ntopics")nt ->w2n nt<=4 ->saved_slot ev rec a ->
active_child en ev ->guest_arenas en ->gas_cell en ev 16=Word height ->gas_cell en ev 64=Word gas ->w2n gas<=200000000 ->
preserves_phrase(function_body guestFn_op_log)en(log_slot en ev rec l a)(function_body guestFn_op_log).
Proof.
intros Ms Root M Fe Gap Nt Bound Slot Ev (hp & fp & sp & (H & _) & (_ & Hi & _)) Height G Gas.
assert(Al:allocated_through(w2n hp)(globals en))by(exists hp;split;[exact H|split;[lia|exact Hi]]).
apply(log_body_rule_ev en nt(w2n hp)ev gas height _ M Nt Bound Al Fe Ev Height G Gas).
- intros x y Eq _ _;exact(log_slot_high en x y ev rec l a Fe Gap Slot (f_equal snd Eq)
(fun a _=>f_equal(fun m=>fst m a)Eq)).
- intros x y Eq _ _ Keep;exact(log_slot_high en x y ev rec l a Fe Gap Slot Eq(fun a A=>Keep a(or_intror A))).
- exact(log_slot_calls start en ev rec l a Ms Root M Fe Gap Slot).
- intros x r y R Lx Run Flow.
destruct(reached_log_append en x y _ ev r M (proj1(proj1(proj1(proj1(proj1 Lx))))) R Run Flow)
as(u & z & entry & rv & E & Lg & Mu & Pre & Exec & Post).
assert(Lu:log_slot en ev rec l a u)by(change(log_slot en ev rec l a(state_frame u));rewrite Pre;exact Lx).
change(log_slot en ev rec l a(state_frame y));rewrite Post.
destruct Lu as(Meter & Own & Old).
split;[exact(append_meter en u z ev rec l entry rv Mu Fe Gap E Lg Meter Exec)|].
pose proof(executing_stack_floor u ev rec (proj1(proj1 Meter)))as Rlo.
destruct(proj1(proj2(proj2 Meter)))as(cursor & fb & sb & (Hc & _) & (_ & Lim & _)).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Band:forall b,saved_log_watch ev rec b ->w2n b+8<=w2n cursor \/scratchStart<=w2n b).
{ intros b[(i & I & ->)|Hi'];right;[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia)|];lia. }
destruct(append_scratch_protected u z ev entry cursor rv (saved_log_watch ev rec) Mu Fe Hc Lim Band
ltac:(right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia) Own E Lg Exec)as(T & Keep).
split;[exact T|rewrite <-Old;apply Keep;left;destruct Slot as(_ & _ & i & I & ->);exists i;split;[lia|reflexivity]].
Qed.

Local Opaque dispatcher.
Theorem log_slot_dispatch {F}(start a out:state 64 F) root stack ev rec tail l op gas height addr:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer a ev ->guest_arenas a ->gas_cell a ev 16=Word height ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->
len_aligned a ev ->saved_slot ev rec addr ->handler_outside ev rec addr ->evaluate(frame_dispatch_call,a)=(None,out) ->
memory out addr=memory a addr.
Proof.
intros Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Slot Hand Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(P:=fun z:state 64 F=>executing_stack_state z ev rec /\memory z addr=memory a addr).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF(B & G);split;[exact(executing_stack_data x y ev rec(f_equal (@memory_globals _)SF)B)|now rewrite(f_equal (@memory 64 F)SF:memory y=memory x)]. }
set(en_d:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w op)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(log_dispatch_frame en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:state_frame en=state_frame a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:memory_globals en=memory_globals a)by(unfold memory_globals;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(xinv_data a en root stack ev rec tail l N MG Dom Lx)as Xen.
pose proof Xen as(Sen & Pen & _).
pose proof Sen as((Ev & _) & _).
assert(Bfen:placed_frame_buffer en ev)by exact(buffer_data_transfer a en ev MG Bf).
assert(Baen:guest_arenas en)by(unfold guest_arenas,arena_pointers in *;rewrite G;exact Ba).
assert(H16e:gas_cell en ev 16=Word height)by(unfold gas_cell in *;rewrite Mem;exact H16).
assert(G64e:gas_cell en ev 64=Word gas)by(unfold gas_cell in *;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:log_meter en ev rec l en).
{ split;[exact(conj Sen(watched_logs_start en ev rec tail l Fe Xen))|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(metered_data a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _))))|apply N.le_refl]. }
pose proof(log_slot_body start en ev rec l _ gas height addr Ms Root Men Fe Gap Nt Nb Slot Ev Baen H16e G64e Gas)as PP.
assert(Lf:launch_flow o)by(destruct o;[exact Fl|contradiction Fl]).
pose proof(saved_log_watch_owned en ev rec Fe (executing_stack_floor en ev rec Sen)(proj1 Pen))as Own.
destruct(PP en o zz(reached_root _ _)(conj L0(conj Own eq_refl))Body Lf)as(((Sz & _) & _) & _ & Keep).
split;[exact Sz|now rewrite Keep,Mem]. }
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a out (n2w op) kk(proj1 M)Fetch Call W)as(z & j & Work & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Transfer z _ Run Logic.I)).
- destruct(Transfer z _ Run eq_refl)as(((Ev & Cur & Empty & _) & _) & Keep).
pose proof(mapped_preserved _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & K).
rewrite(f_equal(@memory 64 F)End:memory out=memory u),(K addr Hand);exact Keep.
Qed.
End Qz2458.

Module Qz2459.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz21e8 Qz20b0 Qz20b3 Qz20b8 Qz20b7 Qz2063 Qz2430 Qz1a59 Qz2308 Qz2458 Qz2395 Qz2312 Qz1f55 Qzfad Qzd91 Qz1bf Qz46 Qzd8a Qz113c Qz17 Qz13a3 Qz90 Qz2ff Qz1b10 Qz7e Qz19b7 Qz5 Qz67b Qz1d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.



Lemma readable_log_dispatch (start en u:S) bs pl rows n bo arr tx log buf address msg fence first lo (op:word 8):
mapped start ->reached Qz1d.entry_call start frame_dispatch_call en ->
guest_arenas en ->log_ready en bs tx msg fence first ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo en ->
banked_buffer_head start en ->copy_ready en ->160<=w2n op<=164 ->
eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->
readable_launcher bs tx msg fence first en ->readable_launcher bs tx msg fence first u.
Proof.
intros M R Arena Res Sep Bn Copy Hit Fetch Call Saved.
pose proof(path_mapped _ _ _ _ M R)as Men.
destruct Sep as(((B & Xs) & _) & (P & Rt & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Buf:placed_frame_buffer en ev).
{ destruct Bn as(e & r & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold active_child in E,Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
destruct(copy_cells en ev Buf Arena (Copy ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(load_cell_word en ev 16)as H16.
pose proof(ex_intro _ _ (conj H32 Align):len_aligned en ev)as Al.
destruct(log_meter_dispatch start en u root stack ev rec tail l (w2n op) _ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St & Obs) & _).
assert(Pen:packet_state en ev rec [])by
(split;[exact(proj1(proj1(proj2 X)))|split;[intros p r []|intros tab stride _ _ _ p r b len []]]).
assert(Tail:log_tail_apart en ev [])by(intros l' d c _ _ _ _ _ p r b len []).
pose proof(Res ev Ev)as ResE.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
assert(Pass:preserves_reservations en u bs tx msg fence first).
{ intros owns O.
pose proof O as(hp & _ & _ & _ & Ptr & _ & Hi & _).
pose proof(reserved_frozen_log en ev rec [] l bs tx msg fence first hp owns Pen (proj2(proj2(proj2 X))) ResE Tail O Ptr Hi)as Storage.
destruct(log_protected_dispatch start en u root stack ev rec tail l (w2n op) _ _ hp _ Storage
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_ & Bs & Ts & Keep & _ & stop & Top & Alg & Span).
apply(reserved_tables_across_layout_frame en u bs tx msg fence first hp stop owns O Ptr Top Alg Span Bs Ts Dom Be).
intros old fresh warm Bl Tr W G a A;apply Keep;left;exists old,fresh,warm;auto. }
pose proof Rt as(hp & old & fresh & warm & Layout).
pose proof Layout as(Ptr & _ & Hi & _ & _ & _ & Top & First & _ & _ & Bl & Tr & W & Gr & _).
pose proof(reserved_frozen_log en ev rec [] l bs tx msg fence first hp P Pen (proj2(proj2(proj2 X))) ResE Tail Rt Ptr Hi)as Storage.
destruct(log_protected_dispatch start en u root stack ev rec tail l (w2n op) _ _ hp _ Storage
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_ & _ & _ & Keep & Fields & stop & End & _ & Span).
refine(readable_local en u ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) N (proj1(proj2(proj1(proj2 X)))) (proj1 St) Obs
Pass _ _ (Fields 112(or_introl eq_refl)) _ Saved).
- intros i I;apply Keep;left;exists old,fresh,warm;refine(conj Bl(conj Tr(conj W(conj Gr _)))).
right;right;left;unfold contained_word;cbn in I;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros i Choice;refine(log_slot_dispatch start en u root stack ev rec tail l (w2n op) _ _ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al _ (proj2(short_saved_words ev rec i Fe Gap Choice)) Call).
unfold saved_slot;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]].
- refine(proj2(records_from_words en u tx msg hp stop Ptr End (proj1 Span) Dom Be _)).
intros p Word;apply Keep;left;exists old,fresh,warm;refine(conj Bl(conj Tr(conj W(conj Gr _)))).
destruct(cold_record_word en bs tx msg fence first hp old fresh warm P Layout p Word)
as[A|[A|[A|(r & b & len & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
Qed.
End Qz2459.

Module Qz245a.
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

Import Qz242e Qz2430 Qz1c5 Qz1c6 Qzf43 Qzf Qz2c4 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).




(* A forward slice of the same driver execution, starting at an arbitrary
   iteration. Each continuing iteration consumes at least one tick. *)
Inductive driver_slice (z:S):S->Prop:=
| slice_end:driver_slice z z
| slice_step x y:enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->driver_slice z y ->driver_slice z x.

Lemma slice_snoc z x y:driver_slice x z ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->driver_slice y z.
Proof.
intros Path On Run;induction Path as[|a b A B _ IH].
- exact(slice_step y x y On Run (slice_end y)).
- exact(slice_step y a b A B IH).
Qed.

Lemma slice_clock z x:driver_slice z x ->clock z<=clock x.
Proof.
intros Path;induction Path as[|a b A B _ IH];[lia|].
pose proof(evaluate_clock _ _ _ _ B)as Le;change(clock b<=clock a-1)in Le;lia.
Qed.

Lemma slice_between head a b:Qzf43.driver_prefix head a ->
Qzf43.driver_prefix head b ->clock b<=clock a ->driver_slice b a.
Proof.
intros P Q;induction P as[|x y Trace IH On Run];intro Bound.
- clear Bound;induction Q as[|x y Trace IH On Run];[constructor|exact(slice_snoc _ _ _ IH On Run)].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(frame_loop_enter x On)as(w & _ & _ & Pos).
specialize(IH ltac:(lia));inversion IH as[|a' b' A B Rest];subst;[lia|].
rewrite Run in B;injection B as <-;exact Rest.
Qed.

Section Loss.
Context (bs tx msg fence first:word 64).
Local Abbreviation Live:=(readable_launcher bs tx msg fence first).

Definition readable_loss head hi lo:Prop:=
exists x y,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
lo<=clock y /\clock y<clock x /\clock x<=hi /\Live (dec_clock x) /\~Live y.

Theorem readable_loss_between head a b:Qzf43.driver_prefix head a ->
Qzf43.driver_prefix head b ->clock b<=clock a ->enters_loop frame_guard b=true ->
readable_head bs tx msg fence first a ->~Live (dec_clock b) ->readable_loss head (clock a) (clock b).
Proof.
intros P Q Bound End Seed Fail.
pose proof(slice_between head a b P Q Bound)as Slice.
pose proof(readable_first bs tx msg fence first a Seed)as Ready.
clear Seed Bound;remember(clock a)as hi;assert(Upper:clock a<=hi)by lia;clear Heqhi.
induction Slice as[|x y On Run Tail IH].
- exact(False_rect _(Fail(readable_same bs tx msg fence first b (dec_clock b) eq_refl Ready))).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(frame_loop_enter x On)as(w & _ & _ & Pos).
destruct(classic(Live y))as[Good|Bad].
+ exact(IH (Qzf43.prefix_next head x y P On Run) Good ltac:(lia)).
+ assert(Less:clock y<clock x)by lia.
exists x,y;refine(conj P(conj On(conj Run(conj _(conj (slice_clock b y Tail)
(conj Less(conj Upper(conj (readable_same bs tx msg fence first x (dec_clock x) eq_refl Ready) Bad)))))))).
inversion Tail;subst;assumption.
Qed.
End Loss.
End Qz245a.

Module Qz245b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import HostMemory.
Import Qz230d Qz2312 Qz2304 Qz1a59 Qz1f4f Qz47a Qz1b09 Qz2e3 Qz2cd Qz1c3f Qz1957 Qz1a51 Qz1c53 Qzef9 Qz13d2 Qz13a3 Qzdb Qzd8a.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* View the old memory from the caller's frame. This drops exactly the
   first saved pair, even when the caller is itself suspended by a child. *)
Lemma switch_keeps_reservations (s:S) parent prev bs tx msg fence first:
let u:=switch_parent s parent prev in
preserves_reservations s u bs tx msg fence first /\
preserves_reservations u s bs tx msg fence first.
Proof.
intros u.
assert(Keys:forall k,List.In k registered_handler_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];unfold u,switch_parent;
cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity. }
split;intros owns Rt.
- exact(runtime_tables_heap_frame s u _ _ _ _ _ _ Rt eq_refl eq_refl Keys (fun _ _=>eq_refl)).
- exact(runtime_tables_heap_frame u s _ _ _ _ _ _ Rt eq_refl eq_refl (fun k I=>eq_sym(Keys k I)) (fun _ _=>eq_refl)).
Qed.

Theorem saved_pop_frame (s t:S) child top parent prev tail root stack bs tx msg fence first:
current_chain s child top ((parent,prev)::tail) ->
nested_frames root stack ((parent,prev)::tail) ->tail_full s tail ->
startup_stack t parent prev ->observed_equal s t parent prev ->
preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(forall i,i=72 \/i=80 ->gas_cell t prev i=gas_cell s prev i) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros Chain N Full St Obs Pres Msg Words Saved.
set(u:=switch_parent s parent prev).
assert(C:current_chain u parent prev tail).
{ split;[unfold u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold u,switch_parent;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
apply(spill_chain_memory s u _ _ _ eq_refl).
destruct Chain as(_ & _ & Sp);inversion Sp as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest & Eq);injection Eq as <- <- <-;exact Sub. }
destruct(switch_keeps_reservations s parent prev bs tx msg fence first)as(Fwd & Back).
refine(saved_observed u t parent prev tail root stack bs tx msg fence first C N _ St Obs
(fun owns Rt=>Pres owns(Back owns Rt)) Msg Words _).
- intros p r I;refine(full_packet_frame s u p r (Full p r I) eq_refl _ (fun _ _=>eq_refl)).
intros low(h & H & B);exists h;split;[|exact B].
unfold u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H.
- intros rec p(e & r & fs & (A & B & Ch) & Edge).
destruct C as(E & R & Sp);rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(chain_determined _ _ _ _ Sp _ Ch)as Eq;injection Eq as <-.
destruct(Saved rec p(ex_intro _ child(ex_intro _ top(ex_intro _ ((parent,prev)::tail)
(conj Chain(or_intror Edge))))))as((Links & Out & Res) & Target).
refine(conj(conj Links(conj Out _))Target).
intros l data cap Slot Ptr Cap Small Low.
destruct(Res l data cap Slot Ptr Cap Small Low)as(Fit & owns & Rt & O).
exact(conj Fit(ex_intro _ owns(conj(Fwd owns Rt) O))).
Qed.

Import Qz1c41.

Definition saved_return_fields (s t:S) parent prev bs tx msg fence first:Prop:=
startup_stack t parent prev /\observed_equal s t parent prev /\
preserves_reservations s t bs tx msg fence first /\
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) /\
(forall i,i=72 \/i=80 ->gas_cell t prev i=gas_cell s prev i).

Lemma saved_return (start s t:S) child top parent prev tail bs tx msg fence first:
packet_full_head start s ->current_chain s child top ((parent,prev)::tail) ->
saved_return_fields s t parent prev bs tx msg fence first ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros ((ev & r & fs & root & stack & Ex & N & Spill & _) & All) Chain
(St & Obs & Pres & Msg & Words) Old.
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(All _ _ _ Chain)as((l & _ & (_ & Full & _) & _) & _).
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
exact(saved_pop_frame s t child top parent prev tail root stack0 bs tx msg fence first Chain
Sub (fun q v I=>Full q v(or_intror I)) St Obs Pres Msg Words Old).
Qed.
End Qz245b.

Module Qz245c.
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

Import Qz1c53 Qz22b1 Qz2313 Qz2430 Qz242f Qz1a59 Qz245b Qz1f42 Qzdb Qz13d2 Qz46 Qz1b09 Qz2e3 Qzd8a Qz47a Qz13a3 Qz1c3f Qz1c41 Qzef9 Qz5 Qz2cd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Theorem readable_pop_frame (s t:S) child top parent prev tail root stack bs tx msg fence first:
current_chain s child top ((parent,prev)::tail) ->
nested_frames root stack ((parent,prev)::tail) ->tail_full s tail ->
startup_stack t parent prev ->observed_equal s t parent prev ->
preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(forall i,i=72 \/i=80 ->gas_cell t prev i=gas_cell s prev i) ->
readable_saved bs tx msg fence first s ->readable_saved bs tx msg fence first t.
Proof.
intros Chain N Full St Obs Pres Msg Words Saved.
set(u:=switch_parent s parent prev).
assert(C:current_chain u parent prev tail).
{ split;[unfold u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold u,switch_parent;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
apply(spill_chain_memory s u _ _ _ eq_refl).
destruct Chain as(_ & _ & Sp);inversion Sp as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest & Eq);injection Eq as <- <- <-;exact Sub. }
destruct(switch_keeps_reservations s parent prev bs tx msg fence first)as(Fwd & Back).
refine(readable_observed u t parent prev tail root stack bs tx msg fence first C N _ St Obs
(fun owns Rt=>Pres owns(Back owns Rt)) Msg Words _).
- intros p r I;refine(full_packet_frame s u p r (Full p r I) eq_refl _ (fun _ _=>eq_refl)).
intros low(h & H & B);exists h;split;[|exact B].
unfold u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H.
- intros rec p(e & r & fs & (A & B & Ch) & Edge).
destruct C as(E & R & Sp);rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(chain_determined _ _ _ _ Sp _ Ch)as Eq;injection Eq as <-.
destruct(Saved rec p(ex_intro _ child(ex_intro _ top(ex_intro _ ((parent,prev)::tail)
(conj Chain(or_intror Edge))))))as((Links & Out & Res) & Target).
split.
2:{ destruct Target as(pm & addr & Ptr & Field & K & Place).
exists pm,addr;refine(conj Ptr(conj Field(conj _ Place))).
destruct K as[K|K];[now left|right;exact(created_key_keep s u bs tx msg fence first addr Fwd K)]. }
refine(conj Links(conj Out _)).
intros l data cap Slot Ptr Cap Small Low.
destruct(Res l data cap Slot Ptr Cap Small Low)as(Fit & owns & Rt & O).
exact(conj Fit(ex_intro _ owns(conj(Fwd owns Rt) O))).
Qed.

Theorem readable_pop (start s t:S) child top parent prev tail bs tx msg fence first:
packet_full_head start s ->current_chain s child top ((parent,prev)::tail) ->
saved_return_fields s t parent prev bs tx msg fence first ->
gas_cell t parent 112=gas_cell s parent 112 ->(remaining_links s tx ->remaining_links t tx) ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros ((ev & r & fs & root & stack & Ex & N & Spill & _) & All) Chain
(St & Obs & Pres & Msg & Words) Slot Mark (_ & Marks & Saved & Creation).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(All _ _ _ Chain)as((l & _ & (_ & Full & _) & _) & _).
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
pose proof St as(Act & Cur & _).
refine(conj _(conj (Mark Marks)(conj
(readable_pop_frame s t child top parent prev tail root stack0 bs tx msg fence first Chain
Sub (fun q v I=>Full q v(or_intror I)) St Obs Pres Msg Words Saved)
(creation_pop s t child top parent prev tail root stack0 Chain Sub Act Cur Obs Slot Creation)))).
intros e Active;unfold active_child in Active,Act;rewrite Act in Active;injection Active as <-.
destruct(Saved top parent(ex_intro _ child(ex_intro _ top(ex_intro _ ((parent,prev)::tail)
(conj Chain(or_introl eq_refl))))))as(_ & pm & addr & Ptr & Field & K & Place).
exists pm,addr;refine(conj(eq_trans Slot Ptr)(conj _(conj _ Place))).
2:{ destruct K as[K|K];[now left|right;exact(created_key_keep s t bs tx msg fence first addr Pres K)]. }
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
refine(eq_trans (Obs _ _) Field);split;[right;exact High|].
destruct(nested_frame_geometry _ _ _ Sub)as((_ & Bound & _) & _).
intro Eq;rewrite Eq,frame_slot_offset in High by(pose proof(w2n_lt parent);lia);lia.
Qed.
End Qz245c.

Module Qz245d.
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

Import Qz1a59 Qz245b Qz2312 Qz13e7 Qzdb Qz454 Qz2f5 Qz2cb Qz2df Qz2d9 Qz13d2 Qz13cc Qz46 Qz2b2 Qzd8a Qz17 Qz1911 Qzef9 Qz50 Qz51 Qz13e8 Qz1a51 Qz5 Qzed0 Qz8c.
Import Qze5 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition saved_exit (s z:S) p r bs tx msg fence first:Prop:=
active_child z p /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) /\
observed_equal s z p r /\preserves_reservations s z bs tx msg fence first /\
(forall i,List.In i [32;152;160] ->gas_cell z msg i=gas_cell s msg i) /\
(forall i,i=72 \/i=80 ->gas_cell z r i=gas_cell s r i).

Lemma caught_exit (x s t:S) p r bs tx msg fence first:
w2n msg+176<=scratchStart ->mapped s ->driver_stack_placed t ->evaluate(child_catch,s)=(None,t) ->
saved_exit x s p r bs tx msg fence first ->saved_return_fields x t p r bs tx msg fence first /\gas_cell t p 112=gas_cell s p 112.
Proof.
intros Low Ms Stack Run (P & R & Obs & Pres & Slots & Extra).
pose proof Stack as St.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct St as(ev & rec & Fr & Lo & Gap & Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(exception_catalog_footprint en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
change(active_child s ev)in A;unfold active_child in A,P;rewrite P in A;injection A as <-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))in C;rewrite R in C;injection C as <-.
destruct Stack as(v & b0 & _ & _ & _ & Av & Cr & More).
unfold active_child in Av;rewrite Ev in Av;injection Av as <-.
rewrite Cur in Cr;injection Cr as <-.
destruct(exception_frame_keys en u p r err rv [] eq_refl Ms E P R Fr Gap eq_refl Body)as(_ & High).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).
split.
2: { unfold gas_cell;apply High;split.
- intros i I Eq;apply offset_equal in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in *;lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _).
change scratchEnd with 2965299200 in Roof.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(conj(conj Ev(conj Cur More))(conj _(conj _(conj _ _)))).
- intros a H;refine(eq_trans (High a _) (Obs a H)).
destruct H as(Watch & Done);split;[|exact Done].
intros i I;apply separated_live_slot;[exact(observation_outside p r a Gap Watch)| |].
+ destruct Fr as(_ & Hi & _);change(w2n p+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
+ cbn[List.In]in I;intuition lia.
- intros owns Rt;exact(runtime_tables_heap_frame s (set_locals(locals s)u) _ _ _ _ _ _ (Pres owns Rt) D Byte Keys (fun a B=>Words a ltac:(lia))).
- intros i I;refine(eq_trans (Words (msg+n2w i)%w _) (Slots i I)).
change scratchStart with 2952790016 in Low |- *.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);cbn in I;lia.
- intros i I;exact(eq_trans (High _ (proj2(short_saved_words p r i Fr Gap I))) (Extra i I)).
Qed.

Lemma saved_exit_frame (s z t:S) p r bs tx msg fence first:
state_frame t=state_frame z ->saved_exit s z p r bs tx msg fence first ->
saved_exit s t p r bs tx msg fence first.
Proof.
intros Eq (A & C & Obs & Pres & Slots & Extra).
refine(conj _(conj _(conj _(conj (preserve_reservations_trans s z t _ _ _ _ _ Pres
(preserve_reservations_frame z t _ _ _ _ _ Eq))(conj _ _))))).
- unfold active_child;now rewrite(f_equal globals Eq:globals t=globals z).
- now rewrite(f_equal globals Eq:globals t=globals z).
- unfold observed_equal;now rewrite(f_equal (@memory _ _) Eq:memory t=memory z).
- unfold gas_cell;now rewrite(f_equal (@memory _ _) Eq:memory t=memory z).
- unfold gas_cell;now rewrite(f_equal (@memory _ _) Eq:memory t=memory z).
Qed.

Lemma saved_exit_suffix (s z t:S) p r bs tx msg fence first:
w2n msg+176<=scratchStart ->mapped z ->driver_stack_placed t ->
(state_frame t=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame t=state_frame u) ->
saved_exit s z p r bs tx msg fence first ->saved_return_fields s t p r bs tx msg fence first /\gas_cell t p 112=gas_cell z p 112.
Proof.
intros Low M St [Eq|(h & u & H & Catch & U)] Exit.
- split;[|exact(f_equal(fun st: S=>gas_cell st p 112)Eq)].
destruct(saved_exit_frame s z t _ _ _ _ _ _ _ Eq Exit)as(P & R & More).
destruct St as(v & b & _ & _ & _ & A & C & Rest).
unfold active_child in A,P;rewrite P in A;injection A as <-;rewrite R in C;injection C as <-.
exact(conj(conj P(conj R Rest))More).
- assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(Su:driver_stack_placed u)by(change(driver_stack_placed(state_frame u));now rewrite <-U).
destruct(caught_exit s h u p r bs tx msg fence first Low Mh Su Catch
(saved_exit_frame s z h _ _ _ _ _ _ _ H Exit))as(((A & B & Rest) & More) & Slot).
split;[|unfold gas_cell in Slot |- *;now rewrite(f_equal (@memory _ _)U:memory t=memory u),Slot,(f_equal (@memory _ _)H:memory h=memory z)].
destruct(saved_exit_frame s u t p r bs tx msg fence first U (conj A(conj B More)))as(_ & _ & Done).
split;[|exact Done].
apply(startup_stack_data u t p r);[|exact(conj A(conj B Rest))].
change(memory_globals(state_frame t)=memory_globals(state_frame u));now rewrite U.
Qed.
End Qz245d.

Module Qz245e.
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
Import Qz1c54 Qz1924 Qz1a7d Qz204f Qz2014 Qz1a59 Qz1f4f Qz1a6b Qz1f4e Qz1a57 Qz1f55 Qzd62 Qzf0a Qzdb Qz204e Qz44c Qz150 Qz46 Qze5 Qz1b09 Qz7f Qz2e3 Qzd8a Qz113c Qz39b Qz1ad0 Qz1208 Qz19a2 Qz1af8 Qzef9 Qz50 Qz1c99 Qz1b90 Qz1b0a Qzd6c Qz5 Qz2032 Qz1218 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Section ParkedReturn.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let builder:=BuilderKeyBuffer buf.
Definition parked_return_entry (s:state 64 F):Prop:=
joint_live bs pl rows n bo arr tx log builder msg fence first s /\
exists child rec parent previous kind message,
startup_stack s child rec /\frame_link s rec parent previous kind message /\
w2n child+280<=w2n parent /\suspended_operand_stack s parent /\frame_record parent /\
scratchStart<=w2n previous /\w2n previous+104<=w2n parent /\
child_message_links s parent msg /\placed_frame_buffer s parent /\holds(suspended_output parent rec)(memory s) /\
reserved_chain s bs tx msg fence first [(parent,previous)] /\full_packet s parent previous /\
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first /\log_above s parent fence /\
reserved_log s bs tx msg fence first parent.

Definition parked_return_fields (x:state 64 F):=
joint_live bs pl rows n bo arr tx log builder msg fence first x /\
forall child rec parent previous kind message rest,
current_chain x child rec ((parent,previous)::rest) ->
frame_link x rec parent previous kind message ->
child_message_links x parent msg /\holds(suspended_output parent rec)(memory x) /\
reserved_log x bs tx msg fence first parent /\
(forall b len,relocated_segment x parent b len ->journal_separated x tx log b len \/undo_clear x tx log b len).

Lemma parked_return (start x ep s:state 64 F):
banked_buffer_head start x ->reserved_full_head start x bs tx msg fence first ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame s=state_frame ep ->epilogue_protected x s ->
preserves_reservations x s bs tx msg fence first ->replay_extension x s bs tx msg ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order s msg ->reserved_undo_words x s bs tx msg fence first log ->group_pass x s log ->packet_seed bs tx log msg fence first x ->parked_return_fields x ->
parked_return_entry s.
Proof.
intros(child & rec & tail & root & stack & Ex & N & Ch & Launch & Pk & ActiveBuf & fp & Fm & Buf)
Head Test Same Protection Pres Replay Tables Order Words Pass Seed (Jx & Fields).
pose proof Protection as(Hi & Keys & _).
pose proof Ex as((Act & Cur & (ew & Empty) & Pl) & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi & _)).
unfold active_child in Act,Act1;rewrite Act in Act1;injection Act1 as <-;rewrite Cur in Cur1;injection Cur1 as <-.
assert(Keys4:forall k,List.In k [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals s)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Cs:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Ce:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(
change(FLOOKUP(globals(state_frame ep))(strlit "cur_cont")=Some(ValWord rec));rewrite <-Same;exact Cs).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_ & End & _);lia).
assert(R:forall i,i<=104 ->gas_cell s rec i=gas_cell x rec i).
{ intros i L;unfold gas_cell;apply Hi;change(w2n heap_limit)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite frame_slot_offset by lia;lia. }
assert(Nz:gas_cell x rec 16<>panSem.Word(n2w 0)).
{ unfold kind_test in Test;cbn[eval]in Test.
destruct(eval ep (gas_load(strlit "cur_cont")16)) as [[[tag]| | ]|] eqn:L;try discriminate Test.
pose proof(read_cell_word _ _ _ _ (gas_address_eval ep _ rec 16 Ce) L)as E.
change(gas_cell(state_frame ep)rec 16=panSem.Word tag)in E;rewrite <-Same in E.
change(gas_cell s rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as <-;discriminate Test. }
destruct(parked_link_parent2 x root stack child rec tail N Ch Pk Nz)
as(parent & prev & kind & message & rest & -> & Link & Nk & Fc & Ord & Gap & Fp & Gp & Bank).
destruct(Fields child rec parent prev kind message rest (conj Act(conj Cur Ch))Link)
as(ParentLinks & Out & Logx & Keep).
assert(Low:scratchStart<=w2n prev)by(destruct Fc as(L & _);lia).
destruct(saved_packet bs tx log msg fence first start x s child rec parent prev rest Head Words Pass Seed (conj Act(conj Cur Ch)) Fp Low Keep)as(Cx & Fullx & LowKeep).
destruct(parked_packet x s bs tx msg fence first parent prev Protection Pres Cx Fullx Logx LowKeep)as(C & Full & Logs).
pose proof C as(owns & (hp & os & fs & ws & _ & _ & Limit & _ & _ & FM & MF & FH & _) & _).
assert(FS:w2n fence<=scratchStart)by(change(w2n hp<=scratchStart)in Limit;lia).
destruct(reserved_log_facts s bs pl rows n bo arr tx log builder msg fence first parent prev Fp Full FM FS Logs)as(Own & Floor).
pose proof(proj1(parked_stack_placement x x child parent prev rest Pl ltac:(lia) Bank(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof(parked_parent_placed x fp child rec parent prev rest Fm Buf)as PB.
assert(St:startup_stack s child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact Act|split;[exact Cs|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(placed_stack_kept x s child rec Hi Keys4 Fc Rlo Top Pl). }
assert(Lk:frame_link s rec parent prev kind message).
{ unfold frame_link;rewrite !R by lia;rewrite Hi by exact Rlo;exact Link. }
destruct(Replay(joint_to_reads x bs pl rows n bo arr tx log builder msg fence first Jx))as(Reads & Cells).
pose proof(restored_links x s parent msg Fp Protection Cells ParentLinks)as Links.
assert(Active:child_message_links x child msg).
{ destruct Jx as(_ & (ev0 & r0 & a & b & _ & _ & _ & (Ev & _) & _ & _ & ChildLinks) & _).
unfold active_child in Ev;rewrite Act in Ev;now injection Ev as <-. }
pose proof(reads_to_joint s child rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fc Rlo Ord St
(placed_buffer_kept x s child rec Hi Keys4 Fc Rlo Top ActiveBuf)
(restored_links x s child msg Fc Protection Cells Active))as Joint.
split;[exact Joint|exists child,rec,parent,prev,kind,message].
assert(Above:w2n child+280<=w2n parent)by lia.
refine(conj St(conj Lk((conj Above(conj _ (conj Fp(conj Low(conj Gp(conj Links(conj _ (conj _ (conj C(conj Full(conj Own (conj Floor Logs))))))))))))))).
- apply suspend_placed_stack;exact(placed_stack_kept x s parent rec Hi Keys4 Fp Rlo Top PlP).
- exact(placed_buffer_kept x s parent rec Hi Keys4 Fp Rlo Top PB).
- exact(suspended_kept x s parent rec Hi Fp Rlo Top Out).
Qed.
End ParkedReturn.
End Qz245e.

Module Qz245f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import panLang.
Import Qzdb Qz1 Qz1a6f Qz44f Qz34d Qz151 Qzd91 Qz150 Qz324 Qz47a Qz7e Qz50 Qz843 Qz5.
Open Scope N_scope.


Local Opaque evaluate.


Import alignment.
Local Opaque guest_table.


(* A caught EvmErr can only escape after the creation prefix. Expose that
   prefix before asking whether the saved continuation survived. *)
Theorem creation_cut {F} (s t:state 64 F) child rec parent previous msg result :
code s=guest_table ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous (n2w 2) msg ->
evaluate(finish_body,s)=(Some result,t) ->
exists en mid,reached finish_body s creation_finish_prefix en /\ state_frame en=state_frame s /\
has_word en(strlit "kind")(n2w 2) /\has_word en(strlit "child")child /\has_word en(strlit "msg")msg /\
evaluate(creation_finish_prefix,en)=(None,mid) /\
(gas_cell mid rec 8=panSem.Word previous ->
exists u last,reached finish_body s finish_dispatch u /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\
FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\
has_word u(strlit "child")child /\ has_word u(strlit "kind")(n2w 2) /\ has_word u(strlit "msg")msg /\
state_frame u=state_frame(switch_parent mid parent previous) /\
evaluate(finish_dispatch,u)=(Some result,last) /\ state_frame last=state_frame t /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56)).
Proof.
intros Code Flow Rec Child (Parent & Prev & Kind & Msg) E.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
pose proof(reached_root finish_body s) as Path.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path E) as (r & z & R & Step & Body & M0);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body) as (c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ ok site E) as (val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48 (load_cell_word s rec 48) Path OK.
read_saved_binding rec Body' 56 (load_cell_word s rec 56) Path OK.
read_saved_binding rec Body' 72 (load_cell_word s rec 72) Path OK.
read_saved_binding rec Body' 80 (load_cell_word s rec 80) Path OK.
do 1 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") (n2w 2) /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
assert(Site:reached finish_body s creation_finish_prefix entry)by(exact(reached_child _ _ _ _ _ _ Path (seq_left_run _ _ _))).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_)=_=>change q with creation_finish_prefix in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(creation_finish_prefix,entry))as[[r|]mid]eqn:Pre.
{ injection Body' as Eq _;subst r;exfalso.
destruct Flow as[(v & ->)|(v & ->)].
- exact(no_body_return_sound _ creation_prefix_returns _ _ _ Pre).
- exact(creation_prefix_avoids_evm entry mid v Code Pre). }
exists entry,mid;refine(conj Site(conj eq_refl(conj K(conj Ch(conj M(conj Pre _)))))).
intro Mid.
pose proof(reached_child _ _ _ _ _ _ Path (seq_right_run _ _ _ _ Pre))as Visit.
assert(Rm:has_word mid(strlit "rec")rec) by(unfold has_word;rewrite(frame_slot_sound (strlit "rec") creation_finish_prefix eq_refl _ _ _ Pre I);exact Re).
assert(Pm:has_word mid(strlit "parent")parent) by(unfold has_word;rewrite(frame_slot_sound (strlit "parent") creation_finish_prefix eq_refl _ _ _ Pre I);exact P).
rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_assignment_result _ _ _ rest mid _ _ OK After) as (u & SetEv & Next);pose proof(reached_child _ _ _ _ _ _ Visit (seq_right_run _ _ _ _ SetEv)) as V1 end.
rewrite evaluate_eqn in SetEv;cbn [evaluate_body eval] in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _) in SetEv;[injection SetEv as <-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(seq_assignment_result _ _ _ rest ps _ _ OK Next) as (d & SetRec & Dispatch);
pose proof(reached_child _ _ _ _ _ _ V1 (seq_right_run _ _ _ _ SetRec)) as V2 end.
rewrite evaluate_eqn in SetRec;cbn [evaluate_body] in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e) as [v|] eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(record_value _ rec 8 previous v Rm Mid Read) as ->.
destruct(is_valid_value _ _ _ _) in SetRec;[injection SetRec as <-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:unfold has_word;cbn[set_kvar set_global set_globals locals];
lazymatch goal with |- FLOOKUP _ ?key = _ =>
rewrite(frame_slot_sound key creation_finish_prefix eq_refl _ _ _ Pre I) end;
unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz245f.

Module Qz2460.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition excludes_zero_error {F}(p:prog 64):=forall (s t:state 64 F),code s=guest_table ->
evaluate(p,s)<>(Some(Exception(strlit "EvmErr")(ValWord(n2w 0))),t).
Lemma nz_seq {F} p q:@excludes_zero_error F p ->@excludes_zero_error F q ->@excludes_zero_error F(Seq p q).
Proof.
intros P Q s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[r|]u] eqn:B;[injection E as -> ->;exact(P _ _ C B)|exact(Q _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E)].
Qed.
Lemma nz_dec {F} k sh e p:@excludes_zero_error F p ->@excludes_zero_error F(Dec k sh e p).
Proof. intros P s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(bool_decide _)|];try discriminate E;destruct(evaluate(p,_)) as[r u] eqn:B;injection E as -> _;exact(P (set_var k v s) _ C B). Qed.
Lemma nz_branch {F} g p q:@excludes_zero_error F p ->@excludes_zero_error F q ->@excludes_zero_error F(If g p q).
Proof. intros P Q s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _) in E;[exact(P _ _ C E)|exact(Q _ _ C E)]. Qed.
Definition callee_nonzero {F}(name:mlstring):=forall (args:list(panSem.v 64)) p ls rt,
lookup_code guest_table name args=Some(p,(ls,rt)) ->@excludes_zero_error F p.
Lemma nz_bound {F} name k sh args tail:@callee_nonzero F name ->@excludes_zero_error F tail ->
@excludes_zero_error F (DecCall k sh name args tail).
Proof.
intros Fn P s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E].
destruct(evaluate(tail,_)) as[o u] eqn:R in E;injection E as -> _.
exact(P (set_var k v(set_locals(locals s)z)) _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) R).
- injection E as -> -> _;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ C B).
Qed.
Lemma nz_plain_call {F} name args dst:@callee_nonzero F name ->@excludes_zero_error F (panLang.Call(Some(dst,None))name args).
Proof.
intros Fn s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _) in E;[discriminate E|];destruct dst as[[vk key]|];try discriminate E;destruct(is_valid_value _ _ _ _) in E;discriminate E.
- injection E as -> -> _;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ C B).
Qed.

(* Refuse any dynamic EvmErr payload. Check literal errors by reduction. *)
Fixpoint nonzero_errors (allow:mlstring->bool)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>nonzero_errors allow a && nonzero_errors allow b
|Dec _ _ _ q=>nonzero_errors allow q
|panLang.Call (Some(_,None)) f _=>allow f
|panLang.Call _ _ _=>false
|DecCall _ _ f _ q=>allow f && nonzero_errors allow q
|Raise _ e=>match e with panLang.Const w=>negb(bool_decide(w=n2w 0))|_=>false end
|_=>nonthrowing_loop_code p end.
Lemma nz_literal {F} tag e:
(match e with panLang.Const w=>negb(bool_decide(w=n2w 0))|_=>false end)=true ->
@excludes_zero_error F (Raise tag e).
Proof.
destruct e;intro B;try discriminate B;intros s t C E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP _ _)in E;try discriminate E;destruct(_ && _)%bool in E;try discriminate E.
injection E as _ Eq _;subst;discriminate B.
Qed.
Lemma nonzero_errors_sound {F} allow: (forall f,allow f=true ->@callee_nonzero F f) ->
forall p,nonzero_errors allow p=true ->@excludes_zero_error F p.
Proof.
intros Env p;induction p;intro B;cbn [nonzero_errors] in B.
all:try solve[intros s t C;exact(nonthrowing_loop_sound (_,s) B _ (ValWord(n2w 0)) t)].
all:try solve[intros s t C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[apply nz_dec;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply nz_seq;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply nz_branch;auto].
all:try solve[apply nz_literal;exact B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply nz_bound;auto].
destruct o as[[dst [[tag[key h]]|]]|];[discriminate B|apply nz_plain_call;auto|discriminate B].
Qed.
Fixpoint nonzero_callee (fuel:nat)(name:mlstring):bool:=
match fuel with O=>false|S k=>match FLOOKUP guest_table name with
|Some(_, (p,_))=>nonzero_errors(nonzero_callee k)p|None=>false end end.
Lemma nonzero_callee_sound {F} fuel name:nonzero_callee fuel name=true ->@callee_nonzero F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn [nonzero_callee] in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP guest_table name) as[[ps[b sh]]|] eqn:Fn;[|discriminate H];destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exact(nonzero_errors_sound _ (fun f=>IH f) b H).
Qed.

Import Qz1a6e Qz1a6d.
Theorem deposit_error_nonzero {F}(s t:state 64 F) err:
code s=guest_table ->
evaluate(function_body guestFn_create_finish,s)=(Some(Exception(strlit "EvmErr")(ValWord err)),t) ->
err<>n2w 0.
Proof.
intros C Run Eq;subst err.
enough(H:@excludes_zero_error F (function_body guestFn_create_finish))by exact(H s t C Run).
apply nz_dec,nz_dec,nz_seq;[apply(nonzero_errors_sound _ (@nonzero_callee_sound F 4));vm_compute;reflexivity|].
apply nz_seq;[apply(nonzero_errors_sound _ (@nonzero_callee_sound F 4));vm_compute;reflexivity|].
apply nz_bound;[apply(nonzero_callee_sound 4);vm_compute;reflexivity|].
apply nz_seq;[apply(nonzero_errors_sound _ (@nonzero_callee_sound F 4));vm_compute;reflexivity|].
apply nz_seq;[apply(nonzero_errors_sound _ (@nonzero_callee_sound F 4));vm_compute;reflexivity|].
exact(fun x y=>creation_install_avoids_evm x y (ValWord(n2w 0))).
Qed.
End Qz2460.

Module Qz2461.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz464 Qz2029 Qz3 Qz1a6e Qz6c6 Qz4c9 Qz2b8 Qzd8a Qz45f Qz17 Qz18c0 Qz2ff Qz7e Qz51 Qz466 Qz5 Qz93 Qz1a2.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import extra.
Local Opaque evaluate guest_table.
Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qz93.global_env F (arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd (arithmetic_reader_sound 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check (arithmetic_reader 12) b=true).
{ unfold fee_entry in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "charge_state_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.

(* Before installation the only stores touch fee counters in the child.
   This also covers a fee helper that raises after a partial charge. *)
Definition child_fee_frame {F}(x y:state 64 F) child:Prop:=
globals y=globals x /\memaddrs y=memaddrs x /\be y=be x /\
forall a,outside_fee_words child a ->memory y a=memory x a.

Section CaughtFee.
Context {F:Type}(start:state 64 F)(child:word 64).
Let P(x:state 64 F):=child_fee_frame start x child.
Let live(x:state 64 F):=P x /\active_child x child.
Local Lemma Move x y:mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros M E D B (G & T & U & W).
refine(conj(eq_trans(f_equal snd E)G)(conj(eq_trans D T)(conj(eq_trans B U)_))).
intros a H;rewrite(f_equal fst E:memory y=memory x);exact(W a H).
Qed.
Local Lemma lift x y:mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->live x ->live y.
Proof. intros M H D B (Px & Ev);split;[exact(Move x y M H D B Px)|unfold active_child;now rewrite(f_equal snd H:globals y=globals x)]. Qed.
Local Definition before_deposit p:=invariant_check (arithmetic_read_only(arithmetic_reader 5)) fee_entry p.
Local Lemma fee_fields p:before_deposit p=true ->forall x r z,mapped x ->live x ->evaluate(p,x)=(r,z) ->launch_flow r ->live z.
Proof.
intros Check x r z M L E Fl.
refine(mapped_invariant_check p x live _ _ p M lift _ _ Check x r z (reached_root _ _) L E Fl).
- intros q Test s res t At Ps Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(lift s t Ms (arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Test s t res (proj1 Ms) Run) D B Ps).
- intros q f args Fee Here s b ls rt res t At ((G & Dom & Byte & W) & Ev) Enter Run Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
set(en:=set_locals ls(dec_clock s))in *.
pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Ms)in Look.
pose proof(fee_globals f Fee vs b ls rt Look en t res (proj1 Ms) Run)as Eq.
change(globals t=globals s)in Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[|unfold active_child;now rewrite Eq].
refine(conj(eq_trans Eq G)(conj(eq_trans D Dom)(conj(eq_trans B Byte)_))).
intros a Away;refine(eq_trans _ (W a Away)).
exact(run_memory_cell b en a (proj1 Ms)
(separated_fee_writes s _ _ _ _ _ child a (proj1 Ms) Ev Away Fee Enter)
(_,_) (reached_root _ _)(Qz2b8.checked_callee _ _ _ _ _ _ (proj1 Ms)Enter)res t Run).
Qed.
Local Definition caught(p:prog 64):=forall (s t:state 64 F) err,mapped s ->live s ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->P t.
Local Lemma caught_decl k sh e q:caught q ->caught(Dec k sh e q).
Proof.
intros Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:S;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Run in E;injection E as -> <-.
eapply(Move u);[exact(mapped_preserved _ _ _ _ Run M)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err M (lift s en M eq_refl eq_refl eq_refl L)Run).
Qed.
Local Lemma caught_seq p q:before_deposit p=true ->caught q ->caught(Seq p q).
Proof.
intros Check Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[res|]u]eqn:Run.
- injection E as -> <-;exact(proj1(fee_fields p Check s _ u M L Run eq_refl)).
- exact(Next u t err(mapped_preserved _ _ _ _ Run M)(fee_fields p Check s None u M L Run I)E).
Qed.
Local Lemma caught_read k sh f args q:@preserves_call F f ->caught q ->caught(DecCall k sh f args q).
Proof.
intros Read Next s t err M L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Cl;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[o z]eqn:B.
rewrite(proj1 M)in Look;pose proof(Read _ _ _ _ Look (set_locals ls(dec_clock s)) z o (proj1 M) B)as Same.
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & Bt & _).
assert(Keep:forall u:state 64 F,memory_globals u=memory_globals z ->memaddrs u=memaddrs z ->be u=be z ->live u).
{ intros u H U V;exact(lift s u M (eq_trans H Same)(eq_trans U D)(eq_trans V Bt)L). }
destruct o as[[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool eqn:C in E;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[r u]eqn:Q in E;injection E as -> <-.
assert(Me:mapped en)by exact(mapped_preserved _ _ _ _ B M).
eapply(Move u);[exact(mapped_preserved _ _ _ _ Q Me)|reflexivity|reflexivity|reflexivity|].
exact(Next en u err Me (Keep en eq_refl eq_refl eq_refl)Q).
- injection E as -> -> <-;apply(proj1(Keep (empty_locals z) eq_refl eq_refl eq_refl)).
Qed.
Local Lemma caught_body:caught body.
Proof.
apply caught_decl,caught_decl,caught_seq;[reflexivity|].
apply caught_seq;[reflexivity|].
apply caught_read;[exact(arithmetic_reader_sound 5 (strlit "words_of")eq_refl)|].
apply caught_seq;[reflexivity|];apply caught_seq;[reflexivity|].
intros s t err M L E;exfalso;exact(creation_install_avoids_evm s t err(proj1 M)E).
Qed.
Theorem caught_fee_frame t err:
mapped start ->active_child start child ->
evaluate(body,start)=(Some(Exception(strlit "EvmErr")err),t) ->child_fee_frame start t child.
Proof.
intros M A R;refine(caught_body start t err M _ R);split;[repeat split;intros;reflexivity|exact A].
Qed.
End CaughtFee.
End Qz2461.

Module Qz2462.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2cd Qz2c1.
Import Qz2d4 Qz2bf Qzd9 Qz152 Qz2ce Qz2cb Qz2e4 Qze5 Qz4c Qz7f Qz2e3.
Import lemmas.
Import Qz479 Qzda.
Import Qz47b Qz47c Qz2be Qz2bc Qz44a.
Import Qz47d.
Import Qz47f.
Import Qz488 Qz352 Qz2f1.
Import Qz2a5 Qz489 ProtectedGlobal Qz48a Qz2d0 Qz2d6 Qz192 Qz2cf Qz51 Qz2e3 Qz2c2.
Import Qz2da Qz1c0 Qz2d5 Qz2d8.
Import Qz4b0 Qz1a6f Qz48c Qz486 Qz95d Qz13c6 Qz47e Qz18a Qz1a2 Qz2f5.
Import extra.
Import Qzc Qz10 Qz4f3 Qz7 Qz4d Qz4c Qz64.
Definition deposit_clear:=Seq(clear_cell 120 (Var Global(strlit "evm_empty")))(clear_cell 128 (panLang.Const(n2w 0))).
Definition deposit_refill:=discard "refill_frame_state_gas" [].
Definition deposit_halt:=unary_statement(strlit "frame_halt")(Var Local(strlit "err")).
Example deposit_exception_shape:create_exception_handler=
Seq failed_create_restore (Seq deposit_refill (Seq deposit_halt deposit_clear)).
Proof. reflexivity. Qed.
End Qz2462.

Module Qz2463.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz464 Qz47e Qzdb Qz3 Qz1 Qz2462 Qz2da Qz486 Qzd8 Qz46 Qze5 Qz4d Qz4c Qz7f Qzd8a Qz324 Qz17 Qz2e4 Qz5 Qz93 Qz152 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst guest_table evaluate.



Definition outside_recovery (child a:word 64):=forall i,List.In i [64;72;120;128;160;184;192] ->a<>(child+n2w i)%w.
Lemma recovery_globals {F} p(s t:state 64 F) r:
(p=function_body guestFn_refill_frame_state_gas \/p=function_body guestFn_frame_halt) ->
code s=guest_table ->evaluate(p,s)=(r,t) ->globals t=globals s.
Proof.
intros P C Run;refine(globals_check_sound (arithmetic_reader 12) _ p _ s t r C Run).
- intros g H args q loc ret L u v o Code E;exact(f_equal snd (arithmetic_reader_sound 12 g H args q loc ret L u v o Code E)).
- destruct P as[->| ->];vm_compute;reflexivity.
Qed.
Theorem refill_frame {F}(s t:state 64 F)child:
mapped s ->frame_record child ->active_child s child ->evaluate(deposit_refill,s)=(None,t) ->
globals t=globals s /\forall a,outside_recovery child a ->memory t a=memory s a.
Proof.
intros M Fr Ev Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(gas_cell en child 64)as[reg]eqn:R;destruct(gas_cell en child 192)as[spill]eqn:S.
pose proof(frame_slot_read en child 64 reg Ev (scalar_frame_access en child 64 M Fr ltac:(lia) eq_refl)R)as G.
pose proof(frame_slot_read en child 192 spill Ev (scalar_frame_access en child 192 M Fr ltac:(lia) eq_refl)S)as D.
split;[exact(recovery_globals _ en z _ (or_introl eq_refl) (proj1 M) Body)|].
intros a Warm;apply(refill_frame_writes en z child reg spill rv Ev G D Body).
intros i [<-|[<-|[<-|[]]]];apply Warm;cbn;tauto.
Qed.

Theorem halt_frame {F}(s t:state 64 F)child err:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "err")err ->evaluate(deposit_halt,s)=(None,t) ->
globals t=globals s /\gas_cell t child 160=panSem.Word err /\forall a,outside_recovery child a ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Run.
assert(Fn:FLOOKUP(code s)(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _ (Var Local(strlit "err")) err _ Fn Err Run)as(rv & z & Body & ->).
set(en:=unary_entry s(strlit "err")err)in *.
destruct(gas_cell en child 64)as[reg]eqn:R;destruct(gas_cell en child 184)as[spent]eqn:S.
pose proof(frame_slot_read en child 64 reg Ev (scalar_frame_access en child 64 M Fr ltac:(lia) eq_refl)R)as G.
pose proof(frame_slot_read en child 184 spent Ev (scalar_frame_access en child 184 M Fr ltac:(lia) eq_refl)S)as D.
split;[exact(recovery_globals _ en z _ (or_intror eq_refl) (proj1 M) Body)|].
split;[exact(proj2(proj2(frame_halt_balance en z child spent reg err rv Ev eq_refl D G Body)))|].
intros a Warm;apply(halt_frame_writes en z child spent reg err rv Ev eq_refl D G Body).
intros i [<-|[<-|[<-|[]]]];apply Warm;cbn;tauto.
Qed.


Definition recovery_suffix:=Seq deposit_refill (Seq deposit_halt deposit_clear).
Theorem recovery_frame {F}(s t:state 64 F) child err empty:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "err")err ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(recovery_suffix,s)=(None,t) ->
globals t=globals s /\gas_cell t child 160=panSem.Word err /\
forall a,outside_recovery child a ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Empty Run.
destruct(sequence_normal_parts _ _ _ _ Run)as(v & Refill & End).
destruct(sequence_normal_parts _ _ _ _ End)as(w & Halt & Clear).
destruct(refill_frame s v child M Fr Ev Refill)as(Gv & Wv).
assert(Ev':active_child v child)by(unfold active_child;now rewrite Gv).
assert(Errv:has_word v(strlit "err")err).
{ unfold has_word;rewrite(frame_slot_sound _ deposit_refill eq_refl _ _ _ Refill Logic.I);exact Err. }
destruct(halt_frame v w child err (mapped_preserved _ _ _ _ Refill M) Fr Ev' Errv Halt)as(Gw & Flag & Ww).
assert(Ew:active_child w child)by(unfold active_child;now rewrite Gw,Gv).
assert(EmptyW:FLOOKUP(globals w)(strlit "evm_empty")=Some(ValWord empty))by(now rewrite Gw,Gv).
destruct(sequence_normal_parts _ _ _ _ Clear)as(z & A & B).
destruct(store_keeps_bindings _ _ _ _ A)as(_ & G).
destruct(store_keeps_bindings _ _ _ _ B)as(_ & J).
assert(Ez:active_child z child)by(unfold active_child;rewrite G;exact Ew).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval _ _ _ 120 Ew) (EmptyW:eval w (Var Global(strlit "evm_empty"))=_) A)as(_ & _ & X).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval _ _ _ 128 Ez) (eq_refl:eval z (panLang.Const(n2w 0))=_) B)as(_ & _ & Y).
split;[now rewrite J,G,Gw,Gv|split].
- unfold gas_cell;rewrite Y,X by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);exact Flag.
- intros a H;rewrite Y,X by(apply H;cbn;tauto);now rewrite Ww,Wv by exact H.
Qed.
End Qz2463.

Module Qz2464.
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
Import Qz21e4 Qz21ea Qz2460 Qz2461 Qz2463 Qz1979 Qz1a55 Qz1a59 Qz1a6b Qzd62 Qzdb Qz3 Qz1 Qz1a6f Qz2462 Qz48c Qz486 Qz1735 Qz1920 Qz46 Qze5 Qzd8a Qz324 Qzd57 Qz260 Qz17 Qz50 Qz1684 Qz5 Qz162 Qz1a2 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition recovery_change {F}(x y:state 64 F) child:Prop:=
globals y=globals x /\memaddrs y=memaddrs x /\be y=be x /\
forall a,outside_recovery child a ->memory y a=memory x a.

Lemma recovery_low {F}(x y:state 64 F)child:
frame_record child ->recovery_change x y child ->forall a,w2n a+8<=scratchStart ->memory y a=memory x a.
Proof.
intros(L & Roof & _)(_ & _ & _ & K) a Low;apply K;intros i I Eq.
change(w2n child+280<=2965299200)in Roof;change(scratchStart<=w2n child)in L.
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
Qed.
Lemma caught_before_restore {F}(s en z h:state 64 F)child err:
mapped s ->active_child s child ->state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->
err<>n2w 0 /\recovery_change s h child.
Proof.
intros M A Pre Run End.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Pre;exact M).
assert(Ae:active_child en child)by(change(active_child(state_frame en)child);rewrite Pre;exact A).
split;[exact(deposit_error_nonzero en z err(proj1 Me)Run)|].
destruct(caught_fee_frame en child z (ValWord err) Me Ae Run)as(G & D & B & W).
refine(conj(eq_trans(f_equal (@globals _ _)End)(eq_trans G(f_equal (@globals _ _)Pre)))
(conj(eq_trans(f_equal (@memaddrs _ _)End)(eq_trans D(f_equal (@memaddrs _ _)Pre)))
(conj(eq_trans(f_equal (@be _ _)End)(eq_trans B(f_equal (@be _ _)Pre)))_))).
intros a H;rewrite(f_equal (@memory _ _)End:memory h=memory z),<-(f_equal (@memory _ _)Pre:memory en=memory s).
apply W;intros i I;apply H;cbn in I|-*;tauto.
Qed.

Lemma handler_replay_path {F}(x u:state 64 F):
mapped x ->evaluate(failed_create_restore,x)=(None,u) ->
exists e w,state_frame e=state_frame x /\witer journal_guard journal_body e w /\state_frame u=state_frame w.
Proof.
intros M Body.
destruct(ordinary_call_exit _ _ _ _ _ Body Logic.I)as(vs & b & ls & rt & rv & z & _ & L & B & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L)as ->.
destruct(restore_exit _ _ _ B)as(w & W & _ & ->).
exists(set_locals ls(dec_clock x)),w;exact(conj eq_refl(conj W eq_refl)).
Qed.

Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Lemma recovery_state (x y:state 64 F) child:
mapped x ->frame_record child ->recovery_change x y child ->G x ->G y.
Proof.
intros M Fr R Gx;pose proof R as(G0 & D & B & W).
eapply beacon_heap_transfer;[exact M|exact D|exact B|intros;now rewrite G0|now rewrite G0|exact(recovery_low _ _ _ Fr R)|exact Gx].
Qed.
Lemma recovery_live (x y:state 64 F) child:
frame_record child ->recovery_change x y child ->G x ->Live x ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->Live y.
Proof.
intros Fr R Gx Lx Before After;pose proof R as(G0 & D & B & W).
destruct(proj1(proj1 Gx))as(hp & os & fs & ws & H & Al & Cap & _).
refine(floored_live_heap x y hp hp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)
Lx _ ltac:(now rewrite G0) ltac:(now rewrite G0) ltac:(now rewrite G0) Before After).
constructor;[exact H|unfold heap_ptr_at;now rewrite G0|exact Al|exact(conj(N.le_refl _)Cap)|now rewrite G0|now rewrite G0|exact D|exact B|].
intros a A;apply(recovery_low _ _ _ Fr R);change(w2n hp<=scratchStart)in Cap;lia.
Qed.

Theorem caught_deposit_replay(s en z h last t:state 64 F) child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
gas_cell t child 160<>panSem.Word(n2w 0) /\G t /\recovery_change s h child /\
exists u,mapped h /\mapped u /\G h /\G u /\epilogue_protected h u /\preserves_reservations h u bs tx msg fence first /\
replay_extension h u bs tx msg /\call_records h u tx msg /\recovery_change u t child.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(recovery_state s h child M Fr Fee Gs)as Gh.
pose proof(recovery_live s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).
destruct(handler_replay_path h u Mh Restore)as(e & w & E & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu & Pres) & High & Replay & Records & Pass).
pose proof(mapped_preserved _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:active_child u child)by(unfold active_child;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:has_word u(strlit "err")err)by(unfold has_word;rewrite(frame_slot_sound _ failed_create_restore eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }
split.
- unfold gas_cell in Flag|-*;rewrite(f_equal (@memory _ _)End:memory t=memory last);rewrite Flag;congruence.
- refine(conj(recovery_state u t child Mu Fr Change Gu)(conj Fee _)).
exists u;exact(conj Mh(conj Mu(conj Gh(conj Gu(conj High(conj Pres(conj Replay(conj Records Change)))))))).
Qed.
End Handler.
End Qz2464.

Module Qz2465.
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
Import Qz21e4 Qz2464 Qz2463 Qz1a68 Qz1a59 Qz1a6b Qz2307 Qzdb Qz46 Qze5 Qzdea Qzd6c Qz1a51 Qz5 Qz67b Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Definition recovery_safe {F}(x y:state 64 F) child:Prop:=
(forall a,scratchStart<=w2n a ->outside_recovery child a ->memory y a=memory x a) /\
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k).

Lemma recovery_resources {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:
frame_record child ->recovery_change s t child ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
preserves_reservations s t bs tx msg fence first /\call_records s t tx msg /\replay_extension s t bs tx msg.
Proof.
intros Fr Change Tables;pose proof Change as(G & D & B & _).
pose proof(recovery_low _ _ _ Fr Change)as W.
split;[intros owns R;exact(runtime_tables_heap_frame s t bs tx msg fence first owns R D B ltac:(intros;now rewrite G) W)|].
split;[exact(proj1(low_return_records tx msg s t(tables_room bs pl rows n bo arr tx log builder msg fence first s Tables)D B ltac:(now rewrite G) W))|].
destruct Tables as(hp & old & fresh & warm & L).
pose proof L as(H & _ & Max & O1 & O2 & O3 & O4 & O5 & _ & _ & _ & _ & _ & Group & _).
change(w2n hp<=scratchStart)in Max.
intros Reads;split.
- refine(beacon_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm L
ltac:(unfold heap_ptr_at;now rewrite G) (N.le_refl _) D B Reads _).
intros a A;apply W;destruct A as[C|[C|[C|(r & b & len & I & _ & Seg & C)]]];unfold contained_word in C;try lia.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End);lia.
- intros i I;unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma recovery_sandwich {F}(s h u t:state 64 F) child:
recovery_change s h child ->epilogue_protected h u ->recovery_change u t child ->recovery_safe s t child.
Proof.
intros(G & _ & _ & A)(H & K & _)(J & _ & _ & B);split.
- intros a High Out;rewrite(B a Out),(H a High);exact(A a Out).
- intros k I;rewrite J,(K k I),G;reflexivity.
Qed.
End Qz2465.

Module Qz2466.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import panLang.
Import Qzdb Qzd9 Qz3 Qz1 Qz1a6f Qz488 Qz48c Qz44f Qz3c Qz19d Qz7e Qz50 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem deposit_handler_frames {F} root(start s t:state 64 F) child message:
reached root start creation_finish_prefix s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
has_word s(strlit "msg")message ->gas_cell s child 160=panSem.Word(n2w 0) ->evaluate(creation_finish_prefix,s)=(None,t) ->
exists (x u:state 64 F),reached root start creation_deposit_handler x /\state_frame x=state_frame s /\has_word x(strlit "msg")message /\has_word x(strlit "child")child /\
evaluate(creation_deposit_handler,x)=(None,u) /\state_frame t=state_frame u.
Proof.
intros Site Kind Kid Message Flag Run;destruct failed_prefix_shape as(Sel & Snap & Err).
rewrite Sel in Run,Site.
assert(G:eval s create_dispatch_guard=Some(ValWord(n2w 1))) by(unfold create_dispatch_guard;cbn [eval];rewrite Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Site (branch_run _ _ _ s _ G)) as At.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite G in Run;change(evaluate(creation_select_snapshot,s)=(None,t)) in Run.
rewrite Snap in Run,At;destruct(normal_decl _ _ _ _ _ _ Run) as(snap & u & Read & B & ->).
set(x:=set_var(strlit "csnap")snap s) in *.
assert(Sh:One=shape_of snap).
{ rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite Read in Run;destruct(bool_decide _) eqn:SH;[exact(proj1(bool_decide_spec _) SH)|discriminate Run]. }
pose proof(reached_child _ _ _ _ _ _ At (dec_run _ _ _ _ s snap Read Sh)) as Choice.
fold x in Choice;rewrite Err in B,Choice.
set(g:=Cmp Equal(child_gas_load 160)(panLang.Const(n2w 0)):exp 64) in *.
rewrite evaluate_eqn in B;cbn [evaluate_body] in B.
assert(R:exists err,eval x(child_gas_load 160)=Some(ValWord err)).
{ unfold g in B;cbn [eval] in B;destruct(eval x(child_gas_load 160)) as[[[w]| | ]|];try discriminate B;eexists;reflexivity. }
destruct R as(err & R).
assert(Kx:has_word x(strlit "child")child) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kid).
pose proof(read_cell_word _ _ _ _ (Qz1.increment_eval x _ _ (n2w 160) Kx) R) as V.
change(gas_cell s child 160=panSem.Word err) in V;rewrite Flag in V;injection V as <-.
assert(Test:eval x g=Some(ValWord(n2w 1))) by(unfold g;cbn [eval];rewrite R;reflexivity).
assert(Mx:has_word x(strlit "msg")message)by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message).
rewrite Test in B;exists x,u;split;[exact(reached_child _ _ _ _ _ _ Choice (branch_run _ _ _ x _ Test))|repeat split;assumption || reflexivity].
Qed.
Theorem deposit_frames {F} root(start s t:state 64 F) child message:
reached root start creation_finish_prefix s ->code start=guest_table ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
has_word s(strlit "msg")message ->gas_cell s child 160=panSem.Word(n2w 0) ->evaluate(creation_finish_prefix,s)=(None,t) ->
exists (en z:state 64 F),reached root start(function_body guestFn_create_finish)en /\has_word en(strlit "child")child /\
has_word en(strlit "msg")message /\state_frame en=state_frame s /\
((exists ret,evaluate(function_body guestFn_create_finish,en)=(Some(panSem.Return ret),z) /\state_frame t=state_frame z) \/
(exists err (h last:state 64 F),evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) /\
reached root start create_exception_handler h /\has_word h(strlit "err")err /\state_frame h=state_frame z /\
evaluate(create_exception_handler,h)=(None,last) /\state_frame t=state_frame last)).
Proof.
intros At Code Kind Kid Message Flag Run;destruct(deposit_handler_frames root start s t child message At Kind Kid Message Flag Run) as(x & u & Site & Frame & Mx & Kx & Body & End).
assert(Cx:code x=guest_table) by exact(path_code _ _ Code _ _ Site).
rewrite create_handler_shape in Body,Site;destruct(normal_decl _ _ _ _ _ _ Body) as(zero & v & Z & Call & ->);injection Z as <-.
set(caller:=set_var(strlit "err")(ValWord(n2w 0))x) in *.
lazymatch type of Call with evaluate(?p,caller)=_=>assert(SiteCall:reached root start p caller) by(eapply reached_child;[exact Site|apply dec_run;reflexivity]) end.
assert(Kc:has_word caller(strlit "child")child) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kx).
rewrite evaluate_eqn in Call;cbn [evaluate_body extra.OPT_MMAP eval] in Call.
unfold has_word in Kc;try rewrite Kc in Call.
assert(Msg:FLOOKUP(locals caller)(strlit "msg")=Some(ValWord message))by(unfold caller;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mx).
rewrite Msg in Call;cbn [option.OPTION_BIND Basics.compose] in Call;try rewrite Kc in Call;cbn [option.OPTION_BIND Basics.compose] in Call.
assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(function_body guestFn_create_finish,One))) by(vm_compute;reflexivity).
assert(Cc:code caller=guest_table) by exact Cx;unfold lookup_code in Call;rewrite Cc,Fn in Call;destruct(_ && _)%bool eqn:Ok in Call;[|discriminate Call].
destruct(clock caller=?0) eqn:Tick in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(_,?st)]=>set(en:=st) in Call end.
assert(Entered:entry_call caller(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")](function_body guestFn_create_finish)(locals en)One).
{ exists[ValWord message;ValWord child];split;[cbn [extra.OPT_MMAP eval];rewrite Msg,Kc;reflexivity|split;[unfold lookup_code;rewrite Cc,Fn,Ok;reflexivity|apply N.eqb_neq;exact Tick]]. }
pose proof(reached_child _ _ _ _ _ _ SiteCall (called_run _ _ _ _ _ _ _ Entered)) as Visit.
destruct(evaluate(function_body guestFn_create_finish,en)) as[[r|]z] eqn:B in Call;[destruct r as[| | | |ret|tag exn|evt]|];try discriminate Call.
all:exists en,z;split;[exact Visit|split;[unfold en,has_word;cbn [set_locals locals];vm_compute;reflexivity|split;[unfold en,has_word;cbn [set_locals locals];vm_compute;reflexivity|split;[exact Frame|]]]].
- destruct(negb _) in Call;[discriminate Call|injection Call as <-];left;exists ret;split;[exact B|exact End].
- destruct(bool_decide(tag=strlit "EvmErr")) eqn:T in Call;[apply bool_decide_spec in T;subst tag|discriminate Call].
destruct(FLOOKUP _ _) as[sh|] eqn:Sh in Call;[|discriminate Call];destruct(_ && _)%bool eqn:Valid in Call;[|discriminate Call].
apply andb_true_iff in Valid as[S V];apply bool_decide_spec in S.
assert(W:exists err,exn=ValWord err).
{ unfold is_valid_value in V;change(lookup_kvar Local(strlit "err")caller) with (FLOOKUP(locals caller)(strlit "err")) in V.
assert(Zero:has_word caller(strlit "err")(n2w 0)) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Zero in V;apply bool_decide_spec in V;destruct exn as[[w]| | ];[exists w;reflexivity|discriminate V|discriminate V]. }
destruct W as[err ->];right;lazymatch type of Call with evaluate(_,?h)=_=>exists err,h,v end.
split;[exact B|split;[eapply reached_child;[exact SiteCall|eapply handler_run;[exact Entered|exact B|exact Sh|exact S|exact V]]|]].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[reflexivity|split;[exact Call|exact End]]].
Qed.
End Qz2466.

Module Qz2467.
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
Import Qz21e4 Qz2464 Qz21eb Qz2466 Qz1979 Qz1a55 Qz2465 Qz1a59 Qz1a6b Qzd62 Qzdb Qz3 Qz1 Qz44f Qz34d Qz46 Qze5 Qzd8a Qzd57 Qz17 Qz7e Qz50 Qzf0b Qz5 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.



Definition returned_deposit {F}(s en mid:state 64 F) child message:Prop:=
gas_cell en child 160=panSem.Word(n2w 0) /\
exists d done rv,reached finish_body s(function_body guestFn_create_finish)d /\
has_word d(strlit "child")child /\has_word d(strlit "msg")message /\state_frame d=state_frame en /\
evaluate(function_body guestFn_create_finish,d)=(Some(panSem.Return rv),done) /\state_frame mid=state_frame done.

Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Lemma recover_records (x y:state 64 F) child:
frame_record child ->recovery_change x y child ->G x ->
preserves_reservations x y bs tx msg fence first /\call_records x y tx msg /\replay_extension x y bs tx msg.
Proof.
intros Fr C Gx;exact(recovery_resources x y bs pl rows n bo arr tx log builder msg fence first child Fr C
(runtime_tables_with_packet x bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gx)))).
Qed.

Theorem deposit_outcome (s en mid:state 64 F)child message empty:
code s=guest_table ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s creation_finish_prefix en ->has_word en(strlit "kind")(n2w 2) ->
has_word en(strlit "child")child ->has_word en(strlit "msg")message ->
evaluate(creation_finish_prefix,en)=(None,mid) ->
returned_deposit s en mid child message \/
(G mid /\recovery_safe en mid child /\call_records en mid tx msg /\gas_cell mid child 160<>panSem.Word(n2w 0) /\
preserves_reservations en mid bs tx msg fence first /\replay_extension en mid bs tx msg).
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre.
destruct(classic(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(creation_failed_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)
as((Gm & Pres) & (High & Keys & _) & Replay & Records & Pass).
refine(conj Gm(conj (conj (fun a H _=>High a H) Keys)(conj Records(conj _(conj Pres Replay))))).
unfold gas_cell;rewrite High;[exact Fail|].
change(w2n heap_limit)with scratchStart;destruct Fr as(L & Top & _).
rewrite frame_slot_offset by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
destruct(deposit_frames _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;destruct(caught_deposit_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End)
as(NZ & Gm & Fee & u & _ & _ & Gh & Gu & High & Pres & Replay & Records & Tail).
destruct(recover_records en h child Fr Fee Ge)as(P1 & C1 & R1).
destruct(recover_records u mid child Fr Tail Gu)as(P2 & C2 & R2).
refine(conj Gm(conj(recovery_sandwich en h u mid child Fee High Tail)(conj _(conj NZ(conj _ _))))).
+ exact(call_records_trans en h mid tx msg C1(call_records_trans h u mid tx msg Records C2)).
+ exact(preserve_reservations_trans en h mid _ _ _ _ _ P1(preserve_reservations_trans h u mid _ _ _ _ _ Pres P2)).
+ exact(replay_trans en h mid _ _ _ R1(replay_trans h u mid _ _ _ Replay R2)).
Qed.
End Prefix.
End Qz2467.

Module Qz2468.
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
Import Qz2463 Qz2465 Qzf0a Qzdb Qz46 Qze5 Qz113c Qzedb Qz50 Qz843 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.




Lemma recovery_away child a:frame_record child ->
(w2n a<w2n child \/w2n child+280<=w2n a) ->outside_recovery child a.
Proof.
intros(_ & End & _) L i I E;apply(f_equal w2n)in E.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset in E by(cbn in I;lia);cbn in I;lia.
Qed.
Lemma recovery_from_frame {F}(s en mid:state 64 F)child:
state_frame en=state_frame s ->recovery_safe en mid child ->recovery_safe s mid child.
Proof.
intros Frame(H & K);split.
- intros a A I;rewrite(H a A I);exact(f_equal(fun z:state 64 F=>memory z a)Frame).
- intros k I;rewrite(K k I);exact(f_equal(fun z:state 64 F=>FLOOKUP(globals z)k)Frame).
Qed.

Section Cells.
Context {F:Type}(s t:state 64 F)(child p:word 64).
Hypothesis Safe:recovery_safe s t child.
Hypothesis Fr:frame_record p.
Hypothesis Pos:p=child \/w2n child+280<=w2n p.

Lemma recovery_slot i:List.In i [8;16;24;32;40;168;176;232] ->
memory t(p+n2w i)%w=memory s(p+n2w i)%w.
Proof.
intros I;destruct Fr as(L & H & _).
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(B:i<=232)by(cbn in I;lia).
apply(proj1 Safe);[rewrite frame_slot_offset by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq.
assert(C:j<=192)by(cbn in J;lia).
destruct Pos as[->|P];rewrite !frame_slot_offset in Eq by lia;[cbn in I,J;lia|lia].
Qed.
Lemma recovery_stack:placed_stack s p ->placed_stack t p.
Proof.
intros(base & sp & cap & fp & top & R);exists base,sp,cap,fp,top;unfold gas_cell in *.
rewrite(recovery_slot 8),(recovery_slot 16),(recovery_slot 232) by(cbn;tauto).
rewrite(proj2 Safe(strlit "scratch_ptr"))by(cbn;tauto);rewrite(proj2 Safe(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma recovery_buffer:placed_frame_buffer s p ->placed_frame_buffer t p.
Proof.
unfold placed_frame_buffer,load_table;intros R.
rewrite(recovery_slot 24),(recovery_slot 32),(recovery_slot 40) by(cbn;tauto).
rewrite(proj2 Safe(strlit "frame_mem_ptr"))by(cbn;tauto);exact R.
Qed.
Lemma recovery_links msg:
(forall i,i=152 \/i=160 ->gas_cell t msg i=gas_cell s msg i) ->
child_message_links s p msg ->child_message_links t p msg.
Proof.
intros Cells;unfold child_message_links,load_table;unfold gas_cell in Cells.
rewrite(recovery_slot 168),(recovery_slot 176)by(cbn;tauto);rewrite !Cells by auto;exact(fun H=>H).
Qed.
End Cells.
End Qz2468.

Module Qz2469.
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
Import Qz21e4 Qz245f Qz21eb Qz1924 Qz1979 Qz1a55 Qz245e Qz2014 Qz1a59 Qz1a6b Qz245d Qz245b Qz2304 Qz22f7 Qzd62 Qzdb Qz455 Qz1 Qz44f Qz34d Qz151 Qz46 Qzd57 Qz17 Qz47a Qz7e Qz50 Qz843 Qz5.
Import Qz2465 Qz2467 Qz2468 Qzd8a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context (head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Lemma entry_live (x ep s:S):
mapped x ->Live x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(epilogue_call,x)=(None,ep) ->state_frame s=state_frame ep ->Live s.
Proof.
intros M(prior & R & Bound) Before After Low Ord Run Frame.
refine(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ep s Frame _).
exists prior;split;[|exact Bound].
refine(registered_replay x ep bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior M ltac:(lia) Ord Low _ Before After Run R).
left;left;right;right;right;left;right;split;reflexivity.
Qed.

Definition normal_creation (s z:S) child rec parent prev message result:Prop:=
exists en mid,reached finish_body s creation_finish_prefix en /\state_frame en=state_frame s /\
has_word en(strlit "kind")(n2w 2) /\has_word en(strlit "child")child /\has_word en(strlit "msg")message /\
evaluate(creation_finish_prefix,en)=(None,mid) /\Live en /\G en /\
returned_deposit s en mid child message /\
(gas_cell mid rec 8=panSem.Word prev ->
exists u last,reached finish_body s finish_dispatch u /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\
FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord prev) /\
has_word u(strlit "child")child /\ has_word u(strlit "kind")(n2w 2) /\ has_word u(strlit "msg")message /\
state_frame u=state_frame(switch_parent mid parent prev) /\
evaluate(finish_dispatch,u)=(Some result,last) /\ state_frame last=state_frame z /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56)).

Definition creation_transition (s z:S) child rec parent prev message result:Prop:=
exists en mid,reached finish_body s creation_finish_prefix en /\state_frame en=state_frame s /\
has_word en(strlit "kind")(n2w 2) /\has_word en(strlit "child")child /\has_word en(strlit "msg")message /\
evaluate(creation_finish_prefix,en)=(None,mid) /\Live en /\G en /\
(~normal_creation s z child rec parent prev message result ->
G mid /\recovery_safe en mid child /\call_records en mid tx msg /\gas_cell mid child 160<>panSem.Word(n2w 0) /\
preserves_reservations en mid bs tx msg fence first /\replay_extension en mid bs tx msg /\
exists u last,reached finish_body s finish_dispatch u /\
has_word u(strlit "child")child /\ has_word u(strlit "kind")(n2w 2) /\ has_word u(strlit "msg")message /\
state_frame u=state_frame(switch_parent mid parent prev) /\
evaluate(finish_dispatch,u)=(Some result,last) /\ state_frame last=state_frame z /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\
saved_exit s u parent prev bs tx msg fence first).

Theorem failed_switch (before s z:S) child rec parent prev message result rest:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
evaluate(finish_body,s)=(Some result,z) ->
creation_transition s z child rec parent prev message result.
Proof.
intros M Gs Ls Fit Before After Low Ord (J & ev & r & p & pr & k & m & (_ & _ & (empty & Empty) & _) & _) (_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link) Flow Run.
destruct(creation_cut s z child rec parent prev message result (proj1 M) Flow Cur A Link Run)
as(en & mid & Path & Frame & K & Ch & Ms & Pre & Next).
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s en Frame Ls)as Le.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge _)))))))).
intro Fail.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
pose proof(f_equal (@memory _ _)Frame:memory en=memory s)as Mem.
assert(Ae:active_child en child)by(change(active_child(state_frame en)child);rewrite Frame;exact A).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty))by(rewrite(f_equal (@globals _ _)Frame:globals en=globals s);exact Empty).
destruct(deposit_outcome head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en mid child message empty (proj1 M) Me Ge Le Fit Before After Low Ord Fc Ae Ee Path K Ch Ms Pre)
as[Normal|(Gm & High & Records & Flag & Pres & Replay)].
{ exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))). }
refine(conj Gm(conj High(conj Records(conj Flag(conj Pres(conj Replay _)))))).
assert(Hi:forall a,scratchStart<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite <-Mem;exact(proj1 High a H(recovery_away child a Fc L)). }
destruct Fp as(Lp & Roof & _).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:gas_cell mid rec 8=panSem.Word prev).
{ rewrite <-(proj1(proj2 Link));unfold gas_cell;apply Hi;rewrite frame_slot_offset by lia;lia. }
destruct(Next R8)as(u & last & At & Ev & Rc & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer).
exists u,last;refine(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _))))))))).
assert(Mu0:memory u=memory mid)by exact(f_equal (@memory _ _) U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a ([(i & Small & ->)|HighA] & _);rewrite Mu0;apply Hi;try rewrite frame_slot_offset by lia;lia.
- refine(preserve_reservations_trans s en u _ _ _ _ _ (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _).
refine(preserve_reservations_trans en mid u _ _ _ _ _ Pres _).
exact(preserve_reservations_trans _ _ _ _ _ _ _ _ (proj1(switch_keeps_reservations mid parent prev bs tx msg fence first))
(preserve_reservations_frame _ _ _ _ _ _ _ U)).
- intros i I;unfold gas_cell;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
pose proof(joint_to_reads s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first J)as Reads.
exact(proj2(Replay(proj1(replay_frame s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold gas_cell;rewrite Mu0;apply Hi;rewrite frame_slot_offset by lia;lia.
Qed.
End Switch.
End Qz2469.

Module Qz246a.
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




Import Qz245d Qzdb Qz485 Qz2f5 Qz2a5 Qz1 Qz352 Qz151 Qz2be Qz2bc Qz46 Qze5 Qz2bf Qz2b8 Qzd8a Qz47d Qz17 Qz487 Qz47f Qz7e Qz1957 Qz1a51 Qz5 Qz47c Qz11f1 Qz2b7 Qz131.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (base:S)(bs tx msg fence first parent prev:word 64).
Context (Low:scratchStart<=w2n prev)(Gap:w2n prev+104<=w2n parent)(Limit:w2n msg+176<=scratchStart).
Let Good:=fun s=>saved_exit base s parent prev bs tx msg fence first.
Let keys:=strlit "ev"::strlit "cur_cont"::registered_handler_keys.

Lemma saved_low_step (s t:S):
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall p,w2n p+8<=scratchStart ->memory t p=memory s p) ->
(forall p,w2n prev<=w2n p ->w2n p<>w2n parent ->memory t p=memory s p) ->Good s ->Good t.
Proof.
intros D B K W High (A & C & Obs & Pres & Slots & Prev).
refine(conj _(conj _(conj _(conj _(conj _ _))))).
- unfold active_child;rewrite K by(now left);exact A.
- rewrite K by(right;now left);exact C.
- intros a H;refine(eq_trans (High a _ _) (Obs a H));destruct H as([(i & Small & ->)|Hi] & _);
try rewrite frame_slot_offset by(pose proof(w2n_lt parent);lia);lia.
- intros owns Rt;refine(runtime_tables_heap_frame s t _ _ _ _ _ _ (Pres owns Rt) D B _ W).
intros k I;apply K;right;right;exact I.
- intros i J;rewrite <-(Slots i J);unfold gas_cell;apply W.
pose proof(w2n_lt parent);rewrite frame_slot_offset by(cbn in J;lia);cbn in J;lia.
- intros i J;rewrite <-(Prev i J);unfold gas_cell;apply High;
rewrite frame_slot_offset by(pose proof(w2n_lt parent);lia);lia.
Qed.

Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma saved_copy(s t:S):
frame_record parent ->mapped s ->(w2n parent)+32<dimword 64 ->selected_output_range s scratchStart (w2n prev) ->
evaluate(cleanup_copy,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(selected_copy_frame s t scratchStart (w2n prev)(proj1 M) ltac:(lia) Range Run)as K.
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ Kk) s t _ (proj1 M) Run). }
eapply saved_low_step;[exact Dom|exact Be|exact Keys|intros;apply K;now left| |exact Gi].
intros p W _;apply K;now right.
Qed.
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.
Lemma saved_release(s t:S) r:
mapped s ->frame_record parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
evaluate(cleanup_release,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ Kk) s t _ (proj1 M) Run). }

eapply saved_low_step;[exact Dom|exact Be|exact Keys|intros;apply HK;lia| |exact Gi].
intros p _ H;apply HK;exact H.
Qed.
Lemma saved_before_release root(start s t:S) kind r:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart (w2n prev))) ->
evaluate(dispatch_before_release,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->selected_output_range u scratchStart (w2n prev))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms failed_message_arm u o (or_introl eq_refl)Arm Pick OK)|apply(Arms returned_message_arm u o (or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u (Some q) Pick Flow)).

- destruct(Transfer u None Pick (or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(saved_copy u t Fr
(mapped_preserved _ _ _ _ Pick M) End (Imp eq_refl) Run Gu).
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run).
Qed.


Theorem saved_message_dispatch root(start s t:S) kind r:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record parent ->active_child s parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart (w2n prev))) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>saved_before_release root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(saved_release u t _
Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.



End Dispatch.
End Qz246a.

Module Qz246b.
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




Import Qz245d Qz246a Qzdb Qzd9 Qz2f5 Qz1 Qz488 Qz352 Qz151 Qz2be Qze5 Qzd8a Qz47d Qz17 Qz47f Qz50 Qz5 Qz131.
Import Qz2217 Qz21e4 Qz2307 Qz230a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (base:S)(bs tx msg fence first parent prev:word 64).
Context (Low:scratchStart<=w2n prev)(Gap:w2n prev+104<=w2n parent)(Limit:w2n msg+176<=scratchStart).
Definition finish_kept (s:S):Prop:=saved_exit base s parent prev bs tx msg fence first /\
call_records base s tx msg /\ (forall p,destruct_watch parent p ->memory s p=memory base p).
Let Good:=fun s=>finish_kept s /\ record_room tx msg s.

Lemma finish_kept_frame (s t:S):
state_frame t=state_frame s ->finish_kept s ->finish_kept t.
Proof.
intros E (Saved & Rec & W).
refine(conj (saved_exit_frame base s t _ _ _ _ _ _ _ E Saved)
(conj (call_records_trans base s t _ _ Rec(call_records_frame s t _ _ E)) _)).
intros a H;rewrite(f_equal (@memory _ _) E:memory t=memory s);exact(W a H).
Qed.
Lemma good_frame(s t:S):state_frame t=state_frame s ->Good s ->Good t.
Proof.
intros E (K & hp & H & R).
split;[exact(finish_kept_frame s t E K)|exists hp;split;[|exact R]].
exact(eq_trans (f_equal (fun x=>FLOOKUP(globals x)(strlit "heap_ptr")) E) H).
Qed.

Lemma failed_creation_choice (s t:S) child empty o:
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160<>panSem.Word(n2w 0) ->
(forall x u,state_frame x=state_frame s ->has_word x(strlit "child")child ->
evaluate(failed_message_arm,x)=(o,u) ->Good u) ->
evaluate(dispatch_before_release,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s create_dispatch_guard=Some(ValWord(n2w 1))) by(unfold create_dispatch_guard;cbn [eval];rewrite Kind;reflexivity).
let other:=eval cbv delta [dispatch_before_release finish_dispatch] iota beta zeta in (match dispatch_before_release with If _ _ b=>b|_=>panLang.Skip end) in change(evaluate(If create_dispatch_guard create_dispatch other,s)=(o,t)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite G in Body.
change(evaluate(create_dispatch,s)=(o,t)) in Body;rewrite(proj1 create_choice_shape) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body.
change(eval s(Var Global(strlit "evm_empty"))) with (FLOOKUP(globals s)(strlit "evm_empty")) in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals (locals s |+ (strlit "empty", ValWord empty)) s) with x in Body.
destruct(evaluate(create_choice,x)) as[r v] eqn:Choice;injection Body as <- <-.
assert(Cx:has_word x(strlit "child")child) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0)):exp 64).

rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn [evaluate_body] in Choice;fold test in Choice.
assert(Read:exists err,eval x(child_gas_load 160)=Some(ValWord err)).
{ unfold test in Choice;cbn [eval] in Choice;destruct(eval x(child_gas_load 160)) as[[[w]| | ]|] eqn:R;try(eexists;reflexivity);injection Choice as <- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err & E).
pose proof(read_cell_word _ _ _ _ (Qz1.increment_eval x _ _ (n2w 160) Cx) E) as Cell.
assert(NZ:err<>n2w 0)by(intro Z;subst err;exact(Flag Cell)).
assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn [eval];rewrite E;cbn [ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity).
rewrite T in Choice.
eapply good_frame with (s:=v);[reflexivity|exact(Arm x v eq_refl Cx Choice)].
Qed.

Theorem saved_failed_creation (s t:S) child empty r:
mapped s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160<>panSem.Word(n2w 0) ->
frame_record parent ->active_child s parent ->
(forall x u o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
evaluate(failed_message_arm,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(dispatch_before_release,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(failed_creation_choice s u child empty o K Ch Empty Flag
(fun x z E C R=>Arms x z o E C R F) B F). }
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
destruct(Keep u None Prefix(or_introl eq_refl))as((X & C & W) & Room).
destruct(records_release base tx msg parent u t _ Mu Fr Ev Run (conj C(conj Room W)))as(Ct & Rt & Wt).
exact(conj(conj(saved_release base bs tx msg fence first parent prev Low Gap Limit u t _ Mu Fr Ev Run X)
(conj Ct Wt))Rt).
Qed.



End Dispatch.
End Qz246b.

Module Qz246c.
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
Import Qz21e4 Qz1924 Qz1a7d Qz1979 Qz2064 Qz2063 Qz1a55 Qz204f Qz2014 Qz22f6 Qz1a59 Qz1a6b Qz230d Qz245d Qz245b Qz2304 Qz1f42 Qz1a57 Qz1f55 Qzd62 Qzdb Qz454 Qz34d Qz25f Qz46 Qz1c5 Qz31c Qzd57 Qz1ad0 Qz17 Qz2ff Qz1911 Qz7e Qz50 Qzf0b Qz5 Qz4b.
Import Qz2cd Qz1b68 Qz1b67 Qz96c Qz96b.
Import Qz245e Qz2018 Qz20b8 Qzf0a.
Import Qz2469 Qz1a3 Qz2313.
Import Qz246b Qz2217 Qz21c8 Qz2218 Qzd8a.
Import Qz2e3.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64).

Definition return_bank (en:S) (parent prev:word 64):Prop:=
parent_push_fits en parent /\
forall base cap,gas_cell en parent 8=panSem.Word base ->gas_cell en parent 232=panSem.Word cap ->
w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base.

(* Both kinds of child can return or throw. The lost property must be
   visible before the catch, after dropping the completed child. *)
Definition saved_finish_gap (head:S) cell dir floor packet stop (s t:S):Prop:=
exists x ep en z result child rec parent prev kind message rest,
reached frame_iteration s frame_finish_select x /\state_frame x=state_frame s /\
evaluate(epilogue_call,x)=(None,ep) /\state_frame en=state_frame ep /\
reached child_arm ep Qz34d.finish_body en /\
evaluate(Qz34d.finish_body,en)=(Some result,z) /\
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) /\
return_parent s en child rec parent prev kind message rest /\
remaining_links en tx /\call_records z t tx msg /\
return_bank en parent prev /\
mapped en /\w2n pl+64<=w2n fence /\w2n bo+72<=w2n fence /\
reached frame_iteration s Qz34d.finish_body en /\
epilogue_protected s en /\call_records s en tx msg /\
preserves_reservations s en bs tx msg fence first /\
(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en /\
(kind=n2w 2 ->creation_transition head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en z child rec parent prev message result)) /\
parked_return_entry bs pl rows n bo arr tx log buf msg fence first en /\
~finish_kept en bs tx msg fence first parent prev z.

Theorem parked_pop_cases (start head pre t:S) cell dir floor packet stop:
mapped (dec_clock pre) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock pre) ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
remaining_links (dec_clock pre) tx ->
w2n msg+176<=scratchStart ->driver_stack_placed t ->
(forall rec p,parked_edge (dec_clock pre) rec p ->parent_ready (dec_clock pre) bs tx msg fence first p rec) ->
(forall child rec p prev tail,current_chain (dec_clock pre) child rec ((p,prev)::tail) ->
saved_return_fields (dec_clock pre) t p prev bs tx msg fence first ->
gas_cell t p 112=gas_cell (dec_clock pre) p 112 ->remaining_links t tx ->
(target_location (dec_clock pre) p msg bs ->located_target t msg bs) ->False) ->
record_pop (dec_clock pre) t tx msg bs ->saved_finish_gap head cell dir floor packet stop (dec_clock pre) t.
Proof.
intros Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Links Limit Placed Old Lost
(x & y & ep & en & z & Site & X & Done & Run & End & Time & Epi & Test & At & Arm & Same & Visit & Front & BackEnd & EndTarget & Exit).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock pre) x X Gp)as Gx.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre x X Lp)as Lx.
assert(Cut:clock x<=clock pre)by(pose proof(path_clock_bound _ _ _ _ Site)as P;change(clock x<=clock pre-1)in P;lia).
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi M)).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
assert(Flow:exists result,((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) /\
evaluate(Qz34d.finish_body,en)=(Some result,z)).
{ destruct Exit as[(v & R & _)|(e & R & _)];[exists(panSem.Return v)|exists(Exception(strlit "EvmErr")e)];split;try assumption;[left;now exists v|right;now exists e]. }
destruct Flow as(result & Ok & Eval).
pose proof(proj2 Front Links)as InLinks.
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
destruct(selected_parent start x ep en Bank Test Same Hentry)
as(child0 & rec0 & p0 & prev0 & k0 & msg0 & tail & AtParent).
pose proof(parent_at_head (dec_clock pre) x en _ _ _ _ _ _ _ X AtParent)as HeadParent.
exists x,ep,en,z,result,child0,rec0,p0,prev0,k0,msg0,tail.
refine(conj Site(conj X(conj Epi(conj Same(conj Visit(conj Eval(conj Ok(conj HeadParent
(conj InLinks(conj BackEnd _)))))))))).
pose proof HeadParent as(Chain & Link0 & _ & Fc & _ & _ & Above & Fp & Gap & Child & Cont & EnLink).
pose proof(proj1(proj2 Chain))as Cur0.
split.
{ pose proof(child_has_parked_bank start (dec_clock pre) child0 rec0 p0 prev0 tail
(proj1(proj1(proj1(separated_tick start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre Sep)))) Chain)as Bk.
destruct(proj1(suspended_bank_exact pre p0 prev0 tail)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))
as((base & sp & cap & B & _ & K & _ & _ & Side) & Room).
assert(Slot:forall i,i<=232 ->gas_cell en p0 i=gas_cell pre p0 i).
{ intros i Small;unfold gas_cell;rewrite(proj1 Hentry).
- now rewrite(f_equal (@memory _ _) X:memory x=memory pre).
- destruct Fp as(LowP & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- unfold parent_push_fits,cell_nat;rewrite !Slot by lia;exact Room.
- intros a c Ab Ac.
rewrite Slot,B in Ab by lia;injection Ab as <-.
rewrite Slot,K in Ac by lia;injection Ac as <-;exact Side. }
refine(conj Men(conj Pl(conj Bo _))).
split;[exact(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))|].
split;[exact(epilogue_trans (dec_clock pre) x en (epilogue_frame _ _ X) Hentry)|].
split;[exact Front|].
split.
{ exact(preserve_reservations_trans _ x _ _ _ _ _ _ (preserve_reservations_frame _ _ _ _ _ _ _ X)
(preserve_reservations_trans x ep en _ _ _ _ _ Pres(preserve_reservations_frame _ _ _ _ _ _ _ Same))). }
enough(Entry:parked_return_entry bs pl rows n bo arr tx log buf msg fence first en).
{ split.
- split;[exact Gen|].
intro Eq;subst k0.
refine(failed_switch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
(dec_clock pre) en z child0 rec0 p0 prev0 msg0 result tail Men Gen _ Fit Before After Low Addr Entry HeadParent Ok Eval).
exact(entry_live head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep en M Lx Before After Low Addr Epi Same).
- split;[exact Entry|]. {
intros ((Active & Cur & Obs & Keep & Slots & Extra) & Records & Watch).
assert(Target:target_location (dec_clock pre) p0 msg bs ->located_target z msg bs).
{ intros Loc ev Act;unfold active_child in Act,Active;rewrite Active in Act;injection Act as <-.
destruct(restored_target (dec_clock pre) x en p0 tx msg bs X Fp Hentry Front Loc)
as(pm & addr & Slot & Field & Key & Place).
exists pm,addr;split.
- unfold gas_cell;rewrite(Watch (p0+n2w 112)%w (or_introl eq_refl));exact Slot.
- split;[|exact(conj Key Place)].
destruct Place as[->|Top];[rewrite(proj1 Records);exact Field|].
unfold gas_cell;rewrite(Watch (pm+n2w 32)%w (or_intror Top));exact Field. }
enough(Post:saved_return_fields (dec_clock pre) t p0 prev0 bs tx msg fence first /\
gas_cell t p0 112=gas_cell z p0 112).
{ destruct Post as(Fields & Slot).
refine(Lost child0 rec0 p0 prev0 tail Chain Fields _ (proj2 BackEnd(proj2 Records InLinks))
(fun L=>EndTarget(Target L))).
refine(eq_trans Slot(eq_trans (Watch _ (or_introl eq_refl)) _)).
unfold gas_cell;apply(proj1(epilogue_trans (dec_clock pre) x en (epilogue_frame _ _ X) Hentry)).
destruct Fc as(Lc & _);destruct Fp as(_ & Roof & _).
change(w2n heap_limit)with scratchStart;change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(saved_exit_suffix (dec_clock pre) z t p0 prev0 bs tx msg fence first Limit
(mapped_preserved _ _ _ _ Eval Men) Placed _ _).
- destruct Exit as[(rv & _ & SameZ)|(ex & _ & h & u & Eq & Catch & U)].
+ left;exact(eq_trans End SameZ).
+ right;exists h,u;exact(conj Eq(conj Catch(eq_trans End U))).
- pose proof(epilogue_trans (dec_clock pre) x en (epilogue_frame _ _ X) Hentry)as(HighAll & _).
pose proof(joint_to_reads x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) x X Joint))as Rx.
pose proof(proj2(replay_trans x ep en bs tx msg Replay(replay_frame ep en bs tx msg Same) Rx))as Warm.
refine(conj Active(conj Cur(conj _(conj _(conj _ _))))).
+ intros a H;rewrite(Obs a H);apply HighAll.
destruct Fc as(Lc & _);change(w2n heap_limit)with scratchStart.
destruct H as([(i & Small & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt p0);lia)|];lia.
+ refine(preserve_reservations_trans _ en _ _ _ _ _ _ _ Keep).
exact(preserve_reservations_trans _ x _ _ _ _ _ _ (preserve_reservations_frame _ _ _ _ _ _ _ X)
(preserve_reservations_trans x ep en _ _ _ _ _ Pres(preserve_reservations_frame _ _ _ _ _ _ _ Same))).
+ intros i I;rewrite Slots by exact I;destruct I as[<-|I];[exact(proj1 Front)|].
rewrite Warm by(cbn in I;lia);unfold gas_cell;now rewrite(f_equal (@memory _ _) X:memory x=memory(dec_clock pre)).
+ intros i I;rewrite Extra by exact I;unfold gas_cell;apply HighAll.
destruct Fc as(Lc & _);change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(pose proof(w2n_lt p0);lia);lia. } }
pose proof(Old rec0 p0(ex_intro _ child0(ex_intro _ rec0(ex_intro _ ((p0,prev0)::tail)
(conj Chain(or_introl eq_refl))))))as Ready.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
assert(Saved:parked_return_fields bs pl rows n bo arr tx log buf msg fence first x).
{ split;[exact(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) x X Joint)|].
intros child rec parent prev kind message rest Current Link.
pose proof(proj1(proj2 Current))as Rc.
pose proof(f_equal (@memory _ _)X:memory x=memory(dec_clock pre))as Mem.
rewrite(f_equal (@globals _ _)X:globals x=globals(dec_clock pre)),Cur0 in Rc;injection Rc as <-.
pose proof(proj1 Link)as P;rewrite Mem,(proj1 Link0)in P;injection P as <-.
destruct Ready as(L & O & R).
split;[exact(child_message_links_frame _ _ _ _ Mem L)|split;[now rewrite Mem|]].
split;[exact(reserved_log_transfer _ _ _ _ _ _ _ _ X R)|].
intros b len Seg;left;exact(packet_journal x p0 bs pl rows n bo arr tx log address (BuilderKeyBuffer buf)
msg fence first (w2n packet+96) b len (All child rec0 _ Current p0 prev(or_introl eq_refl))(or_introl Seg)). }
pose proof(replay_trans x ep en bs tx msg Replay(replay_frame ep en bs tx msg Same))as Ext.
pose proof(runtime_tables_with_packet en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(preserve_reservations_trans x ep en bs tx msg fence first Pres(preserve_reservations_frame ep en bs tx msg fence first Same))as Reservations.
pose proof(undo_words_frame x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:packet_seed bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(group_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) owns b len Lx RT O S). }
exact(parked_return bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen))) ReservedWords (pass_end x ep en log Same Pass) Seed Saved).
Qed.
Theorem saved_pop_cases (start head pre t:S) cell dir floor packet stop:
mapped (dec_clock pre) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock pre) ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
remaining_links (dec_clock pre) tx ->
w2n msg+176<=scratchStart ->driver_stack_placed t ->
creation_links (dec_clock pre) ->saved_callers bs tx msg fence first (dec_clock pre) ->
(saved_callers bs tx msg fence first(dec_clock t) ->remaining_links t tx ->located_target t msg bs ->creation_links (dec_clock t) ->False) ->
record_pop (dec_clock pre) t tx msg bs ->saved_finish_gap head cell dir floor packet stop (dec_clock pre) t.
Proof.
intros Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Links Limit Placed Matched Old Lost Pop.
refine(parked_pop_cases start head pre t cell dir floor packet stop Mp Gp Lp Fit Before After Low Addr Pl Bo
Sep Buffer Joint Links Limit Placed (fun rec p E=>proj1(Old rec p E)) _ Pop).
intros child rec p prev tail Chain Fields Slot Marks Target.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre Sep)as Tick.
refine(Lost (saved_frame bs tx msg fence first t(dec_clock t)eq_refl
(saved_return start (dec_clock pre) t child rec p prev tail bs tx msg fence first
(proj1(proj1 Tick)) Chain Fields Old)) Marks (Target _) _).
- exact(proj2(Old rec p(ex_intro _ child(ex_intro _ rec(ex_intro _ ((p,prev)::tail)
(conj Chain(or_introl eq_refl))))))).
- destruct Fields as((Act & Rc & _) & Observe & _).
exact(creation_return start (dec_clock pre) (dec_clock t) child rec p prev tail
(selected_buffer start pre (dec_clock pre) eq_refl ltac:(change(clock pre-1<=clock pre);lia) Buffer)
Chain Act Rc Observe Slot Matched).
Qed.
End Pop.
End Qz246c.

Module Qz246d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c55 Qz21e4 Qz2313 Qz2063 Qz22d9 Qz22da Qz2430 Qz242f Qz242d Qz1a59 Qz2310 Qz230e Qzd62 Qzdb Qz13cd Qz1403 Qz13d6 Qz1bf Qz46 Qzd8a Qz17 Qz13a3 Qz1911 Qz1bec Qzd6c Qz5 Qz2db Qz162 Qz1b08.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma readable_bank_dispatch (start s t:S) bs pl rows n bo arr tx log buf address msg fence first lo (op:word 8):
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
runtime_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
extended_bank_byte(w2n op)=true ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros M (((B & X) & _) & (P & Rt & Prefix & _) & _) Tables Cb Fetch Call (Loc & Marks & Saved & Creation).
destruct B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
pose proof Rt as(h & _ & _ & _ & H & A & Max & _ & _ & _ & Msg & Bound & _).
destruct(extended_bank_byte_frame s t ev rec h (w2n op) Cb Fetch M Fr Low Gap H Max Live Call)as(Next & Keep).
pose proof(proj1 Next)as(Et & Ct & _).
pose proof(proj2(xinv_extended_bank_byteLog s s t root stack ev rec tail l h(w2n op) Cb Fetch M Nest H Max
(conj Xs(logFields_refl s ev))Call))as(Ptr & Upper & _).
destruct(priced_dispatch_footprint s t ev rec h op (or_introl(bank_priced op Cb)) Fetch M Fr Low Gap (proj1 Live) H Max Call)
as(_ & Keys & Old).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Be & _).
assert(Pass:preserves_reservations s t bs tx msg fence first).
{ intros owns R.
apply(arith_runtime s t bs tx msg fence first owns P(w2n bs)R Rt Prefix (N.le_refl _));
[apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact Be|].
intros hp Hp a _ Small;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-;exact(Old a Small). }
assert(W:forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i).
{ intros i I;unfold gas_cell;apply Old;assert(i<=160)by(cbn in I;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
pose proof(transport_spill_links s t ev rec _ _ Spill (proj1(nested_link_cells _ _ _ _ _ Nest)) Keep)as Sp.
refine(conj _(conj (proj2(call_records_heap s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first h
Tables (Pass _ Tables) H D Be (fun a _=>Old a)) Marks)(conj _
(creation_observed s t ev rec tail root stack Spill Nest Et Ct Keep Ptr (Creation ev rec tail(conj Ev(conj Cur Spill))))))).
- intros e Active;unfold active_child in Active;rewrite Et in Active;injection Active as <-.
refine(readable_target_regions bs tx msg fence first s t ev _ (conj(W 32(or_introl eq_refl)) Upper) Ptr (Loc ev Ev)).
intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- refine(readable_dispatch bs tx msg fence first s t ev rec tail root stack (conj Ev(conj Cur Spill))
(conj Et(conj Ct Sp))Nest Full Upper Pass W _ Saved).
intros p Edge Out.
destruct(saved_position root stack ev rec tail rec p Nest Edge)as(prev & I & Fit & _).
destruct(nested_records_above _ _ _ _ _ Nest p prev I)as(Above & Fp).
exact(proj2(proj2(saved_bank_dispatch s t ev rec p h (w2n op) Cb Fetch M Fr Fp Low Gap ltac:(lia) H Max
(conj(proj1 Live)(conj(proj1(proj2 Live)) Out)) Call))).
Qed.
End Qz246d.

Module Qz246e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21e4 Qz1d6d Qz2063 Qz2430 Qz1a59 Qz2312 Qzd62 Qzdb Qz1403 Qz13d6 Qz1bf Qz46 Qzd8a Qz17 Qz13a3 Qz90 Qz1911 Qz13e8 Qzd6c Qz1a51 Qz5 Qz1fcd Qz190e Qz64.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.

Lemma readable_short_dispatch (start s t:S) bs pl rows n bo arr tx log buf address msg fence first lo (op:word 8):
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
runtime_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(early_dispatch_exit s op \/short_stack_at s op) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros M (((B & X) & _) & (P & Rt & Prefix & _) & _) Tables Short Fetch Run Saved.
destruct B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
assert(Bank:bank_words s t ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(early_bank s t ev rec op E Fetch M Fr Gap Live Run).
- unfold active_child in Active;rewrite Ev in Active;injection Active as <-.
exact(short_operand_dispatch_bank s t ev rec op M Fr Gap Live Test Fetch Run). }
assert(Foot:(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
{ destruct Short as[E|S0].
- exact(proj2(early_exit_frame_catalog s t ev rec op E Fetch M Fr Low Gap(proj1 Live)Run)).
- exact(proj2(short_stack_frame_catalog s t ev rec op S0 Fetch M Fr Low Gap(proj1 Live)Run)). }
destruct Foot as(Keys & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Pass:preserves_reservations s t bs tx msg fence first)
by(intros owns R;exact(runtime_tables_heap_frame s t bs tx msg fence first owns R D Byte Keys W)).
refine(readable_local s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest Full (proj1(proj1 Bank)) (proj2 Bank) Pass _ _ _ _ Saved).
- destruct Rt as(h & _ & _ & _ & _ & _ & Max & _ & _ & _ & Msg & Bound & _).
change(w2n h<=scratchStart)in Max.
intros i I;unfold gas_cell;apply W;assert(i<=160)by(cbn in I;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- intros i I;destruct(short_saved_words ev rec i Fr Gap I)as(A & B).
exact(proj2(short_keeps_headers s t ev rec op Short Fetch M Fr Gap(proj1 Live)Run) _ A B).
- unfold gas_cell;apply(proj2(short_keeps_headers s t ev rec op Short Fetch M Fr Gap(proj1 Live)Run)).
+ split.
* intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia.
* pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split.
* intros i I E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
* intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- pose proof Tables as(hp & _ & _ & _ & H & _ & Limit & _);change(w2n hp<=scratchStart)in Limit.
apply(proj2(call_records_heap s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp
Tables (Pass _ Tables) H D Byte (fun a _ Bnd=>W a(N.le_trans _ _ _ Bnd Limit)))).
Qed.
End Qz246e.

Module Qz246f.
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
Import Qz2395 Qz1c11 Qz1c0c Qzdb Qz1c12 Qz2da Qz436 Qz1bf Qz46 Qze5 Qz113c Qz45b Qz1bed Qz1c97 Qz1c13 Qz1c96 Qz45f Qz1bcb Qz17 Qz1bd2 Qz1c72 Qz1bf4 Qz1bff Qz1c08 Qzfbe Qz90 Qz1c0b Qz2ff Qz7e Qz51 Qz1a3 Qz5 Qz1d Qz1c09 Qz1bc6 Qz5f Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.


Lemma saved_cell_charge {F}(x u:state 64 F) ev rec a v args p ls rt o:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
cellP x ev rec a v ->placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->finish_or_error o ->cellP u ev rec a v.
Proof.
intros Mx Fr Gap Cls Ra N32 N40(W & Ba & Old)Bx Ax En Ru Fl.
destruct(charge_facts x u ev rec args p ls rt o Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(memory_charge_invocation x x u ev rec args p ls rt o Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
assert(N64:a<>(ev+n2w 64)%w)by(intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_ & Hi & _);lia).
assert(N184:a<>(ev+n2w 184)%w)by(intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_ & Hi & _);lia).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
- intros b0 c0 B0 C0;rewrite(charge_slot x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(charge_slot x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
- rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
Qed.
Lemma saved_byte_cell_run {F}(e y:state 64 F) ev rec a v cur gas o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP e ev rec a v ->evaluate(ms_body,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Run Flow.
refine(byte_store_rule e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(saved_slot_writer root e ev rec a v M Fr Gap Cls site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(saved_cell_charge x u ev rec a v args p ls rt o' Mx Fr Gap Cls Ra N32 N40 Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(cell_buffer_write x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Theorem saved_byte_store_dispatch_cell {F}(s t:state 64 F) ev rec a cur gas:
eval s frame_opcode_fetch=Some(ValWord(n2w 83)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
saved_slot ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena L G G2 Al Roof Live Call.
apply(nullary_cell_run s t ev rec(n2w 83)_ _ a(memory_store_route false)(memory_store_code false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(saved_byte_cell_run(set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 83))))y ev rec a(memory s a)cur gas o M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
Lemma saved_wide_cell_run {F}(e y:state 64 F) ev rec a v cur gas o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP e ev rec a v ->evaluate(wide_body,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Run Flow.
refine(wide_store_rule e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(saved_slot_writer root e ev rec a v M Fr Gap Cls site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(saved_cell_charge x u ev rec a v args p ls rt o' Mx Fr Gap Cls Ra N32 N40 Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(cell_buffer_write x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Theorem saved_wide_store_dispatch_cell {F}(s t:state 64 F) ev rec a cur gas:
eval s frame_opcode_fetch=Some(ValWord(n2w 82)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
saved_slot ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena L G G2 Al Roof Live Call.
apply(nullary_cell_run s t ev rec(n2w 82)_ _ a(memory_store_route true)(memory_store_code true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(saved_wide_cell_run(set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 82))))y ev rec a(memory s a)cur gas o M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
Lemma saved_rdc_cell_run {F}(start e y:state 64 F) ev rec a v cur gas o:
panSem.code start=guest_table ->reached Qz1d.entry_call start rdc_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->cellP e ev rec a v ->
evaluate(rdc_body,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(copy_body_rule start e y rdc_body rdc_mark ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(saved_slot_writer _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W & Ba & Old)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
apply(saved_slot_apart z ev rec a v Cls);split;[exact Sz|rewrite(Hz a Ra N32 N40);exact Old].
- intros q Mark x r z At Bx Body Fl;exact(rdc_writer e ev cur gas M Fr(proj1(proj1(proj1 Live))) Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(cell_buffer_write x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Theorem saved_rdc_dispatch_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec a cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 62)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer s ev ->guest_arenas s ->cellP s ev rec a(memory s a) ->gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(nullary_cell_in input ctxt s0 k s t ev rec(n2w 62)(strlit "op_returndatacopy") rdc_body a D rdc_nullary rdc_lookup);
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(saved_rdc_cell_run start _ y ev rec a(memory s a)cur gas o Cs Inside M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.
Lemma saved_reader_cell_run {F}(start e y:state 64 F) ev rec a v cur gas bs o:
panSem.code start=guest_table ->reached Qz1d.entry_call start reader_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->cellP e ev rec a v ->
evaluate(reader_body,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(copy_call_rule start e y reader_body(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(saved_slot_writer _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W & Ba & Old)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
apply(saved_slot_apart z ev rec a v Cls);split;[exact Sz|rewrite(Hz a Ra N32 N40);exact Old].
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(reader_call_footprint e ev cur gas bs M Fr(proj1(proj1(proj1 Live))) Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(cell_buffer_write x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Theorem saved_copy_dispatch_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool) ev rec a cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(copy_code data)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(cell_from_action s t ev rec _ a Fetch M Fr Gap Hand);[|exact Call].
intros z r Step Flow.
apply(copy_dispatcher_action s t data _ z r M Fetch Call(fun x y E=>cellP_data x y ev rec a(memory s a)(f_equal(@memory_globals _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:launch_flow o)by(destruct o;exact Good ||contradiction).
exact(saved_reader_cell_run start e y ev rec a(memory s a)cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Cls Ra N32 N40 Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(cellP_data s e ev rec a(memory s a)MG Live)Body Fl).
Qed.
Lemma saved_mcopy_cell_run {F}(start e y:state 64 F) ev rec a v cur gas o:
panSem.code start=guest_table ->reached Qz1d.entry_call start mcopy_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
cellP e ev rec a v ->evaluate(mcopy_body,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Rlo Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Arena as(hp0 & fp0 & sp0 & (Ptr & _ & _) & (_ & High & _)).
pose proof Fr as(Pf0 & Roof0 & _);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(mcopy_body_rule start e y ev rec hp0 cur gas _ o Cs Root M Fr Gap Rlo(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Lc Gc Gc2 Alc Rfc Ptr High Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(saved_slot_writer _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W & Ba & Old)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
apply(saved_slot_apart z ev rec a v Cls);split;[exact Sz|rewrite(Hz a Ra N32 N40);exact Old].
- intros x z Gz Keep Sx Sz(W & Ba & Old).
assert(Fk:forall q,q<=232 ->gas_cell z ev q=gas_cell x ev q)by(intros q Q;unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Ba b0 c0 B0 C0)|rewrite Keep by(right;exact Ra);exact Old]].
Qed.
Theorem saved_mcopy_dispatch_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec a cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 94)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->saved_slot ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer s ev ->guest_arenas s ->cellP s ev rec a(memory s a) ->gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Rlo Cls Hand Ra N32 N40 Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(nullary_cell_in input ctxt s0 k s t ev rec(n2w 94)(strlit "op_mcopy") mcopy_body a D mcopy_nullary mcopy_lookup);
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(saved_mcopy_cell_run start _ y ev rec a(memory s a)cur gas o Cs Inside M Fr Gap Rlo Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.
Lemma saved_keccak_cell_run {F}(start e y:state 64 F) ev rec a v o:
panSem.code start=guest_table ->reached Qz1d.entry_call start keccak_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->keccak_ready e ->
cellP e ev rec a v ->evaluate(keccak_body,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Rlo Cls Ra N32 N40 Buf Arena((Ste & Pde & As & Ap & Sp & Pf) & Fl) Live Run Flow.
pose proof Arena as(hp0 & fp0 & sp0 & (Ptr & _ & _) & (_ & High & _)).
assert(Hlim:w2n hp0<=w2n heap_limit)by(change(w2n heap_limit)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
pose proof Fr as(Pf0 & Roof0 & _);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(keccak_body_rule start e y ev rec hp0 sponge_state_address sponge_pad_address _ o Cs Root M Fr Gap Rlo(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(saved_slot_writer _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W & Ba & Old)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
apply(saved_slot_apart z ev rec a v Cls);split;[exact Sz|rewrite(Hz a Ra N32 N40);exact Old].
- intros x z L32 Gz Keep Sx Sz(W & Ba & Old).
assert(HLv:w2n heap_limit=2952790016)by reflexivity.
change scratchStart with 2952790016 in Pf0,Rlo.
assert(Fk:forall q,q<=232 ->gas_cell z ev q=gas_cell x ev q)by(intros q Q;unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Ba b0 c0 B0 C0)|rewrite Keep by(right;lia);exact Old]].
Qed.
Theorem saved_keccak_dispatch_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 32)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->saved_slot ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer s ev ->guest_arenas s ->cellP s ev rec a(memory s a) ->keccak_ready s ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Rlo Cls Hand Ra N32 N40 Buf Arena Live Rdy Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(nullary_cell_in input ctxt s0 k s t ev rec(n2w 32)(strlit "op_keccak") keccak_body a D keccak_nullary keccak_lookup);
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(saved_keccak_cell_run start _ y ev rec a(memory s a)o Cs Inside M Fr Gap Rlo Cls Ra N32 N40 Buf Arena Rdy Live Body Flow).
Qed.
End Qz246f.

Module Qz2470.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20c9 Qz2395 Qz246f Qz1c12 Qz2da Qz1403 Qz13ce Qz1bf Qze5 Qz113c Qz1bed Qz1c97 Qz1c96 Qz17 Qz1c72 Qz1c08 Qz90 Qz1bbf Qz7e Qz5 Qz1d Qz1414 Qz5f.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.

Import ListNotations.

Lemma saved_range_cells input ctxt s0 k (s t:state 64 HostMemory.HostMemory) v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) frame_dispatch_call s ->read_memory_code s v ->
~(v=81 \/exists rev,v=output_byte rev) ->Qz1c96.keccak_ready s ->
mapped s ->guest_arenas s ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec /\
forall x,saved_slot ev rec x ->handler_outside ev rec x ->w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
cellP s ev rec x(memory s x) ->memory t x=memory s x.
Proof.
intros Decl Site Kind Other Kready M A X Buf Fetch Fr Lo Gap Call.
pose proof(proj1 X)as St;pose proof(proj1 St)as E.
split.
{ destruct Kind as[->|[(Copy & Ready)|[Eq|[Rev|(Store & Check)]]]].
- exact(keccak_dispatch_bank input ctxt s0 k s t ev rec Decl Site Fetch M Fr Gap Lo X Buf A Kready Call).
- destruct(copy_cells s ev Buf A(Ready ev E))as(Lc & Gc & GM & Al & Roof).
destruct Copy as[->|[->|[->| ->]]].
+ exact(copy_dispatch_bank input ctxt s0 k s t true ev rec _ _ Decl Site Fetch M Fr Gap X Buf A Lc Gc GM Al Roof Call).
+ exact(copy_dispatch_bank input ctxt s0 k s t false ev rec _ _ Decl Site Fetch M Fr Gap X Buf A Lc Gc GM Al Roof Call).
+ exact(rdc_dispatch_bank input ctxt s0 k s t ev rec _ _ Decl Site Fetch M Fr Gap X Buf A Lc Gc GM Al Roof Call).
+ exact(mcopy_dispatch_bank input ctxt s0 k s t ev rec _ _ Decl Site Fetch M Fr Gap Lo X Buf A Lc Gc GM Al Roof Call).
- exfalso;apply Other;now left.
- exfalso;apply Other;now right.
- destruct(checked_store_fields s ev rec Fr St Buf(Check ev E))as(cur & gas & Lc & Gc & GM & Al & Roof).
destruct Store as[->| ->].
+ exact(proj1(store_op_dispatch_bank true s t ev rec cur gas Fetch M Fr Gap X Buf A Lc Gc GM Al Roof Call)).
+ exact(proj1(mstore8_dispatch_bank s t ev rec cur gas Fetch M Fr Gap X Buf A Lc Gc GM Al Roof Call)). }
intros x Cls Out Rx N32 N40 Cp.
destruct Kind as[->|Kind].
- exact(saved_keccak_dispatch_cell input ctxt s0 k s t ev rec _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Kready Call).
- destruct Kind as[(Copy & Ready)|Kind].
+ destruct(copy_cells s ev Buf A(Ready ev E))as(Lc & Gc & GM & Al & Roof).
destruct Copy as[->|[->|[->| ->]]].
* exact(saved_copy_dispatch_cell input ctxt s0 k s t true ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
* exact(saved_copy_dispatch_cell input ctxt s0 k s t false ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
* exact(saved_rdc_dispatch_cell input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
* exact(saved_mcopy_dispatch_cell input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
+ destruct Kind as[Eq|[Rev|(Store & Check)]].
* exfalso;apply Other;now left.
* exfalso;apply Other;now right.
* destruct(checked_store_fields s ev rec Fr St Buf(Check ev E))as(cur & gas & Lc & Gc & GM & Al & Roof).
destruct Store as[->| ->].
-- exact(saved_wide_store_dispatch_cell s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
-- exact(saved_byte_store_dispatch_cell s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
Qed.
End Qz2470.

Module Qz2471.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c55 Qz21e4 Qz22e2 Qz20c9 Qz2063 Qz2430 Qz1a59 Qz2395 Qz2470 Qz2312 Qz1f55 Qzd62 Qzdb Qz437 Qz1403 Qz13d6 Qz436 Qz1bf Qz46 Qzd8a Qz22 Qz2069 Qz17 Qz1bfd Qz13a3 Qz90 Qz1c0b Qz1bbf Qz7e Qzd6c Qz5 Qz1d Qz162 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.

Lemma readable_memory_dispatch input ctxt s0 k (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached Qz1d.entry_call start frame_dispatch_call s ->
runtime_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
banked_buffer_head start s ->guest_arenas s ->w2n sponge_frontier<=w2n bs ->
read_memory_code s (w2n op) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros D start M (((B & X) & _) & (P & Rt & Prefix & _) & _) Site Tables BufHead Arena Sponge Test Fetch Run Saved.
destruct B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
destruct BufHead as(e & r & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Max & BT & TF & FM & MF & FH & Bs & _).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(keccak_ready_at_dispatch start s M0 (declaration_base guestAst _ s0 D) Site)as KR.
destruct(memory_read_interval input ctxt s0 k s t (w2n op) ev rec hp D Site Test KR M Arena Live Buf Fetch Fr Low Gap Hp Max Run)
as(_ & Keys & Keep).
pose proof(proj2(proj2(memory_call_fields input ctxt s0 k s t ev rec op bs hp D Site Test Fetch Hp Max Sponge M Arena Buf Fr Gap Live Run)) _ (or_introl eq_refl))as Ptr.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Pass:preserves_reservations s t bs tx msg fence first).
{ intros owns R.
apply(arith_runtime s t bs tx msg fence first owns P(w2n bs)R Rt Prefix (N.le_refl _));
[apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h H a Bound A;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;apply Keep;lia. }
assert(Bank:bank_words s t ev rec /\forall i,i=72 \/i=80 ->gas_cell t rec i=gas_cell s rec i).
{ split.
- destruct(classic(w2n op=81 \/exists rev,w2n op=output_byte rev))as[[Hit|(rev & Hit)]|Other].
+ rewrite Hit in Fetch;exact(mload_dispatch_bank s t ev rec Fetch M Fr Gap Live Buf Arena Run).
+ rewrite Hit in Fetch;exact(output_dispatch_bank input ctxt s0 k s t rev ev rec D Site Fetch M Fr Gap Live Buf Arena Run).
+ exact(proj1(saved_range_cells input ctxt s0 k s t (w2n op) ev rec D Site Test Other KR M Arena Live Buf Fetch Fr Low Gap Run)).
- intros i I;destruct(short_saved_words ev rec i Fr Gap I)as(A & Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
pose proof(saved_slot_apart s ev rec a(memory s a)Slot(conj Live eq_refl))as Cell.
assert(Ne:forall j,j<=40 ->a<>(ev+n2w j)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(classic(w2n op=81 \/exists rev,w2n op=output_byte rev))as[[Hit|(rev & Hit)]|Other].
+ rewrite Hit in Fetch;exact(saved_mload_dispatch_cell s t ev rec a Fetch M Fr Gap Slot Hand ltac:(lia)
(Ne 32 ltac:(lia)) (Ne 40 ltac:(lia)) Buf Arena Cell Run).
+ rewrite Hit in Fetch;refine(saved_output_dispatch_cell input ctxt s0 k s t rev ev rec a D Site Fetch M Fr Gap Slot Hand ltac:(lia)
(Ne 32 ltac:(lia)) (Ne 40 ltac:(lia)) _ Buf Arena Cell Run).
intros j _;left;lia.
+ destruct(saved_range_cells input ctxt s0 k s t (w2n op) ev rec D Site Test Other KR M Arena Live Buf Fetch Fr Low Gap Run)
as(_ & Cells).
exact(Cells a Slot Hand ltac:(lia) (Ne 32 ltac:(lia)) (Ne 40 ltac:(lia)) Cell). }
destruct Bank as(Bank & Words).
refine(readable_local s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest Full (proj1(proj1 Bank)) (proj2 Bank) Pass _ Words Ptr _ Saved).
- intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- refine(proj2(call_records_heap s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp
Tables (Pass _ Tables) Hp Dom Be _)).
intros a A B;apply Keep;lia.
Qed.
End Qz2471.

Module Qz2472.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cd4 Qz1c55 Qzed7 Qz1be2 Qz1b9f Qz2393 Qz2317 Qzdff Qz3 Qz1 Qz2df Qz2da Qz1bf Qze5 Qz22 Qz45b Qz17 Qz90 Qzed6 Qz2ff Qz10 Qz19d Qz45e Qz31f Qz7e Qz461 Qz51 Qz1919 Qz1a3 Qz5 Qz1bd9 Qz1d Qzc Qzed0 Qz1a2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.


(* One proof for all four arithmetic kernels. The continuation lives in
   scratch memory, so no workspace identity is needed inside the call. *)
Lemma saved_arithmetic_writer input ctxt s0 k(s:state 64 HostMemory.HostMemory) ev rec a v site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->frame_record ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->
scratchStart<=w2n a ->division_boundary2 f=true ->calls_here site f args ->
preserves_invocation frame_dispatch_call s(fun x=>saved_word x ev rec a v)site f args.
Proof.
intros D start Root Fr Gap Cls Sa B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(stack_effect f)eqn:Stack.
{ exact(saved_writer_cell frame_dispatch_call s ev rec a v Ms Fr Gap Cls site f args Stack Here). }
intros x p ls rt o z Visit (Words & Old) Enter Run Good.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs & _ & Look & _).
assert(Kernel:exists wide,p=arithmetic_kernel wide).
{ unfold division_boundary2,division_boundary in B;rewrite Stack in B.
repeat rewrite orb_true_iff in B;destruct B as[[[[Bad|Div]|Mul]|Add]|Blob];[discriminate Bad| | | |].
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP guest_table(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(function_body guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
exists divide_words;exact(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look).
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP guest_table(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(function_body guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
exists multiply_mod;exact(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look).
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP guest_table(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(function_body guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
exists add_mod;exact(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look).
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(function_body guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
exists blob_price;exact(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look).
}
destruct Kernel as(wide & ->).
assert(Entry:reached frame_dispatch_call s(arithmetic_kernel wide)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
destruct(initialized_arithmetic_frame input ctxt s0 k wide _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)
as(G & ws & _ & Sc & Keep).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b Bound;exact(Keep b ltac:(lia))).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj Words(fun _ _=>eq_refl))))|].
rewrite K by exact Sa;exact Old.
Qed.

Theorem saved_arithmetic_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec a op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->division_dispatch_check2 op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
frame_record ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->handler_outside ev rec a ->
scratchStart<=w2n a ->
saved_word s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Check Fetch Fr Gap Cls Hand Fa Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>saved_word x ev rec a(memory s a)).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(saved_word_data x y ev rec a(memory s a)Eq)).
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->P z).
{ intros z r Body Good.
unfold division_dispatch_check2,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
refine(checked_effects_sound frame_dispatch_call s P Transport _(checked_function_invocation _ _ P Transport division_boundary2
(fun site f args B H=>saved_arithmetic_writer input ctxt s0 k s ev rec a(memory s a) site f args D Root Fr Gap Cls Fa B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 Ms)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
End Qz2472.

Module Qz2473.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cd4 Qz1c55 Qz1be6 Qz22de Qz21e4 Qz22dd Qz2063 Qz2095 Qz2430 Qz1a59 Qz2472 Qz2394 Qz2393 Qz2312 Qz2317 Qz22d7 Qzd62 Qz1bea Qzdb Qz1403 Qz13d6 Qz1bf Qz46 Qz1702 Qz1bd7 Qz13ff Qz17 Qz13a3 Qz90 Qz1911 Qz1bec Qz7e Qzd6c Qz5 Qz1d Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.

Lemma readable_load_dispatch input ctxt s0 k (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
runtime_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
reached Qz1d.entry_call start frame_dispatch_call s ->
(w2n op=53 \/exists c,w2n op=jump_byte c) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros D start M (((B & X) & _) & (P & Rt & Prefix & _) & _) Tables Site Test Fetch Run Saved.
destruct B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
assert(Price:priced_stack_at s op)by(left;right;right;right;destruct Test as[Hit|Hit];[now left|right;now left]).
assert(Bank:bank_words s t ev rec).
{ change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Test as[Data|(c & Jump)].
- rewrite Data in Fetch;exact(calldata_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Run).
- rewrite Jump in Fetch;exact(jump_frame_banks c s t ev rec Fetch M Fr Gap Live Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Pass:preserves_reservations s t bs tx msg fence first).
{ intros owns R;exact(proj1(placed_runtime s t ev rec op bs tx msg fence first owns Price Fetch M Fr Low Gap(proj1 Live)Run R)). }
pose proof(proj1(proj2(load_target_words input ctxt s0 k s t root stack ev rec tail l op D Site Test Fetch M Nest Xs Run)))as Ptr.
pose proof Rt as(hp & _ & _ & _ & Hp0 & _ & Max0 & _).
pose proof(proj2(proj2(priced_dispatch_footprint s t ev rec hp op Price Fetch M Fr Low Gap(proj1 Live)Hp0 Max0 Run)))as Keep.
refine(readable_local s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest Full (proj1(proj1 Bank)) (proj2 Bank) Pass _ _ Ptr _ Saved).
- destruct Rt as(h & _ & _ & _ & Hp & _ & Max & _ & _ & _ & Msg & Bound & _).
intros i I;unfold gas_cell;apply(proj2(proj2(priced_dispatch_footprint s t ev rec h op Price Fetch M Fr Low Gap(proj1 Live)Hp Max Run))).
assert(i<=160)by(cbn in I;lia);rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- intros i I;destruct(short_saved_words ev rec i Fr Gap I)as(A & Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Watch:saved_observation ev rec a)by(left;exists i;split;[lia|reflexivity]).
change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Test as[Data|(c & Jump)].
+ rewrite Data in Fetch;destruct calldata_nullary_route as(R & Fn).
exact(saved_nullary_cell input ctxt s0 k s t ev rec _ _ _ a D R Fn
(saved_calldata_body input ctxt s0 k ev rec a(memory s a)D Fr Gap Watch ltac:(lia))
Site Fetch M Fr Gap Hand(conj Live eq_refl)Run).
+ rewrite Jump in Fetch.
refine(saved_jump_cell c s t ev rec a Fetch M Fr Gap Watch _ Hand (conj Live eq_refl) Run).
intro Eq;apply(f_equal w2n)in Eq;rewrite Off,frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia.
- refine(proj2(call_records_heap s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp
Tables (Pass _ Tables) Hp0 Dom Be _)).
intros a A B;apply Keep;lia.
Qed.

Lemma readable_arith_dispatch input ctxt s0 k (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
runtime_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
reached Qz1d.entry_call start frame_dispatch_call s ->
read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros D start M (((B & X) & _) & (P & Rt & Prefix & _) & _) Tables Site Test Fetch Run Saved.
destruct B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
destruct(log_arith_checks op Test)as(Check & Priced).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Max & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Max.
destruct(initialized_dispatch_after_digits input ctxt s0 k s D Site)as(bsg & ws & Bsg & W & Fit).
rewrite Bs in Bsg;injection Bsg as <-.
destruct(arith_interval_dispatch2 input ctxt s0 k s t ev rec _ ws D Site Check Fetch Fr Low Gap(proj1 Live)W Run)as(_ & Keys & Keep).
pose proof(arithmetic_frame_banks input ctxt s0 k s t ev rec (w2w op) D Site Priced Fetch M Fr Gap Live Run)as Bank.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Pass:preserves_reservations s t bs tx msg fence first).
{ intros owns R;
apply(arith_runtime s t bs tx msg fence first owns P(w2n bs)R Rt Prefix (N.le_refl _));
[apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h H a L A;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;apply Keep;lia. }
pose proof(proj2(proj2(arithmetic_call_fields input ctxt s0 k s t root stack ev rec tail l op bs D
Site Test Fetch Bs ltac:(lia) Nest Xs Run)) _ (or_introl eq_refl))as Ptr.
refine(readable_local s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest Full (proj1(proj1 Bank)) (proj2 Bank) Pass _ _ Ptr _ Saved).
- intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- intros i I;destruct(short_saved_words ev rec i Fr Gap I)as(A & Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Watch:saved_observation ev rec a)by(left;exists i;split;[lia|reflexivity]).
exact(saved_arithmetic_cell input ctxt s0 k s t ev rec a _ D Site Check Fetch Fr Gap Watch Hand ltac:(lia) (conj Live eq_refl)Run).
- refine(proj2(call_records_heap s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp
Tables (Pass _ Tables) Hp Dom Be _)).
intros a A B;apply Keep;lia.
Qed.
End Qz2473.

Module Qz2474.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz12f1 Qz1bae Qz2f9 Qzed7 Qz2394 Qz2393 Qz2317 Qz1918 Qzdff Qz3 Qz2f5 Qz1 Qz2df Qz2da Qz1bf Qze5 Qz22 Qz99a Qz45b Qz17 Qz90 Qzed6 Qz2ff Qz10 Qz19d Qz45e Qz31f Qz7e Qz461 Qz51 Qz1919 Qz1a3 Qz5 Qz1bd9 Qz1d Qzc Qzc97 Qzed0 Qz1bfc Qz1c56 Qz1bfa Qz4b.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Example dispatch_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

(* Every writer of the BLOCKHASH leaf keeps a classified scratch cell. *)

Import SourceSemantics.
Lemma saved_anc_cell_writer {F}(start s:state 64 F) ev rec a v bs site f args:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->frame_record ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
ancestor_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s(fun x=>saved_word x ev rec a v)site f args.
Proof.
intros M Root Fr Gap Cls Bs Lb Room Check Here.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply orb_true_iff in Check as[Stack|Action].
- exact(saved_writer_cell frame_dispatch_call s ev rec a v Ms Fr Gap Cls site f args Stack Here).
-
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(Dd:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dd Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
pose proof(ancestor_return_word_frame en z bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(G & _).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)
by(intros b B0;assert(X:w2n bs+72<=w2n b)by lia;exact(proj2(ancestor_return_word_frame en z bs off b ret Bx Of Bound(or_intror X)Run))).
destruct L as(W & Old).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|].
rewrite(proj2(ancestor_return_word_frame en z bs off a ret Bx Of Bound Room Run));exact Old.
Qed.

Theorem saved_anc_dispatch_cell {F}(start s t:state 64 F) ev rec a bs op:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->ancestor_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
frame_record ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->handler_outside ev rec a ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
saved_word s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Root Check Fetch Fr Gap Cls Hand Bs Lb Room Live Call.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 F=>saved_word x ev rec a(memory s a)).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(saved_word_data x y ev rec a(memory s a)Eq)).
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->P z).
{ intros z r Body Good.
unfold ancestor_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
refine(checked_effects_sound frame_dispatch_call s P Transport _(checked_function_invocation _ _ P Transport ancestor_boundary
(fun site f args B H=>saved_anc_cell_writer start s ev rec a(memory s a)bs site f args M Root Fr Gap Cls Bs Lb Room B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 Ms)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Lemma saved_tload_cell_body input ctxt s0 k ev rec a v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->scratchStart<=w2n a ->
preserves_phrase Qz1d.entry_call start(fun x=>saved_word x ev rec a v)(function_body guestFn_op_tload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>saved_word x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Same:forall x y,memory_globals y=memory_globals x ->P x ->P y)by(intros x y E;exact(saved_word_data x y ev rec a v E)).
assert(Ord:forall p,checked_effects(effect_function stack_effect 2)p=true ->preserves_phrase Qz1d.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(saved_phrase p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W & Old).
split;[exact(proj1(scratch_frame_bank x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|].
rewrite K by exact Sa;exact Old. }
apply preserves_bound_call;[exact Same| |].
- apply(saved_writer_cell _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[] eq_refl);split;reflexivity.
- apply preserves_seq.
+ apply Ord;vm_compute;reflexivity.
+ refine(transient_tail_rule input ctxt s0 k P D Same _ _).
* intros x y(G & H);exact(Scr x y G H).
* intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key & Member & Id);apply bool_decide_spec in Id;subst key.
apply(saved_writer_cell tload_tail x ev rec a v Mx Fr Gap Cls site f args);[destruct Member as[<-|[<-|[<-|[]]]];reflexivity|exact Here].
Qed.

Theorem saved_tload_dispatch_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 92)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->handler_outside ev rec a ->scratchStart<=w2n a ->
saved_word s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Sa Live Call.
destruct tload_nullary_route as(R & Fn).
exact(saved_nullary_cell input ctxt s0 k s t ev rec(n2w 92)_ _ a D R Fn(saved_tload_cell_body input ctxt s0 k ev rec a(memory s a)D Fr Gap Cls Sa)Root Fetch M Fr Gap Hand Live Call).
Qed.
End Qz2474.

Module Qz2475.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdf9 Qz1bae Qz1be6 Qz21e4 Qz208a Qz22df Qz2063 Qz2430 Qz1a59 Qz2474 Qz2312 Qz2317 Qzd62 Qzdb Qz1403 Qz13d6 Qz1a88 Qz16f4 Qz1bf Qz46 Qz22 Qz17 Qzdfe Qz13a3 Qz90 Qz7e Qzefa Qzdea Qzd6c Qz5 Qz67b Qz1d Qz9ec Qz6b0 Qz162 Qz1c56 Qz1c57 Qzd66 Qz889 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.

Lemma lookup_records_heap {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
storage_key_order bs tx ->
(forall a,w2n bs+80<=w2n a ->w2n a+8<=w2n hp ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+64<=w2n a) ->memory t a=memory s a) ->
call_records s t tx msg.
Proof.
intros(h & old & fresh & warm & H & _ & _ & BT & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & G & _) R Ptr Dom Byte (Lo & Hi) Keep.
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
refine(call_records_rows s t bs pl rows n bo arr tx log builder msg fence first R Dom Byte _ _ _).
- unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);try right;lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);try right;lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
pose proof(heap_fold s hp h Ptr Ph)as Eq;subst h.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s hp hp r q (proj1 Tr) (proj1(proj1 G q I)) Same)as Id;subst q.
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len G I Seg)as Low.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
assert(Buf:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64).
{ left;apply active_key_region. }
pose proof(proj2(proj1 G r I)_ 64 b len Buf Seg)as Away.
unfold segment_apart in Away;unfold contained_word in Cell;apply Keep;lia.
Qed.

Lemma readable_lookup_dispatch input ctxt s0 k (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
runtime_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
reached Qz1d.entry_call start frame_dispatch_call s ->
(w2n op=64 \/w2n op=92) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros D start M (((B & X) & Chain) & Pre & _) Tables Site Test Fetch Run Saved.
destruct B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct(lookup_effects input ctxt s0 k s t ev rec _ bs tx msg fence first D Site Test Fetch M Fr Gap Live Pre Run)
as(Order & Keys & Fields & Keep).
pose proof(proj2(proj2(lookup_call_fields input ctxt s0 k s t root stack ev rec tail l (w2n op) bs tx msg fence first
D Site Test Fetch M Nest Xs (Chain ev rec tail (conj Ev(conj Cur Spill))) Pre Run)) _ (or_introl eq_refl))as Ptr.
destruct Pre as(P & Rt & Prefix & Key).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Max & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Max.
assert(Bank:bank_words s t ev rec).
{ destruct Test as[E|E];rewrite E in Fetch.
- exact(arithmetic_frame_banks input ctxt s0 k s t ev rec (n2w 64) D Site ltac:(vm_compute;reflexivity) Fetch M Fr Gap Live Run).
- exact(tload_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Pass:preserves_reservations s t bs tx msg fence first).
{ intros owns R;refine(tload_runtime s t bs tx msg fence first owns P R Rt Prefix Key Order _ _ _ Dom Be Fields Keep);
apply Keys;cbn;tauto. }
refine(readable_local s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest Full (proj1(proj1 Bank)) (proj2 Bank) Pass _ _ Ptr _ Saved).
- intros i I;destruct Order as(Lo & Hi);unfold gas_cell;apply(Keep hp Hp);
rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;try right;lia.
- intros i I;destruct(short_saved_words ev rec i Fr Gap I)as(A & Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Watch:saved_observation ev rec a)by(left;exists i;split;[lia|reflexivity]).
destruct Test as[E|E];rewrite E in Fetch.
+ exact(saved_anc_dispatch_cell start s t ev rec a bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Watch Hand Bs ltac:(lia) ltac:(right;lia) (conj Live eq_refl)Run).
+ exact(saved_tload_dispatch_cell input ctxt s0 k s t ev rec a D Site Fetch M Fr Gap Watch Hand ltac:(lia) (conj Live eq_refl)Run).
- exact(proj2(lookup_records_heap s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp
Tables (Pass _ Tables) Hp Dom Be Order (Keep hp Hp))).
Qed.
End Qz2475.

Module Qz2476.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1be6 Qz22de Qz2313 Qz22dd Qz22df Qz22e2 Qz20c9 Qz2063 Qz2095 Qz2470 Qz22d7 Qz1f55 Qz1bea Qzdb Qz437 Qz1403 Qz13d6 Qz436 Qz1bf Qz2e3 Qzd8a Qz22 Qz1bd7 Qz13ff Qz2069 Qz17 Qz1bfd Qz13a3 Qz90 Qz1c0b Qz1bbf Qz7e Qz5 Qz1d Qz1c56 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Definition creation_reader (s:S)(op:word 8):Prop:=
(w2n op=53 \/exists c,w2n op=jump_byte c) \/
(w2n op=64 \/w2n op=92) \/read_arithmetic op \/read_memory_code s (w2n op).

Lemma creation_reader_keeps input ctxt s0 k (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached Qz1d.entry_call start frame_dispatch_call s ->
banked_buffer_head start s ->guest_arenas s ->w2n sponge_frontier<=w2n bs ->
creation_reader s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
creation_links s ->creation_links t.
Proof.
intros D start M (((B & X) & Chain) & Pre & _) Site BufHead Arena Sponge Test Fetch Run Old.
destruct B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
pose proof(conj Ev(conj Cur Spill):current_chain s ev rec tail)as C.
destruct(X ev rec tail C)as((l & Xs) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
pose proof Pre as(P & (hp & old & fresh & warm & Hp & Al & Max & BT & TF & FM & MF & FH & Bs & _) & _).
enough(Pair:bank_words s t ev rec /\gas_cell t ev 112=gas_cell s ev 112).
{ destruct Pair as((((A & R & _) & _) & Obs) & Ptr).
exact(creation_observed s t ev rec tail root stack Spill Nest A R Obs Ptr (Old ev rec tail C)). }
destruct Test as[LoadCase|[Lookup|[Ar|Mem]]].
- split.
+ change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct LoadCase as[Data|(c & Jump)].
* rewrite Data in Fetch;exact(calldata_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Run).
* rewrite Jump in Fetch;exact(jump_frame_banks c s t ev rec Fetch M Fr Gap Live Run).
+ exact(proj1(proj2(load_target_words input ctxt s0 k s t root stack ev rec tail l op D Site LoadCase Fetch M Nest Xs Run))).
- change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
split.
+ destruct Lookup as[E|E];rewrite E in Fetch.
* exact(arithmetic_frame_banks input ctxt s0 k s t ev rec (n2w 64) D Site ltac:(vm_compute;reflexivity) Fetch M Fr Gap Live Run).
* exact(tload_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Run).
+ exact(proj2(proj2(lookup_call_fields input ctxt s0 k s t root stack ev rec tail l (w2n op) bs tx msg fence first
D Site Lookup Fetch M Nest Xs (Chain ev rec tail C) Pre Run)) _ (or_introl eq_refl)).
- destruct(log_arith_checks op Ar)as(Check & Price).
split;[exact(arithmetic_frame_banks input ctxt s0 k s t ev rec (w2w op) D Site Price Fetch M Fr Gap Live Run)|].
change(w2n hp<=scratchStart)in Max.
exact(proj2(proj2(arithmetic_call_fields input ctxt s0 k s t root stack ev rec tail l op bs D
Site Ar Fetch Bs ltac:(lia) Nest Xs Run)) _ (or_introl eq_refl)).
- destruct BufHead as(e & r & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
split.
2:{ exact(proj2(proj2(memory_call_fields input ctxt s0 k s t ev rec op bs hp D Site Mem Fetch Hp Max Sponge M Arena Buf Fr Gap Live Run)) _ (or_introl eq_refl)). }
change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct(classic(w2n op=81 \/exists rev,w2n op=output_byte rev))as[[Hit|(rev & Hit)]|Other].
+ rewrite Hit in Fetch;exact(mload_dispatch_bank s t ev rec Fetch M Fr Gap Live Buf Arena Run).
+ rewrite Hit in Fetch;exact(output_dispatch_bank input ctxt s0 k s t rev ev rec D Site Fetch M Fr Gap Live Buf Arena Run).
+ assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(keccak_ready_at_dispatch start s M0 (declaration_base guestAst _ s0 D) Site)as KR.
exact(proj1(saved_range_cells input ctxt s0 k s t (w2n op) ev rec D Site Mem Other KR M Arena Live Buf Fetch Fr Low Gap Run)).
Qed.
End Qz2476.

Module Qz2477.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1c5e Qz2314 Qz2313 Qz2476 Qz20c9 Qz2064 Qz2063 Qz2094 Qz2095 Qz2312 Qz1f55 Qz436 Qz1bf Qz1c5 Qz1c2 Qz7f Qz17 Qz90 Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.



Import ListNotations.
Lemma reader_partition (s:S)(op:word 8):
saved_long s op ->(forall v,~packet_range_failure s v) ->
~creation_reader s op ->List.In(w2n op)packet_writers.
Proof.
intros (Rem & _) Range No.
assert(In:List.In(w2n op)read_bytes).
{ refine(filter_member (fun n=>negb(existsb(N.eqb n)read_excluded)) (w2n op) remaining_bank_bytes Rem _).
apply Bool.negb_true_iff;destruct(existsb _ _)eqn:E;[|reflexivity].
apply existsb_exists in E as(v & Iv & Eq);apply N.eqb_eq in Eq;subst v;exfalso;apply No.
unfold read_excluded in Iv;apply in_app_iff in Iv as[Bytes|Ar].
- destruct Bytes as[H|[H|[H|[H|[H|[]]]]]];symmetry in H.
+ left;now left.
+ right;left;now left.
+ left;right;now exists false.
+ left;right;now exists true.
+ right;left;now right.
- right;right;left;now apply in_app_iff in Ar. }
assert(Case:read_case(w2n op)).
{ destruct(read_bytes_checked _ In)as[H|H];[right;right;now left|].
destruct(packet_partition _ H)as[A|[A|A]];[now left|right;now left|right;right;now right]. }
destruct(memory_partition s _ (fun B=>No(or_intror(or_intror(or_intror B)))) Case)as[Writers|(_ & Fail)].
- exact Writers.
- exfalso;exact(Range _ Fail).
Qed.

Definition creation_pending (s t:S)(R:S->word 8->Prop):Prop:=
exists pc (op:word 8) u,let en:=frame_call_state(before_selection s)pc in
eval s(gas_load(strlit "ev")0)=Some pc /\eval en frame_opcode_fetch=Some(ValWord(w2w op)) /\
reached frame_iteration s frame_dispatch_call en /\evaluate(frame_dispatch_call,en)=(None,u) /\
state_frame t=state_frame u /\saved_long en op /\R en op.

Lemma creation_after_readers input ctxt s0 k (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached Qz1d.entry_call start frame_iteration s ->
banked_buffer_head start s ->guest_arenas s ->w2n sponge_frontier<=w2n bs ->
(forall en,state_frame en=state_frame s ->forall v,~packet_range_failure en v) ->
creation_links s ->~creation_links(dec_clock t) ->
creation_dispatch s t ->creation_pending s t (fun _ op=>List.In(w2n op)packet_writers).
Proof.
intros D start M Sep At Bank Arena Sponge Range Old Bad (pc & op & u & Pc & Fetch & Site & Call & End & Long).
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long _)))))).
apply(reader_partition en op Long(Range en eq_refl));intro Test.
pose proof(selected_buffer start s en eq_refl (N.le_refl _) Bank)as Bn.
apply Bad;apply(creation_frame u (dec_clock t) End).
exact(creation_reader_keeps input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first lo op D M
(separated_selection start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl Bn Sep)
(reached_trans _ _ _ _ _ _ At Site) Bn Arena Sponge Test Fetch Call (creation_frame s en eq_refl Old)).
Qed.
End Qz2477.

Module Qz2478.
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
Import Qz1979 Qz2063 Qz1a55 Qz2430 Qz245a Qz245c Qz22f6 Qz246c Qz22f5 Qz1f42 Qz1f55 Qzd62 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf Qz17 Qz2ff Qz10 Qz1911 Qz1be8 Qz7e Qz50 Qz5 Qzc.
Import Qz246d Qz246e Qz2312 Qz20a0 Qz1403 Qz190e Qz2064 Qzf17.
Import Qz2471 Qz2473 Qz2475 Qz2476 Qz436 Qz1d Qz5f Qz63b Qz2a3 Qz1a3 Qz2c4 Qz2477 Qz20fe Qz2097 Qz2094.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64).

Theorem readable_pop_cases (start head pre t:S) cell dir floor packet stop:
mapped (dec_clock pre) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock pre) ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
remaining_links (dec_clock pre) tx ->
w2n msg+176<=scratchStart ->driver_stack_placed t ->
readable_launcher bs tx msg fence first (dec_clock pre) -> ~readable_launcher bs tx msg fence first t ->
record_pop (dec_clock pre) t tx msg bs ->saved_finish_gap bs pl rows n bo arr tx log buf address msg fence first head cell dir floor packet stop (dec_clock pre) t.
Proof.
intros Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Links Limit Placed Live Lost Pop.
pose proof Live as(_ & _ & Old & _).
refine(parked_pop_cases bs pl rows n bo arr tx log buf address msg fence first start head pre t cell dir floor packet stop Mp Gp Lp Fit Before After Low Addr Pl Bo
Sep Buffer Joint Links Limit Placed (fun rec p E=>proj1(Old rec p E)) _ Pop).
intros child rec p prev tail Chain Fields Slot Marks Target.
pose proof(separated_tick start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre Sep)as Tick.
apply Lost;exact(readable_pop start (dec_clock pre) t child rec p prev tail bs tx msg fence first
(proj1(proj1 Tick)) Chain Fields Slot (fun _=>Marks) Live).
Qed.
End Pop.

Section Driver.
Context (bs tx msg fence first:word 64).
Local Abbreviation Live:=(readable_launcher bs tx msg fence first).

Definition readable_boundary (head:S) cut:Prop:=
forall z out,Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->cut<=clock z ->
evaluate(frame_iteration,dec_clock z)=(None,out) ->enters_loop frame_guard out=true ->cut<=clock out ->
Live (dec_clock z) ->~Live out ->remaining_record_damage (dec_clock z) out ->
record_launch (dec_clock z) out.

Definition readable_dispatch_loss (head:S) hi lo:Prop:=
exists x y pc (op:word 8) u,let en:=frame_call_state(before_selection(dec_clock x))pc in
Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
lo<=clock y /\clock y<clock x /\clock x<=hi /\Live (dec_clock x) /\~Live y /\
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\eval en frame_opcode_fetch=Some(ValWord(w2w op)) /\
reached frame_iteration (dec_clock x) frame_dispatch_call en /\evaluate(frame_dispatch_call,en)=(None,u) /\
state_frame y=state_frame u /\saved_long en op /\List.In(w2n op)packet_writers.

Theorem dispatch_loss_at head hi lo:
mapped head ->readable_boundary head lo ->
forall input ctxt s0 k pl rows n bo arr log buf address floor,
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start driver head ->w2n sponge_frontier<=w2n bs ->
(forall en,reached Qz1d.entry_call start frame_loop en ->lo<=clock en ->guest_arenas en) ->past_meter head lo ->
(forall z,Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->lo<=clock z ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first floor z /\
banked_buffer_head start z /\joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock z)) ->
readable_loss bs tx msg fence first head hi lo ->readable_dispatch_loss head hi lo.
Proof.
intros M Bound input ctxt s0 k pl rows n bo arr log buf address floor D start Root Sponge Arena Credit Past (x & y & Path & On & Run & Next & Low & Less & High & Old & Bad).
assert(Mx:mapped(dec_clock x))by exact(path_mapped _ _ _ _ M (buffer_prefix_reached head x Path)).
destruct(source_work_total statement_steps frame_iteration (dec_clock x))as(j & W).
enough(Site:exists pc (op:word 8) u,let en:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\eval en frame_opcode_fetch=Some(ValWord(w2w op)) /\
reached frame_iteration (dec_clock x) frame_dispatch_call en /\evaluate(frame_dispatch_call,en)=(None,u) /\
state_frame y=state_frame u).
{ destruct Site as(pc & op & u & Site);exists x,y,pc,op,u.
destruct Site as(Pc & Fetch & At & Call & End).
refine(conj Path(conj On(conj Run(conj Next(conj Low(conj Less(conj High(conj Old(conj Bad
(conj Pc(conj Fetch(conj At(conj Call(conj End _)))))))))))))).
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(Past x Path On ltac:(lia))as(Sep & Bank & J).
pose proof(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first floor
eq_refl (selected_buffer start x en eq_refl ltac:(change(clock x-1<=clock x);lia) Bank) Sep)as Here.
pose proof(readable_same bs tx msg fence first (dec_clock x) en eq_refl Old)as Init.
assert(Stop:~Live u)by(intro K;exact(Bad(readable_same bs tx msg fence first u y End K))).
pose proof(runtime_msg_state_frame (dec_clock x) en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (proj1(proj1(proj1 J))))as Tables.
enough(Pair:saved_long en op /\~creation_reader en op).
{ destruct Pair as(Long & Ex);exact(conj Long(reader_partition en op Long
(proj2(proj2(meter_ranges x en (Credit x Path On ltac:(lia)) eq_refl))) Ex)). }
split.
2:{ intro Reader;apply Stop.
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Path))as Loop.
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(reached_trans _ _ _ _ _ _ Iter At)as Site.
destruct Reader as[LoadOp|[Lookup|[Arith|Mem]]].
- exact(readable_load_dispatch input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first floor op
D Mx Here Tables Site LoadOp Fetch Call Init).
- exact(readable_lookup_dispatch input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first floor op
D Mx Here Tables Site Lookup Fetch Call Init).
- exact(readable_arith_dispatch input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first floor op
D Mx Here Tables Site Arith Fetch Call Init).
- refine(readable_memory_dispatch input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first floor op
D Mx Here Site Tables (selected_buffer start x en eq_refl ltac:(change(clock x-1<=clock x);lia) Bank)
(Arena x Loop ltac:(lia)) Sponge Mem Fetch Call Init). }
destruct(extended_bank_byte(w2n op))eqn:Test.
- exfalso;apply Stop.
refine(readable_bank_dispatch start en u bs pl rows n bo arr tx log buf address msg fence first floor op
Mx Here Tables Test Fetch Call Init).
- assert(Reject:~(early_dispatch_exit en op \/short_stack_at en op)).
{ intro Early;apply Stop;exact(readable_short_dispatch start en u bs pl rows n bo arr tx log buf address
msg fence first floor op Mx Here Tables Early Fetch Call Init). }
exact(conj(outside_bank op Test)(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E)))). }
destruct(classic(cleanup_step (dec_clock x)y j))as[Clean|Non].
- destruct(Bound x y Path On ltac:(lia) Run Next Low Old Bad (ex_intro _ j(conj W(or_introl Clean))))
as(pc & op & u & Pc & Fetch & _ & _ & Rest).
exists pc,op,u;exact(conj Pc(conj Fetch Rest)).
- destruct(frame_iteration_split (dec_clock x)y j(proj1 Mx)Run W)as[Clean|(pc & u & op & fee & Pc & Fetch & Call & _ & End & _)];[contradiction|].
exists pc,op,u;exact(conj Pc(conj Fetch(conj
(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)(reached_root _ _)Run W Non Pc)(conj Call End)))).
Qed.
End Driver.
End Qz2478.

Module Qz2479.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz21c2 Qz21c4 Qz1d6e Qz22ef Qz1f0d Qzd62 Qz1 Qz16f2 Qz1710 Qz1a85 Qz1688 Qzd57 Qz17 Qz1242 Qz19d Qz31f Qz1e82 Qz7e Qz5 Qz1d Qz9ec Qz8c Qz12b9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem transient_tail_regions {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz1d.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word u(strlit "k")(block_key_address bs) ->
floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->preserves_regions u t bs tx msg fence first.
Proof.
intros args site builder M At Kind Before After Key Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz7e.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(regions_frame u z (empty_locals(set_locals(locals u)z)) _ _ _ _ _ eq_refl _).
refine(regions_compose u en z _ _ _ _ _ _ _).
{ intros owns R;exists owns;split;[exact(beacon_runtime_frame_only u en _ _ _ _ _ owns eq_refl R)|auto]. }
refine(transient_journal_regions start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _).
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qz1242.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;exact(conj Visit Body).
Qed.
End Qz2479.

Module Qz247a.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qz6b5 Qz6b3 Qz11fa Qzdea Qzf0b Qz67b Qz162 Qzd66 Qz889 Qz4b.
Open Scope N_scope.

Theorem reserved_tables_across_buffer {F}(s t:state 64 F)bs tx msg fence first hp stop owns (buf:word 64) bytes:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->(w2n bs+80<=w2n buf \/ w2n buf+bytes<=w2n bs) ->w2n buf+bytes<=w2n tx ->
(exists q len,owns q len /\ w2n q<=w2n buf /\ w2n buf+bytes<=w2n q+len) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+bytes<=w2n a ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span Before After (q & size & Own & Bot & End) BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a [B|[T|[Msg| (r & b & n & I & Seg & Cell)]]];apply Write;unfold contained_word in *;try lia.
pose proof(proj2(proj1 Gr r I)q size b n Own Seg)as Ext;unfold segment_apart in Ext;lia. }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Qz247a.

Module Qz247b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd6b Qz2f9 Qz464 Qz2a0 Qz21c2 Qz21c4 Qz1d6e Qz1f0f Qz1d96 Qz1cc0 Qz2479 Qz101c Qzd62 Qzdb Qz3 Qz1bf9 Qz1 Qz16db Qz17e Qz16f4 Qz1a85 Qz16e9 Qz1688 Qzd57 Qz17 Qzdfe Qz63 Qz1aab Qz2ff Qzd63 Qz1647 Qz1242 Qz7e Qz50 Qz247a Qz1a3 Qzf0b Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz170f Qz162 Qz4b.
Import Qz16ea.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Theorem transient_regions {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->preserves_regions e t bs tx msg fence first.
Proof.
intros builder P M0 At (Early & _) KeyGap After Sk So Rows Run.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz1688.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
pose proof(returning_storage_key_is_buffer (set_locals ls1(dec_clock e)) z1 (block_key_address bs) v1 C Sk ltac:(pose proof(w2n_lt tx);lia) Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(key_buffer_rows e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W Rows). }
assert(Pair2:preserves_regions e x2 bs tx msg fence first).
{ intros extra Rt.
set(owns:=fun b len=>extra b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning e bs tx msg fence first owns)by exact(combine_runtime_regions e bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(G:globals x2=globals e)by exact(eq_trans G2 G1).
refine(reserved_tables_across_buffer e x2 bs tx msg fence first h h owns (block_key_address bs) 64 RO Hp _ Al
(conj(N.le_refl _)Hi) (or_introl Early) ltac:(lia) _ _ _ (eq_trans Dom2 D1) (eq_trans B2 B1) _).
- unfold heap_ptr_at;now rewrite G.
- exists (block_key_address bs),64;split;[|lia]. right;left;left;unfold withdrawal_block_regions;right;right;right;left;left;left;split;reflexivity.
- now rewrite G.
- now rewrite G.
- intros;apply W;lia. }
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
assert(Move:forall x y,state_frame y=state_frame x ->preserves_regions e x bs tx msg fence first ->preserves_regions e y bs tx msg fence first)
by(intros x y;apply regions_frame).
eapply(Move t2);[reflexivity|].
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(regions_compose e x2 t2 _ _ _ _ _ Pair2 _).
exact(transient_tail_regions start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) Before After K2 R2 Ey).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(store_eval_frame _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(heap_next h(n2w 32)));lia. }
set(stop:=heap_next h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(rows_heap_step x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,heap_next;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
refine(regions_compose e x2 t4 _ _ _ _ _ Pair2 _).
refine(regions_compose x2 x5 t4 _ _ _ _ _ _ _).
+ intros owns R0;exists owns;split;[|auto].
refine(owning_heap_frame x2 x5 _ _ _ _ _ owns h stop R0 _).
constructor.
* unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
* unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
* unfold stop,heap_next;apply aligned_align.
* lia.
* apply RestG;discriminate.
* apply RestG;discriminate.
* exact(eq_trans D5 D4').
* exact(eq_trans B5 B4).
* exact Keep.
+ exact(transient_tail_regions start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before After K5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qz247b.

Module Qz247c.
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
Import Qzd6b Qzedd Qzed7 Qz464 Qz21c2 Qz224b Qz21c4 Qz21c5 Qz1f13 Qz1d80 Qz1d7c Qz1d6f Qz1f11 Qz2456 Qz2395 Qz1d6e Qz1f41 Qz1d95 Qz22ef Qz247b Qz1f10 Qz20d8 Qz1d98 Qz1f34 Qz1d97 Qzd62 Qzdb Qz3 Qz2f5 Qz1bf9 Qz2a5 Qz1 Qz160b Qz2df Qz2da Qz1403 Qz16f9 Qz1704 Qz1700 Qz16fe Qz16f5 Qz16ff Qz1a85 Qz1bf Qz46 Qze5 Qz1cb1 Qz1703 Qz1ba9 Qz1688 Qzd57 Qz160d Qz45b Qz1bed Qz1017 Qz17 Qzdfe Qz1bdc Qz944 Qz90 Qz1aab Qz2ff Qz60f Qz10 Qzd63 Qz945 Qz1242 Qzef9 Qz19d Qz996 Qz7e Qz50 Qz51 Qz13e8 Qz1233 Qz247a Qz1919 Qz1950 Qz1a3 Qz160c Qz1a51 Qzf0b Qz5 Qz67b Qz13ac Qz1cd2 Qz100d Qz1d Qzc Qz13e9 Qz9ec Qz6b7 Qz6b0 Qzed0 Qz162 Qz1175 Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.



Theorem saved_tstore_watch {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
scratchStart<=w2n rec ->saved_copy_clear ev rec addr ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
copy_watch h t bs tx msg fence first ev rec addr.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
assert(Adr:contained_word tx 72 (tx+n2w 64)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a (_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell;change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\preserves_regions h x bs tx msg fence first /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & PairX & Slot & Current).
split;[|split].
2:{ refine(regions_compose h x y _ _ _ _ _ PairX _).
intros owns Rt;exists owns;split;[|auto].
apply(runtime_tables_heap_frame x y _ _ _ _ _ owns Rt D B);intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
assert(Id:preserves_regions h h bs tx msg fence first)by(intros owns Rt;exists owns;auto).
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj Rows(conj Id(conj (fun _ _=>eq_refl) Live))) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj (proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ refine(regions_compose h x z _ _ _ _ _ PairX _).
intros owns Rt;exists owns;split;[|auto].
pose proof Rt as(top & _ & _ & _ & Ptr & A & Lim & _).
refine(owning_heap_frame x z _ _ _ _ _ owns top top Rt _).
constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(saved_slot_writer _ h ev rec addr _ M Fr Gap (proj1 Clear) site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- intros x b ls rt o z At W (vs & A & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(evm_buffer_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ refine(regions_compose h x z _ _ _ _ _ PairX _).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
intros extra Rt.
set(owns:=fun b len=>extra b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning x bs tx msg fence first owns)by exact(combine_runtime_regions x bs tx msg fence first extra _ Rt RM).
exists owns;split;[|intros;now left].
pose proof RO as(top & _ & _ & _ & Ptr & A & Lim & _).
refine(reserved_tables_across_buffer x z bs tx msg fence first top top owns kb 32 RO Ptr _ A
(conj(N.le_refl _)Lim) (or_intror Kgap) ltac:(lia) _ _ _ D B Words).
* unfold heap_ptr_at;now rewrite G.
* exists(n2w 88),(w2n bs+80-88);split;[right;left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
* now rewrite G.
* now rewrite G.
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(high_cell_step x z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) Current
(executing_stack_high_keys x z ev rec Fr Gap ltac:(intros;now rewrite G) High (proj1 Current)) High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(high_cell_step x z ev rec addr _ Fr Gap (proj1(proj2(proj2 Clear))) Current
(executing_stack_high_keys x z ev rec Fr Gap (transient_frame_keys x z args b ls rt o C En Body) High (proj1 Current)) High)as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1242.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ refine(regions_compose h x z _ _ _ _ _ PairX _).
refine(regions_compose x en z _ _ _ _ _ _ _).
{ intros owns Rt;exists owns;split;[exact(beacon_runtime_frame_only x en _ _ _ _ _ owns eq_refl Rt)|auto]. }
exact(transient_regions start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1242.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
Theorem saved_tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->aligned_stack s ev rec ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
saved_copy_clear ev rec addr ->handler_outside ev rec addr ->cellP s ev rec addr(memory s addr) ->
bank_words s t ev rec /\
preserves_regions s t bs tx msg fence first /\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Align Fields K0s Kpl PL
(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows) Fetch Call Clear Hand Cell.
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(sys_journal_globals input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as <-;rename K0s into Key.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(proj1(proj1 Align))as Live.
split.
{ exact(proj1(tstore_dispatch_metered s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap Align R Key Low88 ltac:(lia) Before After Journal Cap K0 Order Fetch Call)). }
set(op:=93).
rename Key into Kbuf.
assert(Byte:List.In op simple_ops)by(unfold op;cbn;auto 9).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry _ sys s t _(proj1 Ms)Path Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys (function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
copy_watch s y bs tx msg fence first ev rec addr).
{
intros h y r Hit Eq Body Good.
change(reached main sys (function_body guestFn_op_tstore)h)in Hit.
change(evaluate(function_body guestFn_op_tstore,h)=(r,y))in Body.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _)Eq) Cell)).
destruct(saved_tstore_watch start h y bs pl rows n bo arr tx first log (n2w 0) address buf msg fence first lo items ev rec kb r addr
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Kbuf) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Lo Clear Ch H Body Good)
as(Reg & Cy).
split;[|now rewrite Mem in Cy].
refine(regions_compose s h y _ _ _ _ _ (regions_frame s s h _ _ _ _ _ Eq _) Reg).
intros owns Q;exists owns;auto. }
clear - en op main BodyCell Ms Dispatch Fetch Call Byte Fr Gap Lo Hand.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->copy_watch s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main sys en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin (BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main sys en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin (BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).

destruct(frame_call_execution s t (n2w op) kk(proj1 Ms)Fetch Call W)as(z & j & WorkDispatch & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Action z _ Run Logic.I)as(Reg & _ & _ & Keep).
split;[exact(regions_frame s z (set_locals(locals s)z) _ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg & Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
split.
+ refine(regions_frame s u t _ _ _ _ _ End _).
refine(regions_compose s z u _ _ _ _ _ Reg _).
destruct(exception_catalog_footprint entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(owning_heap_frame z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+ rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qz247c.

Module Qz247d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz21c2 Qz1d7c Qz2063 Qz2397 Qz230d Qz2456 Qz2395 Qz2312 Qz247c Qz1f41 Qz22f4 Qzd62 Qzdb Qz3 Qz437 Qz160b Qz1403 Qzd91 Qz1bf Qz46 Qzd8a Qz22 Qzd57 Qz1ad0 Qz17 Qz90 Qz60f Qz7e Qz5 Qz1d Qz1175.
Import Qz2430 Qz21e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Theorem readable_tstore_step input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
copy_ready s ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock sys ->w2n log+journal_bytes<=w2n tx ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
joint_live bs pl rows n bo arr tx log builder msg fence first t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
readable_launcher bs tx msg fence first s ->readable_launcher bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf) Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz437.declaration_base guestAst _ s0 D)as Base.
assert(Align:aligned_stack s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->
bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\gas_cell t rec i=gas_cell s rec i).
{ intros i Choice;destruct(short_saved_words ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:saved_copy_clear ev rec a).
{ refine(conj Slot(conj Unt(conj (proj1 Slot) _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite frame_slot_offset in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(saved_tstore_dispatch_watch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand
(saved_slot_apart s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt & Obs) & Reg & _).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & _ & _ & Links) & _).
pose proof(proj1 Xt)as(Et & _);pose proof(proj1 Stt)as Epost.
unfold active_child in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
destruct Layout as(ws & item & items & _ & _ & _ & _ & _ & _ & Rows).
destruct(tstore_message_records input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Root Site Cut U P After Fr Gap Lo Live Fields Rows Fetch Call _ (or_introl eq_refl))as((_ & Rec) & _ & Pointer).
refine(readable_local s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) N (proj1(proj2(proj1(proj2 X)))) (proj1 Xt) Obs
(regions_to_reserved _ _ _ _ _ _ _ Reg) _ (fun i Ch=>proj2(proj2(Watch i Ch))) Pointer (proj2 Rec) Saved).
intros i I;destruct I as[<-|I].
- exact(proj1 Rec).
- refine(saved_handles s t ev msg (proj2(proj2 L)) Links _ i ltac:(cbn in I;lia)).
intros j H;destruct(saved_handle_site s ev rec j Fr Gap Live H)as(Cls & Hand & Unt & Rx & Cell).
exact(proj2(proj2(tstore_dispatch_records input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items _
D M Base Root Site Cut U P After Fr Gap Lo St Fields Rows Fetch Call (conj Cls Rx) Hand Cell))).
Qed.
End Qz247d.

Module Qz247e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qz1cb5 Qz1be6 Qz1cce Qz21c2 Qz224b Qz21c4 Qz21c5 Qz225b Qz2456 Qz22eb Qzdb Qz3 Qz1 Qz1cad Qz2df Qz2da Qz1403 Qz13ce Qz436 Qz1bf Qz22 Qz11f8 Qz1ebf Qz1192 Qz45b Qz1bed Qz1c9a Qzf1e Qzf23 Qz17 Qzdfe Qz13a3 Qz90 Qz11d3 Qz1aab Qz2ff Qz60f Qz10 Qz7e Qz9ff Qz50 Qz51 Qz13e8 Qz1919 Qz1a3 Qz5 Qz1d6a Qz1cd2 Qz1d Qzc Qzed0 Qz162.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem saved_self_watch input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1d.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(saved_copy_clear ev rec addr \/copy_clear ev rec addr) ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
separated_block_account_key bs target ->
let P:=fun s=>copy_watch h s bs tx msg fence first ev rec addr /\rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Clear N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(selfbalance_located_body body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Rows & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(watch_frame h x y _ _ _ _ _ _ _ _ F Rows)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx (Rows & J & Ix & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[destruct Clear as[Clear|Clear];[exact(saved_watch_stack stmt h x y ev rec fuel o _ _ _ _ _ addr Check Mx Fr Gap Clear Call Flow Rows)|exact(watch_stack stmt h x y ev rec fuel o _ _ _ _ _ addr Check Mx Fr Gap Clear Call Flow Rows)]|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))).
- intros en z v Site Key (Rows & J & Ix & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:lookup_key en bs tx target).
{ destruct TK as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)as Jz.
destruct(account_region_frame input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L) Floor target Kp Kb Key)as(Reg & High).
assert(HighAddr:w2n rec<=w2n addr)by(destruct Clear as[Clear|Clear];exact(proj1(proj2(proj2 Clear)))).
split.
{ destruct Rows as(R & Cell).
exact(conj(regions_compose h en z _ _ _ _ _ R Reg)
(high_cell_step en z ev rec addr _ Fr Gap HighAddr Cell (proj1(proj1 Jz)) High)). }
split;[exact Jz|].
exact(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get).
Qed.

Theorem saved_self_dispatch_watch input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
separated_block_account_key bs target ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(saved_copy_clear ev rec addr \/copy_clear ev rec addr) ->handler_outside ev rec addr ->cellP s ev rec addr(memory s addr) ->
bank_words s t ev rec /\preserves_regions s t bs tx msg fence first /\memory t addr=memory s addr.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=71).
assert(Byte:List.In op simple_ops)by(now left).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys (function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
bank_words s y ev rec /\copy_watch s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as LF.

change(reached main sys (function_body guestFn_op_selfbalance)h)in Site.
change(evaluate(function_body guestFn_op_selfbalance,h)=(r,y))in Run.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:gas_cell h ev 112=Word cm)by(unfold gas_cell;rewrite Mem;exact C).
assert(Th:gas_cell h cm 32=Word target)by(unfold gas_cell;rewrite Mem;exact Target).
assert(Bh:copy_watch h h bs tx msg fence first ev rec addr).
{ split;[intros owns Q;exists owns;auto|rewrite Mem;exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _)Eq) Cell)]. }
destruct(saved_self_watch input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr
D Sys Site U V Time Floor Order Clear N Lim Ch Th TK
(conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih (proj2 LF)))) Run Good)as((Reg & Cy) & Jy & _).
split.
- destruct Jy as(Xy & _ & Obs);split;[exact(proj1 Xy)|intros loc H;rewrite (Obs loc H);now rewrite Mem].
- split;[|now rewrite Mem in Cy].
refine(regions_compose s h y _ _ _ _ _ (regions_frame s s h _ _ _ _ _ Eq _) Reg).
intros owns Q;exists owns;auto. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->bank_words s z ev rec /\copy_watch s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main sys en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
destruct(BodyCell h y _ Visit Eq Eval Logic.I)as((Ly & O) & Watch).
split;[split;[exact(executing_stack_data y z ev rec (f_equal (@memory_globals _)Fin)Ly)|intros loc A;rewrite(f_equal(@memory 64 _)Fin:memory z=memory y);exact(O loc A)]|exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin Watch)].
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main sys en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
destruct(BodyCell h y _ Visit Eq Eval eq_refl)as((Ly & O) & Watch).
split;[split;[exact(executing_stack_data y z ev rec (f_equal (@memory_globals _)Fin)Ly)|intros loc A;rewrite(f_equal(@memory 64 _)Fin:memory z=memory y);exact(O loc A)]|exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin Watch)]. }
split;[exact(frame_call_banked s t ev rec _ Fetch Ms Fr Gap (fun z r E G=>proj1(Action z r E G))Call)|].
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t (n2w op) kk(proj1 Ms)Fetch Call W)as(z & j & Work & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Action z _ Run Logic.I)as(_ & Reg & _ & _ & Keep).
split;[exact(regions_frame s z (set_locals(locals s)z) _ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(_ & Reg & Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
split.
+ refine(regions_frame s u t _ _ _ _ _ End _).
refine(regions_compose s z u _ _ _ _ _ Reg _).
destruct(exception_catalog_footprint entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(owning_heap_frame z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+ rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qz247e.

Module Qz247f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import lemmas.
Import Qz1a59 Qz244a Qz244b Qz1bf6 Qzdb Qz46 Qze5 Qz1b09 Qz1cb1 Qz1c9a Qz13a3 Qz1b03 Qz1b90 Qz1b0a Qz5 Qz1b17 Qz1b08.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


(* The relocation entries of every suspended deletion table can be read
   back through the protected headers. Heap entries are framed by owns. *)
Lemma protected_chain {F}(en z o:state 64 F)root stack ev rec tail l bs tx msg fence first sp:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
setter_protected en z ->preserves_reservations en z bs tx msg fence first ->
setter_words en z bs tx msg fence first ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N (Lx & (owns & Rt & Res) & Ox) Sp SpLo SpRec Protected Pass Words.
destruct(Protected sp Sp)as(Upper & Keys & Dom & Grows).
assert(High:forall a,w2n sp<=w2n a ->memory z a=memory en a)by(intros;apply Upper;lia).
pose proof(Words owns Rt)as Track.
pose proof Lx as(Sx & Px & _).
pose proof Px as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r,List.In(p,r)((ev,rec)::tail) ->frame_record p /\w2n sp<=w2n r /\pair_packet en p r).
{ intros p r[E|I].
- injection E as <- <-;exact(conj Fe(conj SpRec(full_pair en ev rec Act))).
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(full_pair en p r(Tl p r I))]]. }
assert(Hdr:forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,gas_cell en p 136=panSem.Word tab ->
w2n sp<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r I tab T;destruct(Frames p r I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite T in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & E);lia. }
destruct(packet_hp en ev rec tail Px)as(hp & Hp).
(* globals *)
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;apply Keys;cbn[frame_keys List.map List.In]in Ik;cbn[List.In];tauto. }
split.
- apply(xinv_high_update en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+ exact Grows.
+ intros a A;destruct(active_cell_shape_hp en ev rec hp a(full_pair en ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
* destruct(packet_heap_reserved en ev rec hp a(full_pair en ev rec Act)Fe Hp A Below)as(b & len & Rs & Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob & Mb);exact(Track b len Ob Mb a Cw).
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r b len I Rs a Cw;destruct(Res p r(or_intror I)b len Rs)as(Ob & Mb);exact(Track b len Ob Mb a Cw).
- split.
+ exists owns;split;[exact(Pass owns Rt)|].
intros p r I b len Rsz.
destruct(Frames p r I)as(Fp & Sr & Pp).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab & keys & nodes & ord & cap & T136 & _).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' & k1 & n1 & o1 & c1 & z1 & t1 & P136x & D1 & Order & W1 & Rb & L1);pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
assert(P136:gas_cell en p 136=panSem.Word tab)by(unfold gas_cell in *;rewrite<-K136;exact T136).
destruct(Hdr p r I tab P136)as(Ht & Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(relocated_back_five en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r I b len Rse)as(Ob & Mb);exact(conj Ob Mb).
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite frame_slot_offset by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End Qz247f.
