From Candidate Require Import ProofBatch0134 ProofBatch0084 ProofBatch0054 ProofBatch0053 ProofBatch0083 ProofBatch0077 ProofBatch0034 ProofBatch0001 ProofBatch0000 ProofBatch0042 ProofBatch0043 ProofBatch0014 ProofBatch0120 ProofBatch0130 ProofBatch0127 ProofBatch0076 ProofBatch0047 ProofBatch0075 ProofBatch0131 ProofBatch0129 ProofBatch0057 ProofBatch0079 ProofBatch0013 ProofBatch0004 ProofBatch0023 ProofBatch0065 ProofBatch0018 ProofBatch0015 ProofBatch0005 ProofBatch0073 ProofBatch0009 ProofBatch0094 ProofBatch0092 ProofBatch0066 ProofBatch0055 ProofBatch0051 ProofBatch0069 ProofBatch0068 ProofBatch0016 ProofBatch0046 ProofBatch0082 ProofBatch0063 ProofBatch0080 ProofBatch0052 ProofBatch0089 ProofBatch0022 ProofBatch0024 ProofBatch0044 ProofBatch0125 ProofBatch0132 ProofBatch0070 ProofBatch0124 ProofBatch0116 ProofBatch0123 ProofBatch0119 ProofBatch0133 ProofBatch0019 ProofBatch0003 ProofBatch0007 ProofBatch0104 ProofBatch0107 ProofBatch0035 ProofBatch0074 ProofBatch0025 ProofBatch0091 ProofBatch0036 ProofBatch0062 ProofBatch0026 ProofBatch0045 ProofBatch0027 ProofBatch0078 ProofBatch0020 ProofBatch0118 ProofBatch0006 ProofBatch0122 ProofBatch0099 ProofBatch0067 ProofBatch0128 ProofBatch0114 ProofBatch0097 ProofBatch0012 ProofBatch0126 ProofBatch0081 ProofBatch0105 ProofBatch0109 ProofBatch0056 ProofBatch0095 ProofBatch0086 ProofBatch0059 ProofBatch0037 ProofBatch0088 ProofBatch0030 ProofBatch0038 ProofBatch0071 ProofBatch0064 ProofBatch0029 ProofBatch0087 ProofBatch0021 ProofBatch0058 ProofBatch0103 ProofBatch0033 ProofBatch0060 ProofBatch0072 ProofBatch0039 ProofBatch0041 ProofBatch0061 ProofBatch0008 ProofBatch0101 ProofBatch0011 ProofBatch0093 ProofBatch0102 ProofBatch0048 ProofBatch0096 ProofBatch0121.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src Require extra list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE Require Parameters.

Module Qz3600.
Import Qz35dd Qz35e1 Qz359c Qz1cd1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd80 Qzd77 Qz1c13 Qz190f Qz45f Qzd7d Qz45e Qz26 Qz1e Qz7ca Qz81c Qz1d0 Qz2ea1 Qz33e3 Qz33e0 Qz3206 Qzf Qz15 Qza01 Qz1847.
Import Qz33e4 Qz3405 Qz3327 Qz3325 Qz3324 Qz18bb Qzf20 Qz819 Qzb Qz1a70 Qz18d2.
Import Qzd Qz18b3.
Import Qz1a0 Qz9b Qz2ef.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import Qz35e2 Qz35ca Qz359e Qz340b Qz1cd1 Qz130e Qz257 Qz1e3 Qza0.
Import finite_map.
Import HostMemory.

Theorem ordinary_code_from_inputs input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->protected b size) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->

under_output start (function_body guestFn_create_finish) en ->
reached Qz15.entry_call start (function_body guestFn_create_finish) en ->w2n msg+176<=w2n packet ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop protected en.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut Links Live.
destruct Live as(Reg & Cold & Cache).
assert(J:journal_code(function_body guestFn_create_finish))by(split;reflexivity).
pose proof(payment_code_publications input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut (conj Reg Links))as(New & _).
split;[exact New|].
destruct(history_publication_heap input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut Reg Links)as(Frame & Upper).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Mx.
refine(cache_after_reserved_writes start x y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)
Frame Upper _ Cold Cache).
intros world _ (Front & _ & _ & nib & K & Bound) a Lo Hi.
assert(Order:input_nibble_order start a).
{ intros q Q;rewrite K in Q;injection Q as <-;lia. }
destruct Target as(key & region & Address & Tgt & Size & Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(combine_runtime_regions x bs tx msg fence first protected region (proj1 Reg) Tgt)as Tables.
assert(Query:owned_query 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b l ->wide b l)
by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide (n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:contained_word (n2w 88)(w2n bs+80-88) a).
{ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(history_hash_word _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) wide start a M (declaration_base _ _ _ D) Root Prefix
(Base _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
(ex_intro _ _ (ex_intro _ _ (conj Prefix Cell))) _
x y hp len rv At (ex_intro _ key(conj Address Query)) Code Len Small Range Exec Cut (conj(conj Tables (proj2 Reg))Links)).
refine(ordinary_code_updates_low _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a
(path_mapped _ _ _ _ M Root) Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(ordinary_accounts_low input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia) Order).
Qed.
End Qz3600.

Module Qz3601.
Import Qz170b.
Import Qz12c Qz130e Qz2197 Qz20b0 Qzd44.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import Qz13fd.
Import Qzd80 Qze0e Qzc42 Qz1518 Qz13fc Qzd77 Qz14ff Qz257 Qz192a Qz190f Qz14fd Qz200 Qz9af Qz171a Qz1bc4 Qz1210 Qz1e Qz2ef Qz1928 Qz1d0 Qz1a8a Qz18bb Qz1723 Qz192c Qz176f Qzdff Qzd81 Qzf Qz819 Qz15 Qza01 Qz84f Qzc81 Qz1a0 Qz1c71 Qz18b3.
Open Scope N_scope.

Import Qz359e Qz359c Qz3595 Qz3214 Qz20e4 Qz1f71 Qzf58 Qz7ca Qz1cd1 Qz1e3 Qza0 Qz2c4 Qz207 Qzd9f Qz45e Qz9b Qzb Qz30f.
Local Opaque evaluate guest_table guestAst.

(* Use only the initialized workspace and the heap interval. The sponge
   below it may be overwritten, and the cache arrays may have moved. *)
Lemma ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start frame_dispatch_call s ->
(forall world hp,witness_cache_after_workspaces start world ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz359e.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub (BLg & LBo & BoArr & TxEnd & Low) Live (Reg & Cold & Cache).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).

pose proof Cache as(world & item & owner & size & _ & _ & _ & _ & Work & Place & CLive & _).
pose proof CLive as(h & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
pose proof Place as(lo & hi & _ & tab & _ & _ & _ & _ & Eq & Limit0 & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
destruct(Frame world hp Work H Max)as(Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,s)(proj1 M)eq_refl _ _ Call)as Ws.
destruct(packet_interval start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet owns world H Stop Al
(conj(N.le_refl _)Max) Dom Byte (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto))
Ws Name (fun a Bound End=>W a ltac:(lia) End) G Cold Cache)as(GroupT & ColdT & CacheT).
split;[split;[exact GroupT|]|exact(conj ColdT CacheT)].
assert(RowWords:forall items,reusable_instance_group s hp owns items ->
forall a,lookup_layout_cell bs tx msg items a ->memory t a=memory s a).
{ intros items Group a [C|[C|[C|(r & b & len & R & Seg & C)]]];unfold contained_word in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg (Apart _ _ b len Prefix Seg)).

destruct Ready as(Base & _ & Str & Ready0).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
refine(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) hp hp old fresh warm
M Cat L _ Stop (N.le_refl _) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir ps rs zs floor Lists Floors b len Piece).
unfold contained_word in C;apply W;lia.
+ intros ix IxName Ready Start b len Seg a C.
pose proof(instance_span s hp ix b len Ready Seg).
unfold contained_word in C;apply W;lia.
Qed.


Lemma ordinary_memory_dispatch input ctxt s0 k head pre s t lower v bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->reached driver head frame_dispatch_call s ->
Qzf58.driver_prefix head pre ->lower+1<=clock pre ->state_frame s=state_frame pre ->
banked_buffer_head start pre ->driver_stack_placed s ->read_memory_code s v ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz359e.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank Stack Kind Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop
D M (reached_trans _ _ _ _ _ _ Root At) _ Call Sub Bounds R).
intros world hp (Front & _) H Lim.
destruct(payment_memory_interval input ctxt s0 k head pre s t lower v hp D M U P Root At Prefix Cut Eq Bank H Lim Stack Kind Fetch Call)as(_ & Keys & W).
split;[exact Keys|intros;apply W;lia].
Qed.

Lemma ordinary_arithmetic_dispatch input ctxt s0 k s t op bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start frame_dispatch_call s ->
driver_stack_placed s ->read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz359e.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M Site Stack Ar Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop
D M Site _ Call Sub Bounds R).
intros world hp (_ & _ & (digits & Ptr & Bound) & _) H Lim.
assert(Dig:digit_workspace_before start world).
{ intros q Q;assert(q=digits) by exact(heap_fold _ digits q Ptr Q);subst q;exact Bound. }
destruct(arithmetic_interval input ctxt s0 k s t op world D M Site Ar Fetch Call Dig Stack)as(_ & Keys & _ & _ & W).
split;[exact Keys|intros;apply W;change(w2n hp<=scratchStart)in Lim;lia].
Qed.
End Qz3601.

Module Qz3602.
Import Qz21cc.
Import Qz13fc Qz14fd.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3342.
Import Qz1ce7 Qz34bf Qzd77 Qzd80 Qz170b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qza12 Qz15d0 Qz1cd5 Qz1f0b Qz30e8 Qz3595 Qz20f7 Qz1f5c Qz1314 Qz3124 Qzc46.
Import Parameters.


Import Qz35d6 Qz2cad Qz1a70 Qz18d2.
Import Qz192b.

Import Qz1bc8 Qz2192 Qz3039 Qz190f Qz200 Qz359e Qz1cd1 Qz257 Qz30f Qz1928 Qzc42 Qz15.
Local Opaque evaluate guest_table.
Lemma ordinary_blockhash start (s t:S) bs pl rows n bo arr tx log buf cell dir floor msg fence first (other:word 64->N->Prop) packet stop:
mapped start ->reached Qz15.entry_call start frame_dispatch_call s ->
driver_stack_placed s ->eval s frame_opcode_fetch=Some(ValWord(n2w 64)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->
creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz359e.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
Live s ->Live t.
Proof.
intros M0 Site (ev & rec & Fr & Small & Space & Stack) Fetch Call Sub Geo Live ((More & Cat) &
(world & item & Gaps & Place & Cache & Journal & Group) &
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(ancestor_sparse_dispatch start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Small Space Stack Bs ltac:(lia) Call)
as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->runtime_tables_owning s bs tx msg fence first X ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)).
{ intros X Covered R.
exact(payment_ancestor_registered s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)
M (conj R Cat) (fun b len B=>Covered _ _ (Sub b len B)) Geo Keys Dom Byte W). }
split;[exact(Transfer other (fun _ _ O=>O) More)|].
assert(Frame:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X).
{ intros X RT.
pose proof(join_reservations s bs tx msg fence first other X More RT)as Both.
exact(runtime_table_restriction t bs tx msg fence first _ X (fun _ _ O=>or_intror O)
(proj1(Transfer _ (fun _ _ O=>or_introl O) Both))). }
pose proof Cache as(h & Ptr & _ & _ & Low & Old).
pose proof(heap_fold s hp h H Ptr)as ->.
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
pose proof Old as(_ & (_ & Slot) & _ & Fit & Ready).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:cache_placed t world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Fit).
intros;apply W;unfold outside_ancestor;lia. }
assert(New:live_cache t world item).
{ assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low
(cache_regions_frame s t hp hp world item Old (N.le_refl _) Ws Dom Byte _))))).
intros b len a Reg C;unfold contained_word in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold outside_ancestor;lia.
- pose proof(instance_span s hp item b len Ready Seg).
pose proof(Gap b len Seg);destruct Geo as(Bl & Lb & Ba & _).
apply W;unfold outside_ancestor;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qz3602.

Module Qz3603.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import Qz13fd.
Import Qzd80 Qze0e Qzc42 Qz1518 Qz13fc Qzd77 Qz14ff Qz257 Qz192a Qz190f Qz14fd Qz200 Qz9af Qz171a Qz1bc4 Qz1210 Qz1e Qz2ef Qz1928 Qz1d0 Qz1a8a Qz18bb Qz1723 Qz192c Qz176f Qzdff Qzd81 Qzf Qz819 Qz15 Qza01 Qz84f Qzc81 Qz1a0 Qz1c71 Qz18b3.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Import Qz21cc.
Import Qz13fc Qz14fd.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3342.
Import Qz1ce7 Qz34bf Qzd77 Qzd80 Qz170b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qza12 Qz15d0 Qz1cd5 Qz1f0b Qz30e8 Qz3595 Qz20f7 Qz1f5c Qz1314 Qz3124 Qzc46.
Import Parameters.


Import Qz35d6 Qz2cad Qz1a70 Qz18d2.
Import Qz192b.

Import Qz1bc8 Qz2192 Qz3039 Qz190f Qz200 Qz359e Qz1cd1 Qz257 Qz30f Qz1928 Qzc42 Qz15.
Local Opaque evaluate guest_table.

Import Qz2e74.
Theorem ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start frame_dispatch_call s ->
(forall hp,heap_ptr_at s hp ->w2n hp<=scratchStart ->driver_stack_placed s ->driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->
w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
driver_stack_placed s ->registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros D start M0 Site Frame Call Sub End (_ & _ & _ & TxEnd & Low) Reg Stack.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(block_key_address bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
assert(RowWords:forall items,reusable_instance_group s hp owns items ->
forall a,lookup_layout_cell bs tx msg items a ->memory t a=memory s a).
{ intros items Group a [C|[C|[C|(r & b & len & R & Seg & C)]]];unfold contained_word in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg (Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold segment_apart in Far.
destruct Ready as(Base & _ & Str & Ready0).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(runtime_group_snapshot s bs tx msg fence first hp owns G H)as(os & fs & ws & _ & _ & _ & Group & Recover).
exact(Recover t hp Stop Al (conj(N.le_refl _)Max) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte (RowWords _ Group)).
- refine(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop (N.le_refl _) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir ps rs zs floor Lists Floors b len Piece).
unfold contained_word in C;apply W;lia.
+ intros ix Name Ready Start b len Seg a C.
pose proof(instance_span s hp ix b len Ready Seg).
unfold contained_word in C;apply W;lia.
Qed.

Lemma ordinary_tload input ctxt s0 k (s t:S) bs pl rows n bo arr tx log buf cell dir floor msg fence first (other:word 64->N->Prop) packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start frame_dispatch_call s ->
driver_stack_placed s ->eval s frame_opcode_fetch=Some(ValWord(n2w 92)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->
w2n(block_key_address bs)+64<=w2n bo ->creation_journal_bounds bs tx log bo arr floor ->
let Live:=Qz359e.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
Live s ->Live t.
Proof.
intros D start M0 Site (ev & rec & Fr & Small & Space & Stack) Fetch Call Sub KeyBo Geo Live ((More & Cat) &
(world & item & Gaps & Place & Cache & Journal & Group) &
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(w2n hp<=scratchStart)in Max.

pose proof Geo as(Bl & Lb & Ba & TxEnd & Floor).
assert(Lower:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;change(w2n bs<=scratchStart);lia).
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs)D Site Fetch Fr Small Space Stack Key Sk ltac:(lia) ltac:(lia) Call)as(St1 & Keys & W).


pose proof Cache as(_ & _ & _ & _ & _ & World & _).
pose proof(proj2(dispatch_witness_workspace input ctxt s0 k s world kb D Site World Key))as BeforeWorld.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->runtime_tables_owning s bs tx msg fence first X ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)).
{ intros X Covered R.

refine(ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet (w2n stop-w2n packet)
D M0 Site _ Call (fun b len B=>Covered _ _ (Sub b len B)) ltac:(lia) Geo (conj R Cat)
(ex_intro _ ev (ex_intro _ rec (conj Fr(conj Small(conj Space Stack)))))).
intros top Top Bound _;split;[exists ev,rec;exact(conj Fr(conj Small(conj Space St1)))|split;[exact Keys|]].
intros a X0 Y Z;apply W;[unfold tload_keep;lia|lia]. }
split;[exact(Transfer other (fun _ _ O=>O) More)|].
assert(Frame:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X).
{ intros X RT.
pose proof(join_reservations s bs tx msg fence first other X More RT)as Both.
exact(runtime_table_restriction t bs tx msg fence first _ X (fun _ _ O=>or_intror O)
(proj1(Transfer _ (fun _ _ O=>or_introl O) Both))). }
pose proof Cache as(h & Ptr & _ & _ & Low & Old).
pose proof(heap_fold s hp h H Ptr)as ->.
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
pose proof Old as(_ & (_ & Slot) & _ & Fit & Ready).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:cache_placed t world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Fit).
intros;apply W;unfold tload_keep;lia. }
assert(New:live_cache t world item).
{ assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low
(cache_regions_frame s t hp hp world item Old (N.le_refl _) Ws Dom Byte _))))).
intros b len a Reg C;unfold contained_word in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold tload_keep;lia.
- pose proof(instance_span s hp item b len Ready Seg).
pose proof(Gap b len Seg).
apply W;unfold tload_keep;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qz3603.

Module Qz3604.
Import Qz3553 Qz1a98.
Import Qz35cf Qz3346.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21d1 Qz2083 Qz21c9 Qzd Qzb Qz202 Qz274 Qz206 Qz207 Qz203 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz2ef Qzeb Qz8a Qz26ce Qz1d0 Qza0 Qzf Qz6f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f71 Qz2ea5 Qz2ea6 Qz354f Qz2861 Qz202 Qz47c Qz47d Qz208a Qz309f Qz15 Qz1e3.
Import SourceSemantics Parameters.


Import Qz17ec Qzf5c Qz33d Qz13e3 Qz13d3 Qz1928 Qzf0e Qzd9f Qz2068 Qz7ca Qz3550.


Import Qz3551 Qz3552 Qz12c Qz483.
Lemma timed_ordinary_finish_stack input ctxt s0 k cut head(mid ep b en z:state 64 HostMemory.HostMemory) r L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz15.entry_call start(cut+1) ->saved_pair_words Qz15.entry_call start(cut+1) ->
clean_residuals start cut ->mapped head ->reached Qz15.entry_call start driver head ->
reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->cut+1<=clock b ->
payment_origin L head mid cut ->
(forall u,live_history L head u ->enters_loop frame_guard u=true ->cut+1<=clock u ->banked_buffer_head start u) ->
evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz33d.finish_body en ->
evaluate(Qz33d.finish_body,en)=(r,z) ->
reached frame_finish_select mid child_arm ep ->reached child_arm ep Qz33d.finish_body en ->cut+1<=clock z ->
driver_stack_placed z /\exists child rec parent prev,ordinary_parent_layout en child rec parent prev.

Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body Path Visit End.
exact(timed_history_finish_stack input ctxt s0 k cut head mid ep b en z r L D Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body).
Qed.
End Qz3604.

Module Qz3605.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21d1 Qz2083 Qz21c9 Qzd Qzb Qz202 Qz274 Qz206 Qz207 Qz203 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz2ef Qzeb Qz8a Qz26ce Qz1d0 Qza0 Qzf Qz6f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f71 Qz476 Qz13e3 Qz11ad Qz357 Qz2ea5 Qz953 Qz47c Qz47d Qz202 Qza1 Qz2861.


Import Qz9e8 Qz35bf.
Lemma returning_child_clock {F}(head mid ep b last:state 64 F) rv:
mapped head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head frame_finish_select mid ->evaluate(frame_finish_select,mid)=(None,b) ->
evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
clock last+1<=clock b.
Proof.
intros M Driver Hit Run Epi Arm.
destruct(reached_finish_selection head mid (proj1 M) Hit)as(x & Past & On & Sel).
set(z:=leave_local (dec_clock x)b(strlit "done")).
assert(Step:evaluate(frame_iteration,dec_clock x)=(None,z)).
{ unfold z.
change frame_iteration with (Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite (evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(frame_step_select,?st)]=>change(evaluate(frame_step_select,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite (proj2 (bool_decide_spec _) eq_refl);reflexivity.
}
pose proof(keeps_local_sound(strlit "go") (frame_step_select,before_selection(dec_clock x)) ltac:(vm_compute;reflexivity) _ _ Sel (or_introl eq_refl))as K1.
pose proof(keeps_local_sound(strlit "go") (Qz47d.epilogue_call,mid) ltac:(vm_compute;reflexivity) _ _ Epi (or_introl eq_refl))as K2.
pose proof(keeps_local_sound(strlit "go") (child_arm,ep) ltac:(vm_compute;reflexivity) _ _ Arm (or_introl eq_refl))as K3.

assert(G:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold z,leave_local;cbn [set_locals locals];rewrite res_var_lookup;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(set_var_key(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go") ltac:(discriminate)). }
assert(Guard:eval z frame_guard=eval x frame_guard)by(unfold frame_guard;cbn[eval];now rewrite G).

destruct(frame_loop_enter _ On)as(w & Test & NZ & Cl).
assert(Path:reached driver head frame_loop z).
{ eapply reached_child;[exact(buffer_prefix_reached head x Past)|apply(while_next_run _ _ _ w None z Test NZ Cl Step (or_introl eq_refl))]. }
rewrite Test in Guard.
assert(Pos:clock z<>0).
{ intro Zero.
assert(Timeout:evaluate(frame_loop,z)=(Some panSem.TimeOut,empty_locals z)).
{ unfold frame_loop;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
cbn[negb];rewrite Zero;reflexivity. }
pose proof(reached_timeout_propagates _ _ _ _ Path _ Timeout)as No;rewrite Driver in No;discriminate. }
pose proof(reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ w Guard NZ Pos))as Next.
pose proof(inner_exit_after_outer _ _ _ _ Next)as Bound.
destruct(evaluate(frame_iteration,dec_clock z))as[r t]eqn:It;rewrite Driver in Bound;cbn[snd]in Bound.
pose proof(evaluate_clock _ _ _ _ It)as Time;change(clock t<=clock z-1)in Time.
change(clock last+1<=clock z);lia.
Qed.
End Qz3605.

Module Qz3606.
Import Qz35c4 Qz190f Qzd77 Qzd80 Qzd7d.
Import Qz35ce Qz35cf Qz2068.
Import Qz30f.
Import Qzb Qzf.
Import Qz200 Qz206 Qz1d0 Qz2ef.
Import Qz361.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qz257 Qz19b5 Qz280 Qz2d0 Qzd9f Qz1e Qz2c4 Qzeb Qz1928 Qza0 Qz2ea6 Qz1a8b Qz13fd Qz19b1 Qz18bb Qz18c0 Qz2de Qzf Qz6f Qz1a0 Qzdfe Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import HostMemory.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35be.
Import Qz47d Qz1a9a Qz1989 Qz474 Qz47c Qz47e Qz35c1 Qz34d Qz2db5.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import Qz18b7 Qz47c Qzd Qz2064 Qz2e8 Qzf0d Qz33d Qz483 Qz1e Qz2ef Qz8a Qz1928 Qz1d0 Qza0 Qz2ea6 Qz303f Qz13fd Qz18bb Qz18c0 Qzf Qz480 Qzc7 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz34f4.
Import Qz35c9 Qz33d Qz136 Qzd9f Qz377.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Lemma ordinary_cached_catch (s t:S):
mapped s ->evaluate(child_catch,s)=(None,t) ->G s ->driver_stack_placed s ->G t.
Proof.
intros Ms Run Gs (ev & rec & Fr & Low & Gap & Ez & Cz & Bz & Sz).
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Me:mapped en)by exact Ms.
destruct(move s en eq_refl Gs)as(Re & Cold & Cache).
apply(move u (set_locals(locals s)u) eq_refl).
destruct(exception_catalog_footprint en u ev rec err rv Me Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en u hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+ refine(registered_table_heap_frame en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(packet_cache_open start en u hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (exception_fn,en) (proj1 Me) eq_refl _ _ Body) Cold Cache).
Qed.

Definition ordinary_finish_body (ep:S):=
forall en r z,reached child_arm ep finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) finish_body en ->state_frame en=state_frame ep ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->G z /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed z).

Definition ordinary_finish_sites (ep:S):=
forall en r z,reached child_arm ep finish_body en ->
child_run child_invoke (set_var(strlit "err2")(ValWord(n2w 0))ep) finish_body en ->state_frame en=state_frame ep ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->G en ->
((exists kid rec parent prev,ordinary_parent_layout en kid rec parent prev /\
ordinary_row_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) \/
( empty_word en /\
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) /\
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en)) /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed z).

Lemma ordinary_body_from_sites (ep:S):
(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped ep ->ordinary_finish_sites ep ->ordinary_finish_body ep.
Proof.
intros Base Bounds M Sites en r z Hit Edge Eq Run Flow Cut Ge.
destruct(Sites en r z Hit Edge Eq Run Flow Cut Ge)as(Site & Raised).
split;[|exact Raised].
pose proof(path_mapped _ _ _ _ M Hit)as Men.
assert(Ready:empty_word en /\
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) /\
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en).
{ destruct Site as[(kid & rec & parent & prev & Layout & Rows)|Direct];[|exact Direct].
pose proof Layout as((rd & cp & hp & ew & base & sp & cap & fp & _ & _ & Ac & Cur & Par & _ & Fc & Fp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ew & _) & _).
split;[exists ew;exact Ew|split].
- exists kid,rec,parent;auto.
- exact(ordinary_writers_from_rows start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
en kid rec parent prev Base Bounds Room Layout Rows). }
destruct Ready as(Empty & Frames & Calls).
exact(ordinary_finish_effects start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room en z r Men Empty Frames
(ordinary_writers_from_heavy start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room en Men Empty Frames Calls) Run Flow Cut Ge).
Qed.
Lemma ordinary_child_arm ep t:
mapped ep ->evaluate(child_arm,ep)=(None,t) ->lower<=clock t ->
G ep ->ordinary_finish_body ep ->G t.
Proof.
intros M Arm Cut Gp Body.
destruct(step_decl_path _ _ _ _ _ _ _ _ (reached_root child_arm ep) Arm)as(v & u & [= <-] & Invoke & Run & ->).
destruct(normal_finish_invocation_timed _ _ _ _ (proj1 (path_mapped _ _ _ _ M Invoke)) Invoke Run)as(en & Here & Edge & Entry & Out).
change(state_frame en=state_frame ep)in Entry.
assert(Ge:G en).
{ exact(move ep en Entry Gp). }
change(lower<=clock u)in Cut.
destruct Out as[(rv & z & Ret & Exit & Time)|(exn & z & Throw & (h & last & Caught & H & Err & Hand & End) & Time)].
- exact(move z (leave_local ep u(strlit "err2")) Exit (proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia) Ge))).
- apply(move last (leave_local ep u(strlit "err2")) End).
destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia) Ge)as(Gz & Stack).
exact(ordinary_cached_catch h last (path_mapped _ _ _ _ M Caught) Hand
(move z h H Gz) (registered_stack_frame z h H (Stack exn eq_refl))).
Qed.
End Driver.
End Qz3606.

Module Qz3607.
Import Qz1a98 Qz3604.

Import Qz35cf Qz3346.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21d1 Qz2083 Qz21c9 Qzd Qzb Qz202 Qz274 Qz206 Qz207 Qz203 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz2ef Qzeb Qz8a Qz26ce Qz1d0 Qza0 Qzf Qz6f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f71 Qz2ea5 Qz2ea6 Qz354f Qz2861 Qz202 Qz47c Qz47d Qz208a Qz309f Qz15 Qz1e3.
Import SourceSemantics Parameters.


Import Qz17ec Qzf5c Qz33d Qz13e3 Qz13d3 Qz1928 Qzf0e Qzd9f Qz2068 Qz7ca Qz3550.


Import Qz3551 Qz3552 Qz12c Qz483.

Import Qz3605 Qz3606 Qz359e Qz9e8.
Section Driver.
Variables (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G start:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma ordinary_returning_sites input ctxt s0 k cut head(mid ep b last:state 64 HostMemory.HostMemory) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz15.entry_call start(cut+1) ->saved_pair_words Qz15.entry_call start(cut+1) ->
clean_residuals start cut ->mapped head ->reached Qz15.entry_call start driver head ->
evaluate(driver,head)=(Some(panSem.Return rv),last) ->cut<=clock last ->
reached driver head frame_finish_select mid ->has_word mid(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,mid)=(None,b) ->payment_origin (G start) head mid cut ->
(forall u,live_history (G start) head u ->enters_loop frame_guard u=true ->cut+1<=clock u ->banked_buffer_head start u) ->
evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->evaluate(child_arm,ep)=(None,b) ->
reached frame_finish_select mid child_arm ep ->
(forall en r z,reached child_arm ep Qz33d.finish_body en ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz33d.finish_body en ->
state_frame en=state_frame ep ->evaluate(Qz33d.finish_body,en)=(r,z) ->
finish_or_error r ->cut+1<=clock z ->G start en ->driver_stack_placed z ->
forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->
ordinary_row_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) ->
ordinary_finish_sites start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep.
Proof.
intros D start Layout U P Clean M Root Driver Time Hit Done Run Origin Heads Epi Arm Path Rows en r z Visit Edge Frame Body Exit Low Live.
pose proof(returning_child_clock head mid ep b last rv M Driver Hit Run Epi Arm)as Extra.
pose proof(inner_exit_after_outer _ _ _ _ Visit)as End;rewrite Arm,Body in End;cbn[snd]in End.
destruct(timed_ordinary_finish_stack input ctxt s0 k cut head mid ep b en z r (G start) D Layout U P Clean M Root Hit Done Run
ltac:(lia) Origin Heads Epi Arm Edge Body Path Visit ltac:(lia))as(Stack & child & rec & parent & prev & Facts).
split;[left|intros;exact Stack].
exists child,rec,parent,prev;split;[exact Facts|exact(Rows en r z Visit Edge Frame Body Exit ltac:(lia) Live Stack child rec parent prev Facts)].
Qed.
End Driver.
End Qz3607.

Module Qz3608.
Import Qz35f7 Qz2ec5 Qz338d Qz3302 Qz7cd Qz45f Qz13d6 Qz3043 Qz3038.
Import Qz35fa Qz30e1 Qz35bd.
Import Qz2eee.
Import Qz35c0 Qz33c8 Qz3020.
Import Qz35fb Qz13e3 Qz2e9a Qz136.
Import Qz35fc Qz2faa Qz1518 Qz9b.
Import Qz35fe.
Import Qz35f6.
Import Qz35ff Qz2448.
Import Qz3600 Qz3206 Qz1847 Qz45e.
Import Qz1e3.
Import Qz3601 Qz3602 Qz3603 Qz20b0 Qz20af Qz20e4 BBCopy Qz1429 Qza01.
Import Qz3552.
Import Qz3607 Qz35cf Qz32e0 Qz7ca Qz1f71 Qz207 Qz70 Qz483 Qz47c.
Import SourceSemantics.
Import Qz35c4 Qz190f Qzd77 Qzd80 Qzd7d.
Import Qz359b Qz30e2.
Import Qz3606.
Import Qz30f.
Import Qzb Qzf.
Import Qz200 Qz206 Qz1d0 Qz2ef.
Import Qz361.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qz257 Qz19b5 Qz280 Qz2d0 Qzd9f Qz1e Qz2c4 Qzeb Qz1928 Qza0 Qz2ea6 Qz1a8b Qz13fd Qz19b1 Qz18bb Qz18c0 Qz2de Qzf Qz6f Qz1a0 Qzdfe Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import HostMemory.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35be.
Import Qz47d Qz1a9a Qz1989 Qz474 Qz47c Qz47e Qz35c1 Qz34d Qz2db5.
Import Qzd80 Qz18b7 Qzd77 Qzd Qz190f Qzd7d Qz174c Qz17d2 Qz1935 Qz1e Qz2ef Qz95a Qz30f Qz1d0 Qz2b8d Qz3316 Qz32f6 Qz32f7 Qz3212 Qz1a95 Qz18bb Qz18c0 Qzf Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.
Import Qz35c2 Qz3599 Qz35c3 Qz3318.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_inputs (s:S) :=
(forall u,live_history G s u ->enters_loop frame_guard u=true ->lower+1<=clock u ->banked_buffer_head start u) /\
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin G s a lower ->G a ->
(forall q args x ls rt v z,reached Qz47d.epilogue_call a q x ->
calls_here q(strlit "state_restore")args ->
Qz1d0.entry_call x(strlit "state_restore")args (function_body guestFn_state_restore) ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(function_body guestFn_state_restore,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->state_frame call=state_frame a ->G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
((caller_table_links a /\history_read_limit a dir (w2n tx) /\
exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) \/
(caller_table_links call /\history_read_limit call dir (w2n tx) /\cache_journal_clear call bs arr tx log /\
exists address,floored_live call bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)))) /\
(forall ep,evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->
(forall en r z,reached child_arm ep Qz33d.finish_body en ->
child_run child_invoke(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz33d.finish_body en ->
state_frame en=state_frame ep ->evaluate(Qz33d.finish_body,en)=(r,z) ->
finish_or_error r ->lower+1<=clock z ->G en ->driver_stack_placed z ->
forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->
ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(fun _=>True) en))) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->driver_stack_placed a ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
payment_origin G s a lower ->G a ->
history_dispatch_edge G s a b lower ->
forall pre,Qzf58.driver_prefix s pre ->live_history G s pre ->enters_loop frame_guard pre=true ->
lower+1+1<=clock pre ->state_frame a=state_frame pre ->
(List.In(w2n op)packet_writers ->
ordinary_storage_entry start s pre bs pl rows n bo arr tx log buf dir msg fence first owns G) /\
((w2n op=60 \/List.In(w2n op)log_bytes \/List.In(w2n op)packet_ranges) ->payment_meter pre)).

Lemma ordinary_cache_from_inputs (s:S) input ctxt s0 k last rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
under_output start driver s ->(forall p x,reached driver s p x ->creation_journal_names x log) ->
mapped start ->payment_seeds start lower ->reached Qz15.entry_call start driver s ->
evaluate(driver,s)=(Some(panSem.Return rv),last) ->lower<=clock last ->
mapped s ->(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
w2n(block_key_address bs)+64<=w2n log ->w2n(block_key_address bs)+64<=w2n bo ->creation_journal_bounds bs tx log bo arr floor ->ordinary_cache_inputs s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros Decl Eq U P Nib Sponge Pl Out Names M0 Seeds Root Driver TimeLast M Base KeyLog KeyBo Bounds (Heads & Branches & Other).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & (_ & _ & DestructReady & _ & _ & StoreReady & _) & Launch & Layout & Clean).
assert(U1:unpaired_releases_from Qz15.entry_call start (lower+1)).
{ intros p st f args body ls sh Full Hit Here Enter Tick;exact(U p st f args body ls sh Full Hit Here Enter ltac:(lia)). }
assert(P1:saved_pair_words Qz15.entry_call start (lower+1)).
{ intros tag st scratch frame Hit Tick;exact(P tag st scratch frame Hit ltac:(lia)). }
apply(ordinary_cache_split start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s M).
split.
2:{ intros a b op At Fetch No Body Cut Edge Origin Ga.
pose proof Origin as(pre & Past & On & Time & Same & Hist).
pose proof(banked_stack_frame start pre a (Heads pre Hist On Time)(eq_sym Same))as Stack.
assert(NP:~priced_stack_at a op)by(intro Test;exact(No(conj Test Stack))).
subst start.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(classic(read_arithmetic op))as[Ar|NotAr].
{ exact(ordinary_arithmetic_dispatch input ctxt s0 k a b op bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Ar Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(ordinary_blockhash _ a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
M0 Site Stack Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(ordinary_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Fetch Body (fun x len X=>Base x len(or_introl X)) KeyBo Bounds Ga). }
pose proof(pending_read_byte a op NotAr Hash Temp NP)as Cases.
pose proof(returning_dispatch_time _ s a b lower Edge)as High.
pose proof Edge as(q & pc & Prefix & History & OnQ & Iter & Again & Extra & SameQ & Pc & NC).
assert(EqQ:state_frame a=state_frame q)by(rewrite SameQ;reflexivity).
assert(HQ:lower+1+1<=clock q).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Bound;change(clock b<=clock q-1)in Bound;lia. }
assert(TimeQ:lower+1<=clock q)by lia.
destruct(Other a b op At Fetch NP Stack Body Cut Origin Ga Edge q Prefix History OnQ HQ EqQ)as(Entry & Meter).
pose proof(fun H=>payment_dispatch_ranges _ a q (proj1 M0) Site EqQ (Meter H))as Metered.
destruct(classic(List.In(w2n op)packet_writers))as[Writer|Reader].
{ pose proof(Entry Writer)as PreData.
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a q (eq_sym EqQ) Ga)as Pre.
pose proof PreData as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof(covered_incl q _ _ _ _ _ Incl Cover)as Covered.
pose proof(ordinary_account_entries _ s q bs pl rows n bo arr tx log buf dir msg fence first owns _
Prefix Pre Active Query (proj1(proj1 Pre)) Covered)as(Self & Balance).
assert(AtLog:ordinary_log_entry (set_clock k s0) q bs tx msg fence first dir).
{ pose proof Active as(_ & (Full & Pack & Owner & _) & _).
pose proof(consumer_arenas _ q frame_loop lower M0 (Qz45f.declaration_base guestAst _ s0 Decl) U P eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached s q Prefix)) ltac:(lia))as Arena.
refine(conj(proj1 Self)(conj Full(conj Pack(conj Owner(conj Arena(conj(covered_limit _ _ _ _ _ Covered) _)))))).
intros ev rec tail Chain.
exact(proj1(proj2(proj2(Storage ev rec tail Chain)))
(proj2(proj1(packet_owner_reserved _ q bs tx msg fence first Full Pack Owner)) ev rec tail Chain)). }
destruct(N.eq_dec(w2n op)71)as[IsSelf|OtherByte].
{ destruct(Self)as(Links & Target).
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsSelf in Fetch.
destruct Out as(out & Init & Head).
exact(ordinary_self_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room (Heads q History OnQ TimeQ) EqQ Links Target Fetch Body Cut Ga). }
destruct(classic(w2n op=60 \/(w2n op=49 \/w2n op=63 \/w2n op=59)))as[IsBalance|NotBalance].
{ destruct Out as(out & Init & Head).
exact(ordinary_balance_dispatch input ctxt s0 k lower q a b (w2n op) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room EqQ Balance (Heads q History OnQ TimeQ) (fun Eq=>proj1(Metered(or_introl Eq))) IsBalance Fetch Body Cut Ga). }
destruct(N.eq_dec(w2n op)93)as[TempStore|NotTempStore].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite TempStore in Fetch.
exact(ordinary_tstore_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl M0 Site Bounds KeyLog (Names _ _ At) Base Room EqQ (proj1 Self)
(Heads q History OnQ TimeQ) Fetch Body Cut Ga). }
destruct(classic(List.In(w2n op)log_bytes))as[IsLog|NotLog].
{ pose proof(proj1(Metered(or_intror(or_introl IsLog))))as Ready.
assert(BK:w2n bs+80<=w2n(block_key_address bs)).
{ pose proof(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
apply block_key_above_record;lia. }
exact(ordinary_log_dispatch _ q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op lower
M0 Site IsLog EqQ (Heads q History OnQ TimeQ) AtLog Ready Stack Owned Room BK Fetch Body Cut Ga). }
assert(IsStorage:(w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)launch_bytes).
{ destruct(classic(w2n op=84 \/w2n op=85 \/w2n op=255))as[Is|Outside];[now left|right].
refine(packet_switch_byte _ Writer _ NotLog _);[|tauto].
unfold stationary_writer;cbn[List.In];intuition congruence. }
pose proof(history_dispatch_ready _ s a b _ lower op 85 (store_memory (lower+1)) Root Heads StoreReady
Edge At Fetch NP Writer Body)as Writes.
pose proof(history_dispatch_ready _ s a b _ lower op 255 destruct_fields Root Heads DestructReady
Edge At Fetch NP Writer Body)as Fields.
destruct Out as(out & Init & Head).
refine(ordinary_storage_dispatch input ctxt s0 k (lower+1) s q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op
Decl M0 Site U1 P1 (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) Nib Sponge Pl Bounds KeyLog Base Room
Prefix OnQ HQ EqQ Stack IsStorage _ Writes Fields Fetch Body High PreData Ga).
intros Byte Tables Linked.
refine(ordinary_launch_pins input ctxt s0 k lower s q a b bs pl rows n bo arr tx log buf msg fence first owns _ op
Decl Root U1 P1 Query Launch (fun p len R=>Base p len(or_introl R)) Prefix OnQ _ Pre Active Storage
Site Fetch Body NP Writer Byte (proj1(proj1 Pre)) Tables Linked).
exists pc;refine(conj Iter(conj Again(conj _ (conj SameQ(conj Pc NC)))));lia. }
assert(Kind:read_memory_code a(w2n op)).
{ unfold read_memory_code.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(Metered(or_intror(or_intror Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
exact(ordinary_memory_dispatch input ctxt s0 k s pre a b lower (w2n op) bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 U P Root At Past Time Same (Heads pre Hist On Time) Stack Kind Fetch Body (fun x len X=>Base x len(or_introl X)) Bounds Ga). }
intros a b At D E Cut Origin Ga.
destruct(Branches a b At D E Cut Origin Ga)as(Replay & Child).
split.
2:{ intros ep Epi Kind Path Arm Ge.
pose proof(Child ep Epi Kind Path Arm Ge)as Rows.
assert(Sites:ordinary_finish_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep).
{ subst start.
refine(ordinary_returning_sites bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower
s a ep b last rv Decl Layout U1 P1 Clean M Root Driver TimeLast At D E Origin Heads Epi Arm Path _).
intros en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as Here.
refine(ordinary_rows_resolve (set_clock k s0) lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns _ en
(path_mapped _ _ _ _ M Here) (Rows en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts) _).
intros call Reach _.
pose proof(reached_trans _ _ _ _ _ _ Here Reach)as Site.
destruct Out as(out & Init & Head).
pose proof Bounds as(BL & LB & BA & AT & AF).
exact(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P Nib Sponge Pl ltac:(lia) ltac:(lia) Base ltac:(lia) Bounds (Names _ _ Site)
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head Site)))
(reached_trans _ _ _ _ _ _ Root Site) Room). }
exact(ordinary_child_arm start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep b (path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Path) Arm Cut Ge
(ordinary_body_from_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep
Base Bounds
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Path) Sites)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same Gc.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) (reached_trans _ _ _ _ _ _ (done_epilogue_site a D) Hit))as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
refine(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Room call z v Ms Base Bounds Ev Gc _).
intro Ne.
destruct(Replay q args x ls rt v z Hit Here Enter Ev Time Same Gc Ne)as[(L & Lim & frames & Head)|Direct];[|exact Direct].
exact(ordinary_replay_at_entry a call bs pl rows n bo arr tx log buf msg fence first frames dir Same L Lim Head).
Qed.
End Driver.
End Qz3608.

Module Qz3609.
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
Import Qzd80 Qz18b7 Qz1a82 Qz231f Qzd77 Qz12c Qz47c Qz47d Qzb Qz190f Qz477 Qz33d Qz474 Qz18e Qz206 Qz207 Qz36a Qz483 Qz70 Qz1e Qz2c4 Qz2ef Qz1928 Qz1d0 Qza0 Qz3313 Qz331f Qz3302 Qz3323 Qz2ea6 Qz3212 Qz2ea3 Qz3217 Qz2ea5 Qz308b Qz31a3 Qz30e2 Qz18bb Qz1e3 Qzf Qz819 Qz18b3.
Import Qz3324 Qz3325 Qz15 Qz45e Qzd7d.
Import Qz3327.
Import Qz3322 Qz2ec7 Qz1ba7 Qz1b21 Qz136.
Import Qz2ea1 Qz247e Qza14 Qz1a70 Qzf20 Qz9b Qzdfe Qzd9f Qzd.
Import Qz332d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Import Qz1f71 Qz31a2 Qz334d.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Lemma ordinary_parent_success (start x a ep en z:state 64 HostMemory.HostMemory) r lower:
mapped x ->mapped en ->banked_buffer_head start x ->
payment_packet start bs tx msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
state_frame a=state_frame x ->evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->state_frame en=state_frame ep ->epilogue_protected x en ->
payment_finish_frames en bs tx msg fence first ->G en ->
owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
evaluate(Qz33d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(history_setter_heap bs arr tx msg fence first) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower.
Proof.
intros Mx Me Bank Packet Storage Links Geo Same Epi Kind Entry High Frames Gn Owned Room Cover Run Flow Time Heap Cells.
destruct(selected_parent start x ep en Bank Kind Entry High)
as(child & rec & parent & prev & kind & pm & rest & Chain & _).
pose proof(Storage child rec _ Chain)as Head.
refine(history_success_from_head start x a ep en z child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r
Frames (proj2 Gn) Mx Bank Chain Packet Links Geo Head Same Epi Entry
Me
(proj1(proj1 Gn)) Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
assert(Gu:G u).
{ refine(conj(registered_table_heap_frame en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me (proj1 Gn) Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
destruct(Heap u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move & Keep).
pose proof(Cells u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->history_order u w).
{ intros w Bound.
destruct Bank as(ev & slot & tail & root & stack & Ex & _).
destruct(proj1 Ex)as(_ & _ & _ & base & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & _).
destruct Cursor as(sp & Ptr & Limit0).
rewrite (proj1(proj2 High)) in Ptr by(cbn;tauto).
rewrite S0 in Ptr;injection Ptr as <-.
exists fp,top;split;[rewrite FpStep,(proj1(proj2 High)) by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High)) by(cbn;tauto);exact S0|lia]. }
split;[intros w Bound _;exact(proj2(Preserve w ltac:(lia)(Order w Bound)))|].
split;[exact(proj1(Preserve rec LowRec (Order rec(N.le_refl _))))|split].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p q I base size Rel w Cell.
destruct Reserve as(O & R & Seg).
destruct(Seg p q I base size Rel)as(Held & Above).
refine(Keep O (Pass O R) base size w Held _ Cell).
destruct Geo as(_ & _ & _ & Tx & _).
destruct R as(h & os & fs & ws0 & _ & _ & _ & _ & TF & FM & _);lia.
Qed.
End Driver.
End Qz3609.

Module Qz360a.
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
Import Qzd80 Qz1b7f Qz1c6d Qz276c Qz2947 Qz2948 Qz1f71 Qzd77 Qz12c Qz47d Qzb Qz190f Qz13eb Qz477 Qz33d Qz18e Qz136 Qz1b20 Qz36a Qzd9f Qz483 Qz1e Qz13b8 Qz1c6b Qz1d0 Qza0 Qz331f Qz3321 Qz31a2 Qz2ec5 Qz308b Qz3098 Qz308a Qz2ec7 Qz3072 Qz309f Qz3062 Qz30e2 Qz980 Qz1ba7 Qzf20 Qzf Qz352 Qz981 Qz1b1f Qz18b3 Qz9b.
Import Qz1c6e Qzef0.
Import Qz231f Qz1a82 Qz474 Qz31a3 Qz2262 Qz21cc Qz1cd5 Qz1b21 Qz1f6e Qz2068.
Import HostMemory.
Open Scope N_scope.
Import ListNotations.
Import Qz1b2a.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Lemma parent_cache_after (start x ep en:S) bs pl rows n bo arr tx log buf msg fence first child rec parent prev:
banked_buffer_head start x ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame en=state_frame ep ->epilogue_protected x en ->
payment_packet start bs tx msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
finish_entry_facts en child rec parent prev ->
(forall w q,live_cache x w q ->live_cache en w q) ->
forall mid:S,(forall a,w2n child+280<=w2n a ->memory mid a=memory en a) ->
(forall w q,live_cache mid w q ->live_cache en w q) ->
forall previous,packet_cache_gap msg mid [(parent,previous)].
Proof.
intros Bank Kind Entry High (Full & Floor & Own & Order) Storage Facts Carry mid Words Back previous.
destruct(selected_parent start x ep en Bank Kind Entry High)
as(kid & slot & pr & last & tag & pm & tail & Chain & _ & _ & _ & _ & _ & Ahead & Fr & _ & Child & Key & Saved & _).
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Kid & K & S0 & _).
unfold active_child in Child;rewrite Kid in Child;injection Child as <-.
rewrite K in Key;injection Key as <-;rewrite S0 in Saved;injection Saved as <-.
destruct(Storage child rec _ Chain)as((ws & item & _ & _ & Cache & _) & _ & Gap & _).
pose proof(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own)) child rec _ Chain)as All.
destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent last (or_introl eq_refl))as Before.
intros w q Curr p r [Eq|[]] b len Alloc;injection Eq as <- <-.
destruct(live_cache_unique en ws item w q (Carry ws item Cache) (Back w q Curr))as[-> ->].
refine(Gap All ws item Cache parent last (or_intror(or_introl eq_refl)) b len _).
refine(packet_headers_preserved x mid parent last Fr Before _ b len Alloc).
intros a A Low.
destruct Cache as(hp & H & _).
destruct(active_cell_classify x parent last hp a (full_pair x parent last Before) Fr H A)as[Low0|[Older _]];[lia|].
exact(eq_trans(Words a ltac:(lia))(proj1 High a Low)).
Qed.
End Qz360a.

Module Qz360b.
Import Qz3342.
Import Qz35c5 Qz35c6 Qz3306 Qz331b Qz1d8a Qz331c Qz1029.
Import Qz35e6 Qz3313 Qz3347 Qz2ea4 Qz2ea3 Qzf1f Qz18b7 Qz2068.
Import Qz3608 Qz36a.
Import Qz35f7 Qz2ec5 Qz338d Qz3302 Qz7cd Qz45f Qz13d6 Qz3043 Qz3038.
Import Qz35fa Qz30e1 Qz35bd.
Import Qz2eee.
Import Qz35c0 Qz33c8 Qz3020.
Import Qz35fb Qz13e3 Qz2e9a Qz136.
Import Qz35fc Qz2faa Qz1518 Qz9b.
Import Qz35fe.
Import Qz35f6.
Import Qz35ff Qz2448.
Import Qz3600 Qz3206 Qz1847 Qz45e.
Import Qz1e3.
Import Qz3601 Qz3602 Qz3603 Qz20b0 Qz20af Qz20e4 BBCopy Qz1429 Qza01.
Import Qz3552.
Import Qz3607 Qz35cf Qz32e0 Qz7ca Qz1f71 Qz207 Qz70 Qz483 Qz47c.
Import SourceSemantics.
Import Qz35c4 Qz190f Qzd77 Qzd80 Qzd7d.
Import Qz359b Qz30e2.
Import Qz3606.
Import Qz30f.
Import Qzb Qzf.
Import Qz200 Qz206 Qz1d0 Qz2ef.
Import Qz361.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qz257 Qz19b5 Qz280 Qz2d0 Qzd9f Qz1e Qz2c4 Qzeb Qz1928 Qza0 Qz2ea6 Qz1a8b Qz13fd Qz19b1 Qz18bb Qz18c0 Qz2de Qzf Qz6f Qz1a0 Qzdfe Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import HostMemory.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35be.
Import Qz47d Qz1a9a Qz1989 Qz474 Qz47c Qz47e Qz35c1 Qz34d Qz2db5.
Import Qzd80 Qz18b7 Qzd77 Qzd Qz190f Qzd7d Qz174c Qz17d2 Qz1935 Qz1e Qz2ef Qz95a Qz30f Qz1d0 Qz2b8d Qz3316 Qz32f6 Qz32f7 Qz3212 Qz1a95 Qz18bb Qz18c0 Qzf Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.
Import Qz35c2 Qz3599 Qz35c3 Qz3318.
Import Qz334d Qz332d Qz1a82.
Import Qza01.
Import Qz3609 Qz331f.
Import Qz360a Qz35e3 Qz1cd5.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

(* A single active-head invariant suffices both for dispatch and for
   replay of the journal at an epilogue with a changed snapshot. *)
Definition ordinary_head_inputs (s:S) :=
(forall u,live_history G s u ->enters_loop frame_guard u=true ->lower+1<=clock u ->
ordinary_storage_entry start s u bs pl rows n bo arr tx log buf dir msg fence first owns G) /\
payment_meter_origin s (lower+1) G.

Lemma ordinary_head_adapter s:mapped s ->creation_journal_bounds bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
(forall en,reached driver s Qz33d.finish_body en ->history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells) ->
(forall en,reached driver s Qz33d.finish_body en ->history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(history_setter_heap bs arr tx msg fence first)) ->
(forall en,reached driver s Qz33d.finish_body en ->history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(ordinary_setter_low start bs)) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
ordinary_head_inputs s ->
ordinary_cache_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M Bounds Owned Room Publish Heap LowKeep Base InputGap (Heads & Meter).
split.
{ intros u Hist On Cut;exact(proj1(proj1(proj1(Heads u Hist On Cut)))). }
split.
2:{ intros a b op At Fetch NP Stack Body Cut Origin Ga Edge pre Prefix Hist On Time Same.
split;[intro;exact(Heads pre Hist On ltac:(lia))|].
intros Kind;apply(Meter pre Prefix On Time Hist a op Same At Fetch);tauto. }
intros a b At D E Cut Origin Ga.
pose proof Origin as(pre & Prefix & On & Tick & Eq & Hist).
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre (eq_sym Eq) Ga)as Pre.
destruct(Heads pre Hist On Tick)as(Active & Storage & Query & sel & Cover & Clear & Incl).
pose proof Active as(((ev & rec & tail & root & stack & X & Nest & Spill & _) & _) & _ & _ & Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_ & _ & _ & _ & _ & _ & Caller & _).
pose proof(proj1 X)as(EvHead & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
split.
2:{ intros ep Epi Kind Path Arm Ge en r z Here Edge Entry Run Flow End Gn Stack child slot parent prev Layout.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Data.
pose proof(caller_table_links_frame pre a Eq Caller)as Ca.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Bounds Ca Data Epi)as(Links & Protected & _).
pose proof(caller_table_links_frame ep en Entry Links)as Cen.
pose proof(payment_finish_head start pre a ep en bs tx msg fence first (proj1 Ma) Eq (proj1(proj1 Active))
(payment_active_key bs tx msg fence first pre (proj2(proj1 Active))) Epi Kind Entry Protected)as Frames.
assert(Child:child_message_links en child msg).
{ destruct(Journal Prefix Pre a Eq)as(_ & _ & _ & _ & Warm & _ & _).
destruct Warm as(kid & idx & aa & ak & Fc & _ & _ & (Ev & _) & _ & _ & L).
pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
unfold active_child in Ev.
change(FLOOKUP(globals(state_frame en))(strlit "ev")=Some(ValWord child))in Act;rewrite Entry in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 Protected))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as <-.
exact(child_message_links_frame ep en kid msg (f_equal memory Entry)
(history_epilogue_child a ep bs pl rows n bo arr tx log buf msg fence first _ floor kid Ma Bounds Ca Data Epi Fc L)). }
pose proof(history_limit_same pre a dir (w2n tx) Eq (covered_limit _ _ _ _ _ Cover))as Limit.
pose proof(history_epilogue_start bs pl rows n bo arr tx log buf dir msg fence first a ep _ floor ws packet (w2n stop-w2n packet)
Ma Ca Bounds Data (proj2(proj1 Ga)) Limit Epi)as Seed.
pose proof(mapped_preserved _ _ _ _ Epi Ma)as Mep.
pose proof(history_start_frame bs pl rows n bo arr tx log buf dir msg fence first ep en Mep Entry Seed)as SeedEn.
assert(Sizes:forall b len,owns b len ->88<=w2n b /\24<=len).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low & Size & _);auto. }
assert(Reads:covered_reads dir (w2n arr+128) (w2n tx) owns en).
{ apply(covered_same _ _ _ _ ep en Entry).
refine(covered_epilogue dir tx (w2n arr+128) owns a ep bs pl rows n bo arr log buf msg fence first _ floor Ma
Ca Bounds Data Epi Sizes (covered_same _ _ _ _ pre a Eq (covered_incl pre _ _ _ _ _ Incl Cover))). }
pose proof(epilogue_trans pre a en (epilogue_frame pre a Eq) (epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as Through.
assert(Order:history_order en child).
{ pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
unfold active_child in EvHead,Act.
rewrite (proj1(proj2 Through))in Act by(cbn;tauto).
rewrite EvHead in Act;injection Act as <-.
destruct(proj1 X)as(_ & _ & _ & base & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & Above).
exists fp,top;split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact F0|].
split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact S0|exact(conj Ord Above)]. }
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Here))as FinishAt.
assert(Mpre:mapped pre)by(change(mapped(state_frame pre));rewrite <-Eq;exact Ma).
pose proof(ordinary_parent_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start pre a ep en z r lower Mpre (path_mapped _ _ _ _ M FinishAt)
(proj1(proj1 Active)) (proj1(proj2 Active)) Storage Caller Bounds Eq Epi Kind Entry Through Frames
(conj(proj1 Gn)Cen) Owned Room Base Run Flow ltac:(lia) (Heap en FinishAt) (Publish en FinishAt))as Packed.
pose proof(epilogue_cache_clear start a ep bs pl rows n bo arr tx log buf dir msg fence first floor packet _
Ma Ca Bounds Data Limit (proj1(proj2 Ga))(proj2(proj2 Ga)) Epi)as(Gap & Carry).
assert(Live:forall w q,live_cache pre w q ->live_cache en w q).
{ intros w q Initial;change(live_cache(state_frame en)w q);rewrite Entry.
apply Carry;change(live_cache(state_frame a)w q);rewrite Eq;exact Initial. }
pose proof(parent_cache_after start pre ep en bs pl rows n bo arr tx log buf msg fence first child slot parent prev
(proj1(proj1 Active)) Kind Entry Through (proj1(proj2 Active)) Storage (proj1 Layout) Live)as EntryGap.
refine(child_rows_at_entry start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
en child slot parent prev r z Run End Reads Bounds SeedEn Sizes (proj1 Layout) Frames Order Owned Room (proj1 Gn)
(Publish en (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Here))) Base InputGap Cen Child Packed EntryGap
(proj2(proj2 Gn)) (Heap en FinishAt) (LowKeep en FinishAt) _).
intros site x args ls Lex Call.
pose proof(proj1 Layout)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _ & _ & _ & Fr & _).
assert(Ae:active_child ep child)by(change(active_child(state_frame ep)child);rewrite <-Entry;exact Act).
exact(replay_operand ep (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log buf dir msg fence first floor
Mep Bounds Links (proj1(proj2 Ge)) Gap Seed
(operand_heap_frame ep x _ eq_refl (@child_restore_prefix HostMemory.HostMemory ep child site x args Mep Ae Fr
(reached_trans _ _ _ _ _ _ Here (lreach_reached _ _ _ _ Lex)) Call))). }
intros q args x ls rt v z Hit Here Enter call Ev Time Same Gc Ne.
right;exact(ordinary_replay_at_entry pre call bs pl rows n bo arr tx log buf msg fence first _ dir
(eq_trans Same Eq) Caller (covered_limit _ _ _ _ _ Cover) (Storage ev rec tail Chain)).
Qed.
End Driver.
End Qz360b.

Module Qz360c.
Import Qz505 Qza2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz1dc3 Qz1e87 Qz1dc7 Qz1de3 Qz78f Qz258 Qz281 Qza1.
Definition auth_start (p:prog 64):=match p with
| Dec k _ _ _=>bool_decide(k=strlit "auths")
| _=>false end.
Local Example outside_auth_start:forallb(excluded_entry auth_start sender_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example checked_auth_prefix:before_setter auth_start pure_statement (preserves_key journal_key 10) deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem prefix_journal_count {F}(en gate:state 64 F):
mapped en ->reached deleg_body en after_set_for gate ->
FLOOKUP(globals gate)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M R.
assert(Hit:auth_start after_set_for=true)by reflexivity.
pose proof(marked_delegation_lexical auth_start en gate _ outside_auth_start (proj1 M) R Hit)as Visit.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)journal_key=FLOOKUP(globals en)journal_key).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->P x ->P y).
{ intros x y Eq E;unfold P in *;now rewrite (f_equal snd Eq:globals y=globals x). }
refine(before_setter_sound auth_start pure_statement (preserves_key journal_key 10) deleg_body en P Same _ _ _ checked_auth_prefix
en after_set_for gate (lr0 _ _) eq_refl Visit Hit).
- intros q Pure x o z Path Live E Good;pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
exact(Same x z (arithmetic_read_only_sound no_reads no_reads_sound q Pure x z o(proj1 Mx) E) Live).
- intros q f xs Off Write Here x body ls rt o z Path Live (vs & Args & Look & Tick) E Good.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
rewrite (proj1 Mx) in Look.
exact(eq_trans(preserves_key_sound journal_key 10 f Write vs body ls rt Look (set_locals ls(dec_clock x)) z o (proj1 Mx) E) Live).
Qed.
End Qz360c.

Module Qz360d.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Import Qz15d6 Qz1532 Qz1507 Qz14eb Qz152a Qz1508 Qz14d4 Qz1457 Qz13fc Qz145a Qz15d5.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d.
Import Qz15db Qz15de Qz15d3 Qz15df Qz1454 Qz15af.
Import Qzdff Qz844 Qz847 Qz15d2 Qz1569 Qz257 Qz846 Qza0f Qza0.
Import Parameters SourceSemantics.
Import Qz3c6 Qz1da7 Qz15e2 Qz1773 Qz18ce Qz18cb.

Import Qz1da9 Qz49f Qz4a1 Qze8f.
Import Qz30f Qz1daa Qz85c Qz1d6 Qz33b.
Import asm.
Import panLang.
Import Qz1db Qz1dc1 Qz1da8 Qz49e Qz136 Qz818 Qz81b Qz2c1.
Import extra.
Import Qz1dab Qz1dc2 Qz186a Qz5bd.
Import Qz209 Qze0d Qz1dc4 Qz18dd Qz505.
Import Qz1dc6.
Import Qz1dc7 Qz487 Qza14.
Local Opaque evaluate guest_table.
Import Qz1de3 Qz360c Qz281.
Local Opaque authorizations_loop.
Theorem authorization_count_cut {F}(s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
ordinary_recipient_cells s msg bs ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists written second stop head last te ben auths count r,heap_ptr_at s written /\sourceBase<=w2n written /\w2n written+88<=w2n second /\
table_state_in head prefix_base written 20 24 second /\created_table head second stop 20 24 /\scan head /\written_frame s head written /\
FLOOKUP(globals head)journal_key=FLOOKUP(globals s)journal_key /\
reached deleg_body s authorizations_loop head /\evaluate(authorizations_loop,head)=(r,last) /\launch_flow r /\clock t<=clock last /\state_frame t=state_frame last /\
gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\gas_cell head te 144=Word auths /\gas_cell head te 152=Word count /\
has_word head(strlit "written")written /\has_word head(strlit "set_for")second /\
has_word head(strlit "msg")msg /\has_word head(strlit "te")te /\has_word head(strlit "benv")ben /\
has_word head(strlit "auths")auths /\has_word head(strlit "n")count /\has_word head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(fresh_authorization_pair deleg_body s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec (reached_root _ _) Run)
as(tab & second & stop & gate & outer & te & ben & H & Base & Order & St & New & Sg & Fg & Site & Tail & Frame & Tv & Bv & W & Sf & Lm & Lt & Lb).
pose proof(prefix_journal_count s gate M Site)as Key.
rewrite authorization_loop_shape in Site,Tail.
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ Site Tail)as(auths & u & ReadA & At1 & R1 & F1).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At1 R1)as(count & v & ReadN & At2 & R2 & F2).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At2 R2)as(i & last & I & At3 & R3 & F3).
injection I as <-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in * end.
assert(At:reached deleg_body s authorizations_loop head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(authorizations_loop,head))as[r z]eqn:E.
assert(Exit:launch_flow r /\state_frame t=state_frame z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first [reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_ <=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _ <-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow & Finish).
assert(Time:clock t<=clock z)by(pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(frame_operand_cell _ _ _ _ ReadA)as(a & La & A);change(has_word gate(strlit "te")a)in La;unfold has_word in La,Lt;rewrite Lt in La;injection La as <-.
destruct(frame_operand_cell _ _ _ _ ReadN)as(a & La & Nn);unfold has_word in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as <-.
assert(Sh:scan head)by(exact(registered_scan_same_data gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns (path_mapped _ _ _ _ M Site)
eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact Key|].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold has_word in *;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
End Qz360d.

Module Qz360e.
Import Qz3598.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd80 Qz12c Qz190f Qzed2 Qz1626 Qz19f Qz1733 Qz1a9c Qzd6c Qz162b Qzdec Qz1639 Qz1bd Qzc45 Qz1934 Qzd81 Qz1659 Qza12 Qz848 Qzd7b Qz89e Qz18c4.
Open Scope N_scope.


Import Qz2e71 Qz3599 Qz15fd Qz834 Qze32 Qza0f Qz1c0 Qz1b6 Qz1650 Qz1935 Qzf20 Qz1a94.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma owner_cache_clear (s:S)bs arr tx log:
owner_journal s tx log ->cache_journal_clear s bs arr tx log.
Proof.
intros(_ & rn & Name & _ & Targets) world item Ready Placed b len Seg Up Late count i hp r N Lt Slot H R No.
pose proof(eq_trans(eq_sym Name) N)as Same;injection Same as <-.
destruct(Targets i Lt)as(tab & key & val & Cell & _ & _ & off & Member & (_ & At)).
rewrite Slot in Cell;injection Cell as <-.
exfalso;apply No;exists off;split;[cbn in Member|-*;tauto|exact At].
Qed.

Definition untouched_storage (s:S) tx fence:=
storage_before s tx fence /\forall tab,gas_cell s tx 32=Word tab ->gas_cell s tab 64=Word(n2w 1).

Theorem untouched_storage_rows (s:S)bs pl rows count bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->untouched_storage s tx fence ->owner_journal s tx log ->
exists address,floored_live s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx).
Proof.
intros Active Base LogBound Names Cold Journal.
destruct(fresh_storage_rows s bs pl rows count bo arr tx log builder msg fence first Active Base LogBound Names Cold Journal)
as(address & prior & (rn & State) & Floor).
exists address,prior;split;[exists rn,[];exact State|exact Floor].
Qed.
End Qz360e.

Module Qz360f.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd80 Qz12c Qz190f Qzed2 Qz1626 Qz19f Qz1733 Qz1a9c Qzd6c Qz162b Qzdec Qz1639 Qz1bd Qzc45 Qz1934 Qzd81 Qz1659 Qza12 Qz848 Qzd7b Qz89e Qz18c4.
Open Scope N_scope.


Import Qz2e71 Qz3599 Qz15fd Qz834 Qze32 Qza0f Qz1c0 Qz1b6 Qz1650 Qz1935 Qzf20 Qz1a94.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz360e Qz1869 Qzdfe Qza0c Qz96.
Import lemmas.

Lemma initial_untouched_storage (s:S)bs tx fence:
cold_message_rows s bs tx fence ->storage_before s tx fence ->untouched_storage s tx fence.
Proof.
intros(old & fresh & _ & Tr & Ready) Storage;split;[exact Storage|].
intros tab Slot.
destruct Storage as(addr & _ & (_ & Field) & Empty & _).
rewrite Slot in Field;injection Field as <-.
destruct(row_binding_member s tx _ _ (Build_record_table 32 20 24 8) Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & (_ & Cell) & _).
change(gas_cell s tx 32=Word(table_address outer))in Cell.
rewrite Slot in Cell;injection Cell as ->.
assert(I:List.In outer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ready outer I)as R.
pose proof(cold_storage_count s fence outer R Empty)as Zero.
destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & [(Lay & Head & _)|(pos & next & ((Lay & _) & _) & Range & Twice)]).
- exact(proj2(Head 64 _(or_intror(or_introl eq_refl)))).
- destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _).
rewrite(proj2 Zero)in Count;injection Count as <-;change(w2n next=2*0)in Twice;lia.
Qed.

Lemma untouched_at_open (s en after:S)bs tx fence packet stop h:
cold_message_rows s bs tx fence ->storage_before s tx fence ->w2n fence<=w2n packet ->
table_heap_frame s en packet stop ->table_heap_frame en after h h ->untouched_storage after tx fence.
Proof.
intros Cold Storage Below [P Q _ [Grow _] _ T D _ K] [Q' _ _ _ _ T' D' _ K'].
pose proof(eq_trans(eq_sym Q)Q')as E;injection E as <-.
assert(Keep:forall a,w2n a+8<=w2n fence ->memory after a=memory s a)
by(intros a Fit;rewrite K' by lia;apply K;lia).
split.
- exact(carried_storage_before s after tx fence Storage(eq_trans D' D)(eq_trans T' T)(fun a _=>Keep a)).
- pose proof(proj2(initial_untouched_storage s bs tx fence Cold Storage))as Next.
destruct Storage as(addr & _ & (_ & Field) & _ & Floor & Bound).
intros tab Slot;unfold gas_cell in *.
rewrite Keep in Slot by(rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia).
rewrite Field in Slot;injection Slot as <-.
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia).
exact(Next _ Field).
Qed.

(* The opening proof fixes the outer table. Only its root, allocation
   cursor and transaction slot must survive the preparation prefix. *)
Definition storage_header_frame (s t:S) tx:=
forall tab,gas_cell s tx 32=Word tab ->
gas_cell t tx 32=Word tab /\gas_cell t tab 56=gas_cell s tab 56 /\
gas_cell t tab 64=gas_cell s tab 64.

Lemma untouched_by_frame (s t:S)tx fence:
untouched_storage s tx fence ->storage_header_frame s t tx ->
memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
untouched_storage t tx fence.
Proof.
intros ((tab & _ & (Dom & Field) & Root & Bounds) & Next) Frame D T.
destruct(Frame tab Field)as(Link & Rt & Cursor).
split.
- exists tab;split;[exact T|split;[split;[now rewrite D|exact Link]|]].
split;[unfold root_known_empty;now rewrite Rt|exact Bounds].
- intros q Slot;rewrite Link in Slot;injection Slot as <-.
rewrite Cursor;exact(Next _ Field).
Qed.
End Qz360f.

Module Qz3610.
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
Import Qzd7f Qz12c Qz1ef8 Qz1741 Qz96 Qzd6c Qzdec Qz281 Qz2e71 Qz160e Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e Qz18b3.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz30fc Qzdfe Qzf20 Qz1a8a Qz1ef6.

Import Qz17c6 Qz1a6d Qzc45 Qz1bd Qzd7b Qz360e Qz360f Qz18c4.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_outside_message (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->untouched_storage e tx fence ->
fee_links tx log site /\untouched_storage site tx fence.
Proof.
intros Group Owned H Last Grow Bs Ts D B Keep Below Key (Links & OldJournal) St.
pose proof Group as(h & _ & fresh & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n a+8<=w2n fence ->memory site a=memory e a)
by(intros a Fit;apply Keep;[lia|now left]).
split.
2:{ refine(untouched_by_frame e site tx fence St _ D (eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold gas_cell;apply Low;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(payment_links_interval e site bs tx msg fence first hp top owns fence (w2n first-w2n fence)
Group H Last Grow (N.le_refl _) (or_introl Owned) Bs Ts D B _ Links).
intros a End Away;apply Keep;[exact End|lia].
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(row_binding_member e tx _ _ spec Tr Tin)as(xs & q & ys & _ & (Dom & _) & _).
assert(Slot:leaf_table_slot e tx(record_offset spec)(table_address r))by(split;[exact Dom|now rewrite Off]).
pose proof(runtime_tx_row_owned e bs tx msg fence first owns hp spec r Group H Tin Slot (proj1 T)
fence (w2n first-w2n fence) b len Owned Seg)as Away.
unfold contained_word in In;unfold segment_apart in Away;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz3610.

Module Qz3611.
Import lemmas.
Import Qz35a9 Qz3610 Qz30fc Qz360e Qzdec Qz281 Qzd6c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz85b Qz12c Qzd Qz257 Qz4f8 Qze9e Qzb Qz791 Qzde1 Qz12dc Qzd7d Qz37d Qz96 Qz136 Qze0d Qz176e Qzd9f Qz18cb Qz483 Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz18d6 Qz18dd Qz2ef Qz36b Qze8f Qze16 Qzda3 Qz30f Qz1d0 Qza14 Qz489 Qza1 Qz18ce Qz1773 Qz18d5 Qz34c Qz1e3 Qzf20 Qzf Qz15 Qz9f4 Qz1a0 Qz209 Qz1e3b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2c90 Qz35a0 Qz35a8 Qz35a7 Qz30e8 Qz3595 Qz359e Qz9b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+journal_bytes<=w2n tx.
Definition depth_journal (s:S):=
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s /\
fee_links tx log s /\untouched_storage s tx fence.

Lemma depth_journal_frame (s t:S):
frame_record ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_journal s ->depth_journal t.

Proof.
intros Rec Region Ms Gl Dom Byte Keep (D0 & Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp & old & fresh & warm & Ptr & Al & Max & _ & _ & Fm & Msg & End & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _) ltac:(now rewrite Gl) ltac:(now rewrite Gl) Dom Byte _ Bound ltac:(now rewrite Gl) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.

Theorem depth_journal_calls (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
depth_journal en ->owns fence(w2n first-w2n fence) ->
evaluate(depth_prepare,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare en site x ->Qz1d0.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->depth_journal call ->depth_journal y) ->
depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:preserves_phrase depth_prepare en depth_journal depth_prepare).
{ refine(depth_prepare_from_two_calls_hi en ev msg depth_journal M A R C (proj1(proj2(proj2(proj2(proj1 Seed)))))
(fun s t=>depth_journal_frame s t R Own) _).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(entry_reached depth_prepare en site x f args body ls rt At Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia) _).
exact(depth_journal_frame x (set_locals ls(dec_clock x)) R Own (path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl (fun _ _ _=>eq_refl) Dx). }
apply(Plan en r z (reached_root _ _) Seed Exec);destruct r;exact Flow || contradiction.
Qed.
End Depth.
End Qz3611.

Module Qz3612.
Import Qzd6c.
Import Qz35b0 Qz3611 Qz3610 Qzdec Qz281.
Import Qz1e4b Qz1e4a.
Import Qz18db Qz1b23 Qzd7d Qz18d2 Qzd5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf43 Qze0d Qz96 Qzd9f Qza0 Qz1e3 Qz9b Qz793 Qz483 Qz859 Qz85b Qz78f Qz505 Qza1 Qza2 Qz3ba Qz791 Qz785 Qz489 Qz864 Qz487 Qz4f8 Qz136 Qz2e6 Qz9c Qz9d Qzc4 Qz12c Qzb Qz37d Qz257 Qz1d0 Qz30f Qz1dd Qz2ef Qz1e Qz256 Qz15 Qzf Qzd Qz255 Qzc0 Qz190 Qz1e2.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz18d6 Qz18ce Qz1773 Qz18cb Qzf20 Qz18d5 Qz15af Qz819 Qz79a Qz79c Qz799 Qz18d9 Qz12dc Qz95a Qz17d4 Qz186a Qz13fc Qz3bb Qz258 Qz1a0 Qzc42 Qzc45 Qz7a2 Qz7a3.
Import Qz7a1 Qz18da.
Import Qz505 Qz2044 Qzd Qz1a85 Qz85e Qz79d Qz256 Qzd9f Qz487 Qz1e Qz18d7 Qz2ef Qz1d0 Qza1 Qz785 Qzf Qzfe Qz1e2.

Import extra.
Local Opaque evaluate guest_table.
Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qzfe.global_env F (arithmetic_reader 12)).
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


Import Qz35a9 Qz35a8 Qz35a0 Qz18e1 Qz30e8 Qz3595 Qza14.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Theorem phased_dispatch_journal (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(dispatch_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall gate,reached dispatch_body en dispatch_alloc gate ->P gate ->dispatch_warm_header gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->calls_here site f args ->
reached dispatch_body en site x ->Qz1d0.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t
Rec Reg Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
(forall k,List.In k (strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
gas_cell t ev 112=gas_cell s ev 112 ->Live R t).
{ intros R Reg s t Ms (((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St) hp top i Hi AA AK A B Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R (proj1 Gr) Reg Ptr Top (proj1 Span)
_ _ Dom Byte _ LogBefore Count Fee St);try (apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h & _ & _ & _ & Ptr0 & _ & _ & _ & _ & Lo & Fit & End & _).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite frame_slot_offset in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(registered_scan_message_field s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i
Hi AA AK Ms Gr Ix Reg Ptr Top Al Span (fun k I=>Keys k(or_intror I)) Dom Byte Keep).
- split.
+ refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i
Ptr Top Al Span Hi AA AK (Keys _ (or_introl eq_refl)) _ Dom Byte Keep Cold Cache).
intros k [-> | ->];apply Keys;cbn;tauto.
+ refine(transfer_fields_message_write s t bs tx msg fence first addresses hp top i ev R (proj1 Gr) Reg
Ptr Top (proj1 Span) Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall (R:word 64->N->Prop) initial root extra mark,
R fence(w2n first-w2n fence) ->
reached dispatch_body en root initial ->
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) ->
(forall q,extra q=true ->preserves_phrase root initial (Live R) q) ->
site_invariant_check (fun q=>extra q ||dispatch_scan_leaf q)(fun q f=>outside_copy f &&mark q f)root=true ->
preserves_phrase root initial (Live R) root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(mapped_site_invariant_check root initial (Live R) _ _ root (path_mapped _ _ _ _ M Origin) Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply orb_true_iff in Test as[Pure|Store].
+ exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound q Pure s t o (proj1 Ms)Run) Dom Byte Prior).
+ pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(SiteEv:active_child s ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
* destruct q;try discriminate Msg;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_message_offset _ _ Msg)as(i & Inside & ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(dispatch_message_store_argument en s ev msg _ (proj1 M) Active Slot Link At Msg)as Named.
destruct(Qz18d9.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body FEMPTY dispatch_message_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Msg v V)as[w ->].
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al (conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a _;exact(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))a).
-- unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Room & Top & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as <-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite frame_slot_offset in E by lia;lia.
* destruct q;try discriminate Frame;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_frame_offset _ _ Frame)as(i & Inside & ->).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr _ Al (conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(store_above s t _ _ (ev+n2w i)%w scratchStart Ms (gas_address_eval s _ ev i SiteEv)
ltac:(rewrite frame_slot_offset by(destruct Cells;lia);pose proof(proj1 Rec);lia) Run a ltac:(lia)).
-- destruct(Qz18d9.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Frame v V)as(w & ->).
unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (gas_address_eval s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite frame_slot_offset in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cur:active_child x ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs & Args & Lookup & Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx (arithmetic_reader_sound 8 f Reader vs body ls rt Lookup (set_locals ls(dec_clock x)) y o (proj1 Mx) Run) Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(quiet_call_finishes_as_return x y _ args body ls rt o (proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(alloc_call_frame x y args body ls rt ret (proj1 Mx) Enter Run)as(h & nb & Hp & _ & _ & Mem & D & B & _ & G & Top & Fit & End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as <-.
refine(Move x y Mx Prior h (heap_next h nb) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hp Top (aligned_heap_next h nb)
ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate)) _ D B (fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m (ev+n2w 112)%w)Mem)).
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(dispatch_writer_classes f Mut)as[Fee|Data].
+ pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look (set_locals ls(dec_clock x)) y o (proj1 Mx) Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:heap_ptr_at y hp)by(unfold heap_ptr_at;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq) Dom Byte _ _).
* intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(run_memory_cell body(set_locals ls(dec_clock x))a (proj1 Mx)
(below_frame_fee_footprint x _ _ _ _ _ ev a (proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
* exact(run_memory_cell body(set_locals ls(dec_clock x))(ev+n2w 112)%w (proj1 Mx)
(separated_fee_writes x _ _ _ _ _ ev _ (proj1 Mx)Cur (message_outside_fee_words ev Rec) Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
+ pose proof(entry_reached dispatch_body en site x f args body ls rt At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y (Phase site f x Visit0 Mark) Data NoCopy Here At Enter Run Good ltac:(lia) Cur
(Same x (set_locals ls(dec_clock x)) Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:preserves_phrase dispatch_body en P dispatch_alloc).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & FloorH & _).
destruct(dispatch_allocated_copy s t h o Ms Ptr Max Run Good)
as(mid & last & Visit & Named & Tail & End & Top & Fit & G & Dom & Byte & Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h (heap_next h(n2w 24)) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top (aligned_heap_next _ _) ltac:(lia) (G journal_key ltac:(discriminate)) _ Dom Byte (fun a Bound _=>Words a (or_introl Bound)) _).
2:{ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(mapped_preserved _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml (f_equal (@memory_globals _) End) (f_equal (@memaddrs _ _) End) (f_equal (@be _ _) End)).
set(top:=heap_next h(n2w 24))in *.
set(R:=add_interval owns h top).
assert(Expanded:runtime_tables_owning mid bs tx msg fence first R).
{ refine(reserved_tables_across_fresh_region s mid bs tx msg fence first h top owns _ _ (proj1(proj1(proj1(proj1 Prior)))) Ptr Top (aligned_heap_next _ _) ltac:(lia)
(G (strlit "bs") ltac:(discriminate)) (G (strlit "ts") ltac:(discriminate)) Dom Byte (fun a Bound=>Words a(or_introl Bound))).
intros b len [Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_ & Cat) & Sep) & Rest) & Extra);exact(conj(conj(conj(conj Expanded Cat) Sep)Rest)Extra). }
assert(Copied:copied_warm_header mid ev msg).
{ exact(allocated_warm_header s mid ev msg bs tx fence first h owns (proj1(proj1(proj1(proj1 Prior))))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached dispatch_copy_rest mid site x ->dispatch_buffer_site site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid dispatch_copy_rest (fun _=>false) dispatch_buffer_site (or_introl Region) To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans) mid o last (reached_root _ _) Stage Tail Good)
as((((Rt & Cat) & Sep) & Rest) & Extra).
exact(conj(conj(conj(conj(runtime_table_restriction last bs tx msg fence first R owns (fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:preserves_phrase dispatch_body en P dispatch_body).
{ refine(Check owns en dispatch_body copy_leaf dispatch_outer_site Region (reached_root _ _) _ _ (proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z (reached_root _ _) Initial Exec);destruct r;exact Flow || contradiction.
Qed.
End Dispatch.
End Qz3612.

Module Qz3613.
Import Qz3611 Qz3610 Qzdec Qz281 Qzd6c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz483 Qzaf Qz2ca Qz4db Qz867 Qz4a1 Qz49f Qz49e Qzb0 Qz1d0 Qz1e Qz785 Qzf20 Qz18d5 Qz15af Qz819 Qz18ce Qz1773 Qz18cb Qz9b Qz1a0 Qzc42 Qzc45 Qz96 Qzb Qz255 Qz2ef Qz26 Qzf Qzd Qz864.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35a9 Qz35a8 Qz35a0 Qz876 Qz79a Qz1e3 Qz30f Qzc4 Qz136 Qz12c Qzdfe Qze0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap_journal (en x z:S) site args body ls rt r:
mapped en ->dispatch_order en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached dispatch_body en site x ->calls_here site(strlit "compute_jumpdests")args ->
Qz1d0.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow (((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At (observe_call _ _ _ Here (or_introl eq_refl)))
as((fp & sp & Fp & Sp & Range & Upper) & (h & fp0 & sp0 & (_ & Fp0 & Sp0) & _ & _ & Floor & _)).
rewrite Fp in Fp0;injection Fp0 as <-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look call z ex (proj1 Mx) Eval). }
destruct(bitmap_call_length x z args body ls rt v Mx Enter Eval)as(len & -> & N & Fit).
destruct(compute_jumpdest_footprint call z len fp sp v (proj1 Mx) N Fit Fp Sp Range Eval)as(bm & _ & Base & End & G & Keep).
pose proof(proj1 Gr)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Top:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)
by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns (proj1 Gr) Region Ptr Top
(N.le_refl _) _ _ D B _ LogBefore _ Fee St);try (rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(registered_scan_handler_field call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al (conj(N.le_refl _)Max) _ D B W).
intros k [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+ refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al (conj(N.le_refl _)Max) ltac:(lia) ltac:(lia) ltac:(lia) _ _ D B W Cold Cache).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* intros k [-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+ refine(transfer_fields_message_write call z bs tx msg fence first addresses hp hp 48 ev owns (proj1 Gr) Region
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) D B _ W _ Fields).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* unfold gas_cell;apply Keep;right;lia.
Qed.
End Dispatch.
End Qz3613.

Module Qz3614.
Import Qz9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1569 Qzdff Qzf12 Qzd7a Qz84d Qz15da Qz144a Qzd78.

Import Qz18c3 Qz18c4 Qz19f Qz1659.
Import pan_commonProps.
Import Qz18c7 Qz18c6.
Import Qz1906 Qz1905 Qze66 Qz145a Qz150a.

Import HostMemory.
Import Qz35ab Qz360e.
Theorem mark_keeps_untouched (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>record_offset row<>32|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
untouched_storage s tx fence ->gas_cell t tx 32=gas_cell s tx 32 ->
untouched_storage t tx fence.
Proof.
intros R Member Different Slot M T K V Run ((tab & TxName & (Dom & Field) & Root & Below & End) & Next) Preserve.
split.
- refine(mark_keeps_storage s t bs tx msg fence first owns in_block row dst key value ret R Member Different Slot M T K V Run _ Preserve).
exists tab;exact(conj TxName(conj(conj Dom Field)(conj Root(conj Below End)))).
- intros a Name;rewrite Preserve,Field in Name;injection Name as <-.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fresh peer Tx InPeer)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:match in_block with Some false=>row<>peer|_=>True end)by(destruct in_block as[[]|];try exact I;intros ->;apply Different;reflexivity).
pose proof(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl (proj1(proj1 Gr q Iq)) M T K V Run)as Keep.
change(gas_cell s tx 32=Word(table_address q))in Sl;rewrite Field in Sl;injection Sl as ->.

unfold gas_cell.
rewrite(Keep _ 88 _ (or_introl(conj eq_refl eq_refl)));[exact(Next _ Field)|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qz3614.

Module Qz3615.
Import Qzd.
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
Import Qzd7f Qz12c Qz1ef8 Qz1741 Qz96 Qzd6c Qzdec Qz281 Qz2e71 Qz160e Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e Qz18b3.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz30fc Qzdfe Qzf20 Qz1a8a Qz1ef6.

Import Qz17c6 Qz1a6d Qzc45 Qz1bd Qzd7b Qz360e Qz360f Qz18c4.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35ab Qz3614 Qzf8b Qz1f34 Qz1e Qz1dd Qz1e3 Qzb Qz3c6 Qz847.
Theorem mark_keeps_rollback (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->

owns tx 72 ->owns log journal_bytes ->
owner_journal s tx log ->untouched_storage s tx fence ->
owner_journal t tx log /\untouched_storage t tx fence.
Proof.
intros Group Member Side Slot M T K V Run Tx Log OldJournal St.
pose proof Group as(hp & _ & fresh & _ & H & Al & Max & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _ & _ & _ & Bounds).
destruct(setter_layout_globals s t hp ret M H Al Max Run)as(_ & (top & Last & At & Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns in_block row dst key value ret
Group Member Slot M T K V Run))as Keep.
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72 _ Tx).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
2:{ refine(mark_keeps_untouched s t bs tx msg fence first owns in_block row dst key value ret
Group Member _ Slot M T K V Run St (Cells 32 ltac:(lia))).
destruct in_block as[[]|];try exact I;cbn[List.In]in Side;lia. }
destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals t)journal_key=Some(ValWord n))
by(rewrite(set_journal_globals s t _ (proj1 M) Run _ (or_introl eq_refl));exact Count).
destruct(Bounds _ _ Log)as(_ & _ & Below).
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply(Keep log journal_bytes _ Log).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c s t tx log hp n top n H Count (N.le_refl _) Old Last (proj1 Grow) Next D B _ Cells _).
* intros off r I Field Ready b len x Seg In.
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(List.In_nth_error tx_rows spec Tin)as(j & Nj).
assert(Ne:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact Logic.I. intros ->;cbn[List.In]in Side,I;lia. }
exact(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret spec j r hp
Group Member Nj Ne Slot ltac:(now rewrite Off) (proj1 Ready) M T K V Run b len x Seg In).
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & prevKey & val & Cell & K0 & V0 & off & I & Dom & Link).
exists tab,prevKey,val;rewrite !Record by lia.
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Link|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz3615.

Module Qz3616.
Import Qzdff.
Import Qzd.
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
Import Qzd7f Qz12c Qz1ef8 Qz1741 Qz96 Qzd6c Qzdec Qz281 Qz2e71 Qz160e Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e Qz18b3.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz30fc Qzdfe Qzf20 Qz1a8a Qz1ef6.

Import Qz17c6 Qz1a6d Qzc45 Qz1bd Qzd7b Qz360e Qz360f Qz18c4.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35ab Qz3614 Qzf8b Qz1f34 Qz1e Qz1dd Qz1e3 Qzb Qz3c6 Qz847.

Import Qz1a91 Qz3615 Qz1a8f Qz80b Qzf12 Qz1a69 Qz1210 Qz316d Qz1723 Qza0c Qz18c3 Qz84d.

Definition mark_query (s:S)(side:option bool)row dst key (owns:word 64->N->Prop):=
match side with
| None => True
| Some block => (block=true ->row=account_index_table) /\
(query_tx_key s dst key \/ (w2n key+record_key_size row<=dimword 64 /\
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a)))
end.
Theorem mark_fee_links (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->

owns bs 80 ->owns fence(w2n first-w2n fence) ->mark_query s in_block row dst key owns ->
owns tx 72 ->owns log journal_bytes ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Group Member Side Slot M ArgD Key Val Run BsOwn FenceOwn Query TxOwn Log (Links & J) St.
destruct(mark_keeps_rollback s t bs tx msg fence first owns log in_block row dst key value ret
Group Member Side Slot M ArgD Key Val Run TxOwn Log J St)as(Jt & Stt).
refine(conj(conj _ Jt)Stt).
destruct in_block as[block|].
{ destruct Query as(Only & Q).
destruct block;[exact(payment_runtime_set_by s t bs tx msg fence first owns true row dst key value ret
Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)|
exact(payment_runtime_set_by s t bs tx msg fence first owns false row dst key value ret
Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)]. }
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns None row dst key value ret Group Member Slot M ArgD Key Val Run))as W.
destruct Group as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(row_binding_member s msg _ _ row Warm Member)as(pre & r & post & WarmEq & ((_ & Dptr) & _)).
cbn[mark_holder]in Slot;rewrite Slot in Dptr;injection Dptr as ->.
assert(Iw:List.In r warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a [B|[T|[Msg|(q & b & len & Iq & Seg & Cell)]]].
- exact(W bs 80 a BsOwn B).
- exact(W tx 72 a TxOwn T).
- apply(W fence _ a FenceOwn);unfold contained_word in *;clear -MF Fst Msg;lia.
- assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:table_address r<>table_address q)by(intro Bad;exact(nodup_app_distinct (old++fresh) warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(reusable_set_segment s t hp r key value ret (proj1(proj1 Gr r It)) H Max M ArgD Key Val Run b len a
Low Size End (proj1(apart_as_segments _ _)Peer b len Seg) Cell). }
destruct(setter_layout_globals s t hp ret M H A Max Run)as(Names & (top & Pt & At & Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(payment_cold_growth s t bs tx msg fence first hp top old fresh warm owns L Cold Pt (proj1 Grow)
_ _ Dom Byte Links);rewrite Names by(cbn;tauto);assumption.
Qed.
End Qz3616.

Module Qz3617.
Import alignment.
Import Qz35b1 Qz3616 Qz3611 Qz360e Qz30fc Qz1e43 Qzdec Qzd79 Qzd71 Qz80b Qze0e.
Import Qz1e4a Qz79c Qz37d.
Import Qzd9f Qz36b Qz79d Qz1e42 Qz1e4d Qz1e54 Qz18dd Qz18de Qz18e1 Qz35b0 Qz18e0 Qz79a Qz7a1 Qz1e3b Qzeb6 Qz1e49.
Import Qz35af.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz136 Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import extra.
Import Qz988 Qz848 Qza12 Qz1e40 Qz1e43 Qz987 Qz18dc Qz80b Qzd79 Qz89e Qz84d Qz84b Qzd7b Qz1bd Qz9a7 Qzc4 Qz84f Qz257.
Import Qz1e44 Qz1e41 Qz35ac.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).




Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma mark_journal (s t:S) side row dst key value ret:
(forall b len,base b len ->owns b len) ->
List.In row(mark_schedule side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder side bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
mark_query s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q (Seed & Fee & St) Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret
(proj1(proj1(proj1 Seed))) Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.

Theorem code_mark_journal x z body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
mapped start ->reached Qz15.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
Qz1d0.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z body ls rt r Sub Rec M At KeyAt En Eval Flow (proj1 Seed))as Post.
destruct Seed as(Seed & Saved);destruct KeyAt as(bs0 & Bs0 & Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments transaction_code) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
set(key:=block_key_address bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(account_setter_entry x transaction_code body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(mark_journal call z (Some false) (Build_record_table 40 52 56 8) dst key (n2w 1) v Sub
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(cbn;tauto) Slot Mx Dst Key Val Eval _ (conj Seed Saved) Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.


Theorem address_mark_journal x z field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->mapped x ->
(field=Qz987.transaction_reads \/field=block_reads) ->
(exists key,has_word x(strlit "addr")key /\owned_query 20 owns key) ->
Qz1d0.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow (Seed & Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key & Named & Query).
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & First & End & Bs & Ts & _).
destruct(account_setter_entry x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(has_word x(strlit "addr")actual)in Actual;
unfold has_word in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(mark_journal call z (Some false) (Build_record_table 8 20 24 32) dst key (n2w 1) v Sub
ltac:(now left) ltac:(now left) Slot M D K V Eval _ (conj Seed Saved) Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
refine(mark_journal call z (Some true) account_index_table dst key (n2w 1) v Sub
ltac:(apply in_or_app;right;now left) I Slot M D K V Eval _ (conj Seed Saved) Post).
split;[reflexivity|now right].
Qed.
End Storage.
End Qz3617.

Module Qz3618.
Import Qz3611 Qz3610 Qzdec Qz281.
Import Qz3617.
Import Qz1e4a Qz79c Qz37d.
Import Qzd9f Qz36b Qz79d Qz1e42 Qz1e4d Qz1e54 Qz18dd Qz18de Qz18e1 Qz35b0 Qz18e0 Qz79a Qz7a1 Qz1e3b Qzeb6 Qz1e49.
Import Qz35af.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz136 Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import extra.
Import Qz988 Qz848 Qza12 Qz1e40 Qz1e43 Qz987 Qz18dc Qz80b Qzd79 Qz89e Qz84d Qz84b Qzd7b Qz1bd Qz9a7 Qzc4 Qz84f Qz257.
Import Qz1e44 Qz1e41 Qz35ac.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).



Theorem warm_phase_journal (en u z:S) q args p ls rt o lower:
mapped en ->frame_record ev ->dispatch_phase msg addresses ev en owns q (strlit "warm_address") u ->
(forall b len,base b len ->owns b len) ->
dispatch_data_writer (strlit "warm_address")=true ->calls_here q (strlit "warm_address") args ->
reached dispatch_body en q u ->Qz1d0.entry_call u(strlit "warm_address")args p ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->finish_or_error o ->
lower<=clock z ->active_child call ev ->P call ->
active_child en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_ & Outer)|(key & top & mid & Eq & Mark & Path & At & Name & Al & Size & Copied)].
{ exfalso;exact(outer_dispatch_cold q _ args W Outer Here eq_refl). }
unfold dispatch_buffer_site in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(delegated_read_shape q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(copied_warm_shape q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(copied_warm_preserves mid u z q key ev p ls rt o lower P (fun _=>False)
(proj1(path_mapped _ _ _ _ M Path)) Name At Warm Enter Ac Run Flow Time Seed _ (path_mapped _ _ _ _ M V) _)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms
(f_equal (@globals _ _) Same) (f_equal (@memaddrs _ _)Same) (f_equal (@be _ _)Same)
(fun a _ _=>f_equal (fun m=>m a)(f_equal (@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:ordinary_warm_target s msg dst).
{ assert(EvMid:active_child mid ev).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev Path));exact Active. }
exact(copied_warm_target_before_set mid u s q ev msg dst (proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _ (path_mapped _ _ _ _ M V) Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t None (Build_record_table 152 20 24 4) dst key (n2w 1) ret Sub ltac:(now left) I (proj1 Target) Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec Ms T K Val Exec (proj1 Old) Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(allocated_message_query key top addresses Al Size)].
Qed.
End Storage.
End Qz3618.

Module Qz3619.
Import Qz3611 Qz3610 Qzdec Qz281 Qzd6c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz483 Qzaf Qz2ca Qz4db Qz867 Qz4a1 Qz49f Qz49e Qzb0 Qz1d0 Qz1e Qz785 Qzf20 Qz18d5 Qz15af Qz819 Qz18ce Qz1773 Qz18cb Qz9b Qz1a0 Qzc42 Qzc45 Qz96 Qzb Qz255 Qz2ef Qz26 Qzf Qzd Qz864.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz79d Qz18eb Qz505 Qza1 Qza0 Qz18d7 Qz30f Qza14 Qz258 Qz257 ProtectedGlobal Qz18fb Qz969 Qz30c Qz95a Qz17d4 Qz1e2.
Import Qz9cc Qz487 Qz987 Qz18dc.

Import Qz18fd Qz18fc Qz35a9 Qz2c9c Qz35a8 Qz35a0 Qz15 Qz136 Qz12c Qz96 Qze0d Qz12dc Qz1e3.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_journal_sites (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->Qz1d0.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem account_journal_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
calls_here site f args ->Qz1d0.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz15.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial (Witness & Calls).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t
Rec Region Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold dispatch_data_writer in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(checked_callee_tree x z f args body ls rt r P lower account_atom account_leaf 5 M _ _ _ Non
(account_writer_checked f W NC NB) Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply account_witness_site_exact in A;subst a;exact(Witness u o t At Run Out Time Prior).
+ destruct(dispatch_set_site_exact a A)as[tab ->].
destruct(dispatch_set_exit tab u t o (proj1(path_mapped _ _ _ _ (M:mapped call) At)) Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
refine(Same fin (set_locals(locals u)fin) (mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl _).
exact(Calls (dispatch_set_call tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl))) ltac:(discriminate) At (conj eq_refl eq_refl) En SetRun I Time
(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t (or_introl Good) Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root (entry_reached body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
destruct(quiet_call_finishes_as_return u t (strlit "acct_empty") xs p loc sh o (proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(empty_account_floor (w2n h)sub t _ Mu (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run I)as(top & Top & Grow).
destruct(empty_account_alignment sub t _ Mu (ex_intro _ h(conj Ptr Al)) Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(full_globals_sound name _ (preserves_key_sound name 5) (function_body guestFn_acct_empty) (Check name K) sub t _ (proj1 Mu) Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns (proj1 Gr) Region Ptr Top
(proj1 Grow) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) LogBefore _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_count sub t _ (proj1 Mu) Run). }
split.
+ exact(registered_scan_handler_field sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_ws sub t _ (proj1 Mu) Run).
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub t bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(empty_account_high input ctxt s0 k sub t (ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End Qz3619.

Module Qz361a.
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
Import Qzd7f Qz12c Qz1ef8 Qz1741 Qz96 Qzd6c Qzdec Qz281 Qz2e71 Qz160e Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e Qz18b3.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz30fc Qzdfe Qzf20 Qz1a8a Qz1ef6.

Import Qz17c6 Qz1a6d Qzc45 Qz1bd Qzd7b Qz360e Qz360f Qz18c4.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_scratch (e site:S)bs tx log msg fence first hp top owns key low:
low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->
owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->untouched_storage e tx fence ->
fee_links tx log site /\untouched_storage site tx fence.
Proof.
intros Start BS Size Owned Prefix Group H Last Grow Bs Ts D B Keep Below Key (Links & OldJournal) St.
pose proof Group as(h & _ & fresh & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory site a=memory e a)
by(intros a L Fit;apply Keep;lia).
split.
2:{ refine(untouched_by_frame e site tx fence St _ D (eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold gas_cell;apply Low;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(payment_links_window e site bs tx msg fence first hp top owns key 64 low
Group H Last Grow ltac:(right;split;lia) (or_introl Owned) Bs Ts D B Start (or_intror Prefix) Keep Links).

- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & Width & Upper).
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(row_binding_member e tx _ _ spec Tr Tin)as(xs & q & ys & _ & (Dom & _) & _).
assert(Slot:leaf_table_slot e tx(record_offset spec)(table_address r))by(split;[exact Dom|now rewrite Off]).
pose proof(runtime_tx_row_owned e bs tx msg fence first owns hp spec r Group H Tin Slot (proj1 T)
key 64 b len Owned Seg)as Away.
pose proof(runtime_tx_row_owned e bs tx msg fence first owns hp spec r Group H Tin Slot (proj1 T)
(n2w 88) (w2n bs+80-88) b len Prefix Seg)as LowGap.
unfold segment_apart in LowGap;change(w2n(n2w 88:word 64))with 88 in LowGap.
unfold contained_word in In;unfold segment_apart in Away;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & k & val & Cell & K & V & off & I & Dom & Slot).
exists tab,k,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz361a.

Module Qz361b.
Import Qz3611 Qz361a Qzdec Qz281 Qz3619 Qz35b3 Qz192c Qzd22 Qze0e.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz89e Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz136 Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(block_key_address bs).
Hypothesis KeyLog:w2n(block_key_address bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Definition journal_read_sites lower (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call (dispatch_set_call tab) u ->
calls_here (dispatch_set_call tab) (strlit "htab_set") xs ->
Qz1d0.entry_call u (strlit "htab_set") xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem storage_journal_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
journal_read_sites lower body call ->
account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx (Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & tab & ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin
(reached_trans _ _ _ _ _ _ At Visit))as(bs0 & Name & Key).
destruct Seed as(Seed & Fee & St).
pose proof(proj1(proj1(proj1 Seed)))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args p ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range en z (block_key_address bs) v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:heap_ptr_at z h)by(unfold heap_ptr_at;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns (block_key_address bs) 0 (N.le_0_l _) BSKey KeyLog
_ _ (proj1(proj1(proj1 Seed))) Ptr Top (N.le_refl _) ltac:(now rewrite G) ltac:(now rewrite G)
Dom B _ LogBefore ltac:(now rewrite G) Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply message_prefix_region.
- intros;apply W;lia.
Qed.
End Storage.
End Qz361b.

Module Qz361c.
Import Qz3611 Qz361a Qzdec Qz281 Qz3619 Qz35b3 Qz192c Qzd22 Qze0e.
Import Qz34c Qza1 Qz869 Qz788.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Qzf.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d96 Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz190e Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qzd78 Qz18c8 Qz1906 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz18eb Qz18d7 Qz785 Qz489.
Import Qz1905 Qz190a Qz18c6 Qza12 Qza0c.
Local Opaque evaluate guest_table guestAst.

Import Qz2d98 Qz190a Qz1e91 Qz2d99.

Import Qz35a9 Qz35a7 Qz359c Qz1ac5 Qz1773 Qz18e6 Qze13 Qz79a Qz1dbd Qz870 Qz9f5 Qz3ba Qz136 Qz9b Qz2db8 Qz1905 Qz96 Qz1847.
Section Witness.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(block_key_address bs).
Hypothesis KeyLog:w2n(block_key_address bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Theorem witness_journal input ctxt s0 k lower after depth en (s t:S) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz15.entry_call start process_child_tail after ->opened_child_layout after ev ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
reached depth_prepare depth dispatch_body en ->reached dispatch_body en after_block_read s ->
(forall b len,base b len ->owns b len) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(after_block_read,s)=(r,t) ->launch_flow r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root (Rec & _ & rec0 & Cur & Ahead) At Same Entry Visit Sub BA AF AB BT Run Flow Cut
(((Gr & Ix) & (Cold & Cache) & (Q & Link & Src & Dst)) & Fee & St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=guest_table)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(path_code _ _ C _ _ Hit)as Code.
destruct(witness_flow_return s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & _).
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & Early).
assert(Order:input_nibble_order (set_clock k s0) w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read s w D Origin
(reached_trans _ _ _ _ _ _ At Rel) Order)as(nib & Bound & Gap).
pose proof Live0 as(h0 & H & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
pose proof(account_witness_registered_owned input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns
Prefix D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Top & Al & Lim & _ & _ & _ & _ & _ & BsT & TsT & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(witness_word_kept s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(returning_marked_heap_floor after_block_read s t (w2n h) v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Top;rewrite Top in Hn;injection Hn as <-.
assert(Check:List.forallb(Qz257.entry_ok journal_key ws_member)(functions guestAst)=true /\
keeps_key journal_key ws_member after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns (block_key_address bs) (w2n w)
Le BSKey KeyLog _ Prefix (proj1 Gr) Ptr Top (proj1 Grow)
(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) Dom Byte (fun a Lw Hi _=>Keep a Lw Hi) LogBefore
(run_keeps_key _ _ (proj1 Check)(after_block_read,s) Code (proj2 Check) _ _ Run) Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(account_witness_index_separation input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v
D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa _ ltac:(lia) BT Ix Run Cut).
exact(conj(runtime_table_restriction s bs tx msg fence first owns _ Sub (proj1 Gr))(proj2 Gr)).
- split.
+ destruct(returning_marked_heap_floor after_block_read s t (w2n h) v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Top;rewrite Top in Hn;injection Hn as <-.
exact(proj2(packet_interval (set_clock k s0) s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w
Ptr Top Al Grow Dom Byte (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (after_block_read,s) Code eq_refl _ _ Run)
Name Keep (proj1 Gr) Cold Cache)).
+ split.
* destruct(regular_rows_older s t bs tx msg fence first owns h (proj1 Gr) Prefix Ptr Q Dom Byte (eq_trans TsT(eq_sym Ts))
(fun a Low High=>Keep a ltac:(lia) High))as(Storage & Rows).
exact(conj Storage(ex_intro _ top(conj Top(account_row_at_heap t bs tx msg fence first owns h top (proj1 Grt) Top Rows)))).
* destruct(reached_depth_record_order _ depth C To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(depth_witness_order depth s _ (path_code _ _ C _ _ To)Order0 Rel)as(fp & sp & Fp & Sp & Range).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite frame_slot_offset by lia;reflexivity).
split.
-- exact(eq_trans(witness_high_cell input ctxt s0 k en s t v nib (ev+n2w 112)%w h sp lower D Dispatch Visit
ltac:(lia) Ptr Max Sp ltac:(lia) U Pa Cut Bound ltac:(lia) Run) Link).
-- assert(Eq:forall i,i<=168 ->gas_cell t msg i=gas_cell s msg i).
{ intros;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Qz361c.

Module Qz361d.
Import Qz35bd Qz3611 Qz3612 Qz3613 Qz3618 Qz3619 Qz3617 Qz361b Qz361c Qzd6c.
Import Qz1e4b Qz7a1.
Import Qz18dd Qz1e54.
Import Qz35af Qz1e3b.
Import Qz1e45 Qz35b1 Qz987 Qz81c.
Import Qz35b2 Qz18dc.
Import Qz35b3 Qzd80 Qzd77 Qza01.
Import Qz35aa.
Import Qz35b4 Qzed0 Qz9f5 Qz876 Qz45f Qz1e33 Qz96.
Import Qz12dc.
Import Qz35b0 Qz79d Qz85b Qzde1 Qz37d Qz1e2 Qz257.
Import Qz30f.
Import Qz35a9 Qz18ce Qz1773 Qz18cb Qz791 Qz1d0 Qz489 Qz4f8 Qze8f.
Import Qzea3 Qz79a.
Import Qz35b5 Qz192c.
Import Qz35a7.
Import Qz359e.
Import Qz35a6 Qz190f.

Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet) msg fence first owns /\index_message_separation s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,add_interval
(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len).

Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal (after:S) frame:=
forall depth,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,calls_here site (strlit "set_delegation") args ->
reached depth_prepare depth site x ->Qz1d0.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->J frame call ->J frame y.

Theorem journal_helpers input ctxt s0 k (after depth:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz15.entry_call start process_child_tail after ->
wrapper_packet_origin start lower process_child_tail after msg packet ->Covered ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->active_child after frame ->mapped depth ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->

w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owns fence(w2n first-w2n fence) ->
(forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w) ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
delegation_journal after frame ->
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) ->
forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare depth site x ->Qz1d0.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq BSKey KeyLog LogBefore Region Order (_ & Plain) Auth NZ.
pose proof(proj1 Layout)as Rec.
assert(Ev:active_child depth frame)by(unfold active_child;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 M);
apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:active_child call frame).
{ unfold active_child;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare depth site x (proj1 M)depth_keeps_active Visit));exact Ev. }
unfold depth_helper in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- exact(Auth depth At Eq NZ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
pose proof(entry_reached depth_prepare depth site x _ args dispatch_body ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur (proj1 Data0))as(Recipient & Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
LogBefore call y o (path_mapped _ _ _ _ M Entry) Cur Rec Cells Data0 Region Eval Good Cut
(fun gate Re I=>Warm gate Re (proj1 I)) _).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> & _)|(k0 & t0 & m0 & -> & _)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,add_interval (message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->R b len)
by(intros b len O;exact(Inc b len (Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+ exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r (path_mapped _ _ _ _ M Entry) (Order call Entry) RegionR V H E Run Valid Init).
+ pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(entry_reached depth_prepare depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf) Writer NotCopy Other H E Run Valid Bound
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Sub)) Rec RegionR Init
(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower process_child_tail after p sub Decls Begin Origin (reached_trans _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub) Rec CoverR Early TxEnd
(conj _ _))).
* intros d res last Inside Exec Flow0 Budget Start.
pose proof(entry_reached dispatch_body call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(reached_trans _ _ _ _ _ _ FromCall Inside) CoverR BA AF AB BT Exec Flow0 Budget Start).
* intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_ <-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA (or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec (proj1(proj2(proj2(proj2(proj1 Data0))))) Recipient Phase CoverR Writer Other H V E Inside (or_intror eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last Qz987.transaction_reads fn setloc out result CoverR Rec MapA (or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qz987.transaction_reads
Mc Cur Rec (proj1(proj2(proj2(proj2(proj1 Data0))))) Recipient Phase CoverR Writer Other H V E Inside (or_introl eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(declaration_domain guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0 (reached_trans _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(dispatch_warm_set_caller u a name xs p loc sh (proj1(path_mapped _ _ _ _ M Leaf)) Writer E Inside).
Qed.

End Tail.
End Qz361d.

Module Qz361e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz85b Qz12c Qzd Qz257 Qz4f8 Qze9e Qzb Qz791 Qzde1 Qz12dc Qzd7d Qz37d Qz96 Qz136 Qze0d Qz176e Qzd9f Qz18cb Qz483 Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz18d6 Qz18dd Qz2ef Qz36b Qze8f Qze16 Qzda3 Qz30f Qz1d0 Qza14 Qz489 Qza1 Qz18ce Qz1773 Qz18d5 Qz34c Qz1e3 Qzf20 Qzf Qz15 Qz9f4 Qz1a0 Qz209 Qz1e3b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2c90 Qz35a0 Qz35a8 Qz35a7 Qz30e8 Qz3595 Qz359e Qz9b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35a9 Qz1dc4 Qz1daa Qz1de3 Qz85c Qz9c3 Qz248.
Local Example delegation_ws:keeps_key(strlit "ws")outside_state_init deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Theorem authorization_cache_at_loop (call head:S) written:
mapped call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
reached deleg_body call authorizations_loop head ->
heap_ptr_at call written ->written_frame call head written ->Data call ->
(registered_scan_tables head bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\
index_message_separation head msg) ->Data head.
Proof.
intros M Rec Region Path H (Names & Dom & Byte & (hp & h & P & Q & Le) & Keep)
((Gr & Ix) & (Cold & Cache) & Fields) Scan.
pose proof(proj1(proj1 Scan))as(top & os & fs & wm & Ptr & A & Max & _).
unfold heap_ptr_at in H,P,Q;rewrite H in P;injection P as <-.
unfold heap_ptr_at in Ptr;rewrite Ptr in Q;injection Q as <-.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 M) delegation_ws Path))as World.
split;[exact Scan|];split.
- refine(packet_cache_message_write start call head written top bs pl rows n bo arr tx log buf msg fence first packet 48
H Ptr A (conj Le Max) ltac:(lia) ltac:(lia) ltac:(lia) World _ Dom Byte _ Cold Cache).
+ intros k [-> | ->];apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
- refine(transfer_fields_message_write call head bs tx msg fence first addresses written top 48 ev owns (proj1 Gr) Region
H Ptr Le ltac:(lia) ltac:(lia) ltac:(lia) Dom Byte _ _ _ Fields).
+ apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
+ unfold gas_cell;apply Keep;right.
destruct Rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite frame_slot_offset by lia;change(scratchStart<=w2n ev+112);lia.
Qed.
End Depth.
End Qz361e.

Module Qz361f.
Import Qz819.
Import Qza1 Qz136 Qz79c.
Import Qzd80 Qzd77 Qz1839 Qz9f5 Qzf20.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz987 Qz1e4b Qz1e53 Qz1518 Qz9cc Qz12c Qz257 Qz4f8 Qz1e49 Qz1e4a Qz1e48 Qz791 Qz1dbd Qz1e4e Qz1e50 Qz7a1 Qz79d Qz18df Qz18de Qz1e54 Qz79c Qzde1 Qz45f Qz12dc Qzd7d Qz37d Qz45e Qze0d Qzd9f Qz26 Qz30c Qz18cb Qzeb4 Qz483 Qz1e Qz3ba Qz18fd Qz1e46 Qz1e4d Qz1e41 Qz1e44 Qz18e1 Qz1e47 Qz1e42 Qz18dd Qz18ea Qz1e45 Qz2ef Qz7ca Qz36b Qz79a Qz2008 Qz1e5b Qz30f Qz1d0 Qza14 Qz1e51 Qz18ce Qz1773 Qz18d5 Qz34c Qz1e3 Qzf Qz15 Qza01 Qz1e2 Qz1847 Qz1e3b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws
after depth call frame msg tx log buf dir floor fence first packet stop w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let owns:=add_interval(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\len=receipt_region_size bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bo<=w2n arr ->w2n pl+64<=w2n bs ->
w2n(block_key_address bs)+52<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz15.entry_call start process_child_tail after ->
opened_child_layout after frame ->reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->reached depth_prepare depth dispatch_body call ->
active_child call frame ->gas_cell call frame 112=Word msg ->ordinary_recipient_cells call msg bs ->
gas_cell call frame 168=Word w ->ordinary_warm_target call msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
lower<=clock(snd(evaluate(dispatch_body,call))) ->scan call ->
(forall q name xs u p loc sh r z,
dispatch_data_writer name=true ->name<>strlit "memcpy" ->dispatch_outer_site q name=true ->
calls_here q name xs ->reached dispatch_body call q u ->Qz1d0.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->finish_or_error r ->active_child sub frame ->
scan sub ->scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory sub a) /\
forall gate,reached dispatch_body call dispatch_alloc gate ->dispatch_warm_header gate frame msg.
Proof.
intros D start owns scan U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound Pl Bo
Origin Root Layout To Eq Entry Active L AtCall HandleCall (FieldCall & HeadCall) MsgBeforeTab TabBound Time Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ To Entry))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Mc);apply(scalar_frame_access call frame _ Mc (proj1 Layout));[lia|reflexivity|lia|reflexivity]).
assert(Ext:w2n msg+176<=scratchStart)by lia.
assert(PreCalls:forall q name xs u p loc sh r z,
dispatch_data_writer name=true ->name<>strlit "memcpy" ->dispatch_outer_site q name=true ->
calls_here q name xs ->reached dispatch_body call q u ->Qz1d0.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->finish_or_error r ->active_child sub frame ->
scan sub ->scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory sub a).
{ intros q name xs u p loc sh r z W NoCopy Outer H V En sub Ex Out Ac Reg.
pose proof(entry_reached dispatch_body call q u name xs p loc sh V H En)as Reach.
fold sub in Reach;pose proof(reached_return_time _ _ _ _ Reach)as Clock;rewrite Ex in Clock;cbn[snd]in Clock.
destruct(decide(name=strlit "compute_jumpdests"))as[->|OtherName].
{ pose proof(reached_trans _ _ _ _ _ _ Global V)as Seen.
assert(TimeU:lower<=clock u).
{ pose proof(evaluate_clock _ _ _ _ Ex);unfold sub in *;cbn[set_locals dec_clock set_clock clock]in *;lia. }
pose proof(initialized_bitmap_arenas start u q xs lower M (declaration_base _ _ _ D) U P H Seen TimeU)as Arena.
exact(bitmap_registered_scan u z xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen) Arena En Ex Out Reg (or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) Pl Bo). }
pose proof(reached_trans _ _ _ _ _ _ Global V)as Seen.
pose proof(entry_reached q u q u name xs p loc sh (reached_root _ _) H En)as Called.
refine(dispatch_account_scan u z lower q name xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen) W NoCopy OtherName H En Ex Out ltac:(lia) Reg
(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) Pl Bo _ _).
{ intros witness_state o1 t AtW Rw Fw Tw Gw.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ V(reached_trans _ _ _ _ _ _ Called AtW))))as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read witness_state pl D Origin Rel NibOrder)as(nib & Nw & Bound).
destruct(proj1(proj1 Gw))as(hp & os & fs & ws0 & Ptr & Al & Max & BsRoom & TxRoom & FenceRoom & MsgRoom & FirstRoom & _).
pose proof(block_key_above_record bs ltac:(lia))as KeyStart.
exact(ordinary_witness_scan input ctxt s0 k witness_state t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o1 D
(reached_trans _ _ _ _ _ _ Root Rel) Nw Bound Sponge PlBs ltac:(lia) BoArr FloorBound ltac:(lia) BufEnd Pl Bo U P Rw Fw Tw Gw). }
intros inner g argv a b0 locals0 sh0 o0 t0 Leaf NonEmpty It Hc Ec callee R Good Budget Gr.
pose proof(reached_trans _ _ _ _ _ _ Called It)as FromCall.
pose proof(reached_trans _ _ _ _ _ _ V FromCall)as Nested.
pose proof(entry_reached dispatch_body call inner a g argv b0 locals0 sh0 Nested Hc Ec)as Re.
destruct(decide(g=strlit "sk_make"))as[->|NonKey].
{ pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry Nested))as After.
exact(ordinary_storage_key_scan a t0 argv b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root After))
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet inner a D Origin After)
PlBs KeyBo KeyArr ltac:(lia) Ec R Good Gr). }
destruct Leaf as[Leaf|(FnSet & SetSite)].
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0 & Member & Eq0);apply bool_decide_spec in Eq0;subst g0.
cbn[map List.In]in Member;intuition congruence. }
destruct SetSite as[tab Shape].
destruct(decide(tab=transaction_code))as[->|OtherTable].
{ subst inner g;destruct Hc as[_ <-].
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry Nested))as After.
exact(ordinary_dispatch_code_set start a t0 b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M
(reached_trans _ _ _ _ _ _ Root After)
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet _ a D Origin After) Ec R Good Gr). }
assert(ColdOrWarm:((tab=Qz987.transaction_reads \/tab=block_reads) /\dispatch_low_address a bs) \/
tab=warm_addresses \/~dispatch_low_address a bs).
{ destruct(classic(dispatch_low_address a bs))as[Low|Away];[destruct tab;intuition congruence|auto]. }
destruct ColdOrWarm as[(ReadTable & Low)|Rest].
{ subst inner g;destruct Hc as[_ <-].
exact(ordinary_dispatch_address_set a t0 tab b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Global Nested)) ReadTable Low Ec R Good Gr). }
exfalso;assert(NoWarm:tab<>warm_addresses).
{ intros ->;subst inner;apply(outer_dispatch_cold q name xs W Outer H).
exact(dispatch_warm_set_caller u a name xs p loc sh (proj1(path_mapped _ _ _ _ Mc V)) W En It). }
destruct Rest as[Warm|Away];[contradiction|].
assert(ReadTable:tab=Qz987.transaction_reads \/tab=block_reads)by(destruct tab;intuition congruence).
assert(Primary:recipient_call_mark q=true).
{ pose proof(ordinary_creation_read_excluded call u frame msg bs q name xs (proj1 Mc) Active
(scalar_frame_access call frame 112 Mc (proj1 Layout) ltac:(lia) eq_refl) L AtCall V H)as Cold.
change(plain_dispatch_read q=false)in Cold;unfold dispatch_outer_site in Outer;rewrite W,Cold in Outer.
destruct(bool_decide(name=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
destruct(recipient_call_mark q);auto;discriminate. }
apply Away;subst inner;exact(primary_dispatch_read_key call u a frame msg bs q name xs p loc sh _ (proj1 Mc) Active
(scalar_frame_access call frame 112 Mc (proj1 Layout) ltac:(lia) eq_refl) L AtCall V H Primary En It ReadTable).
}
split;[exact PreCalls|].
intros gate AtGate.
assert(Dom:memaddrs call(frame+n2w 112)%w)by exact(scalar_frame_access call frame 112 Mc (proj1 Layout) ltac:(lia) eq_refl).
assert(Keep:forall a,warm_header_address frame msg w a ->memory gate a=memory call a).
{ refine(proj2(allocation_scan_prefix call gate frame msg w bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) fence first owns Mc Active (proj1 Layout) Cells Ext ltac:(lia) _ Live _ AtGate)).
- left;left;right;auto.
- intros qs fn argv Query HereQ us b1 l1 sh1 o1 t1 Seen (Gr & Words) Equery RunQ FlowQ.
unfold allocation_query_site in Query;apply orb_true_iff in Query as[Creation|Primary].
{ pose proof(ordinary_creation_read_excluded call us frame msg bs qs fn argv (proj1 Mc) Active Dom L AtCall Seen HereQ)as Bad;congruence. }
destruct(dispatch_recipient_call_key call us frame msg bs qs fn argv (proj1 Mc) Active Dom L AtCall Seen HereQ Primary)as(ptr & NamedQ & LoQ & HiQ).
pose proof(path_mapped _ _ _ _ Mc Seen)as Mu.
pose proof(entry_reached dispatch_body call qs us fn argv b1 l1 sh1 Seen HereQ Equery)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as ClockQ;rewrite RunQ in ClockQ;cbn[snd]in ClockQ.
assert(AcQ:active_child (set_locals l1(dec_clock us))frame).
{ unfold active_child;change(FLOOKUP(globals us)(strlit "ev")=Some(ValWord frame));rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mc) dispatch_keeps_ev Seen));exact Active. }
assert(SQ:scan(set_locals l1(dec_clock us))).
{ exact(registered_scan_same_data us (set_locals l1(dec_clock us)) bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns Mu eq_refl eq_refl eq_refl eq_refl
ltac:(left;left;right;auto) Gr). }
destruct(recipient_writer_site qs fn argv Primary HereQ)as(WQ & NoCopyQ & OuterQ).
split;[exact(proj1(PreCalls qs fn argv us b1 l1 sh1 o1 t1 WQ NoCopyQ OuterQ HereQ Seen Equery RunQ FlowQ AcQ SQ))|].
destruct(recipient_call_shape qs fn argv Primary HereQ)as(NameQ & ->).
destruct(passed_read_key us fn b1 l1 sh1 ptr (strlit "recipient")(proj1 Mu)NamedQ NameQ Equery)as(_ & KeyQ).
assert(SlotQ:gas_cell (set_locals l1(dec_clock us))msg 152=Word w).
{ unfold gas_cell;change(memory us (msg+n2w 152)%w=Word w);rewrite Words by(right;now left).
exact FieldCall. }
destruct(proj1(proj1 SQ))as(hq & osq & fsq & wsq & _ & _ & MaxQ & BsEnd & TxEnd & FenceEnd & MsgEnd & QEnd & _).
pose proof(block_key_above_record bs ltac:(lia))as KeyStart.
assert(Frames:forall a,warm_header_address frame msg w a ->memory t1 a=memory us a).
{ refine(primary_query_headers input ctxt s0 k us t1 lower qs fn _ b1 l1 sh1 o1 frame w bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first ptr D M
(reached_trans _ _ _ _ _ _ Global Inside) Mu Primary HereQ Equery KeyQ LoQ HiQ
(proj1 Layout) SlotQ ltac:(lia) Ext Sponge PlBs ltac:(lia) BoArr FloorBound ltac:(lia) BufEnd
Pl Bo KeyBo KeyArr ltac:(lia) U P _ _ _ RunQ FlowQ ltac:(lia) SQ).
- intros inner0 u1 Rel;exact(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet inner0 u1 D Origin
(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel)))).
- intros u1 Rel;exact(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read u1 pl D Origin
(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel))) NibOrder).
- intros u1 o2 t2 Rel _ _ _;exact(ordinary_witness_scratch_cap start after depth u1 frame (proj1 M)
(reached_trans _ _ _ _ _ _ Root To) Eq Layout (reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel))). }
intros a Member;exact(eq_trans(Frames a Member)(Words a Member)). }
exists w;unfold ordinary_warm_target,gas_cell in *;split;[|split];
rewrite Keep by(unfold warm_header_address;auto);assumption.
Qed.

Lemma gate_ownership {F}(s:state 64 F) bs tx msg fence first owns
(base:word 64->N->Prop) (bo arr packet stop:word 64):
runtime_tables_owning s bs tx msg fence first owns ->
(forall b len,base b len ->owns b len) ->
owns (block_key_address bs)(receipt_region_size (block_key_address bs) arr) ->
owns packet(w2n stop-w2n packet) ->
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr ->
runtime_tables_owning s bs tx msg fence first
(add_interval(fun b len=>base b len \/ (b=bo /\len=receipt_region_size bo arr)) packet stop).
Proof.
intros(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & Bl & Tr & Wa & (Gr & Distinct) & ND & Bounds)
Sub Big Pack Low High.
exists hp,os,fs,wm;do 13(split;[assumption|]);split;[split;[|exact Distinct]|split;[exact ND|]].
- intros r Ir;destruct(Gr r Ir)as(Ready & Avoid);split;[exact Ready|].
intros b len c l [[Base | (-> & ->)]|(-> & ->)] Seg.
+ exact(Avoid _ _ _ _ (Sub _ _ Base) Seg).
+ destruct(Avoid _ _ _ _ Big Seg);unfold receipt_region_size,segment_apart in *;[left|right];lia.
+ exact(Avoid _ _ _ _ Pack Seg).
- intros b len [[Base | (-> & ->)]|(-> & ->)].
+ exact(Bounds _ _ (Sub _ _ Base)).
+ pose proof(Bounds _ _ Big);unfold receipt_region_size in *;lia.
+ exact(Bounds _ _ Pack).
Qed.
End Qz361f.

Module Qz3620.
Import Qz1847 Qz45e.
Import Qz361f Qz1839 Qzf20 Qz30c Qz7ca Qz18d5 Qz1e47.
Import Qz1e4b Qz7a1.
Import Qz1e50 Qze9e Qz1e48 Qz35bd Qze0d.
Import Qz18dd Qz1e54.
Import Qz35af Qz1e3b.
Import Qz1e45 Qz35b1 Qz987 Qz81c.
Import Qz35b2 Qz18dc.
Import Qz35b3 Qzd80 Qzd77 Qza01.
Import Qz35aa.
Import Qz35b4 Qzed0 Qz9f5 Qz876 Qz45f Qz1e33 Qz96.
Import Qz12dc.
Import Qz35b0 Qz79d Qz85b Qzde1 Qz37d Qz1e2 Qz257.
Import Qz30f.
Import Qz35a9 Qz18ce Qz1773 Qz18cb Qz791 Qz1d0 Qz489 Qz4f8 Qze8f.
Import Qzea3 Qz79a.
Import Qz35b5 Qz192c.
Import Qz35a7.
Import Qz359e.
Import Qz35a6 Qz190f.

Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).

Definition initial_dispatch_sites (after:S) (frame:word 64):=
(forall depth,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
~(exists te,gas_cell depth msg 8=Word te /\gas_cell depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,calls_here site (strlit "set_delegation") args ->
reached depth_prepare depth site x ->Qz1d0.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->Data frame call ->
Data frame y /\forall w,gas_cell after frame 168=Word w ->ordinary_warm_target after msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
forall a,authorization_header_address frame msg w a ->memory y a=memory x a).

Theorem initialized_dispatch_sites input ctxt s0 k (after last:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(block_key_address bs)+52<=w2n bo ->
w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz15.entry_call start process_child_tail after ->opened_child_layout after frame ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns (block_key_address bs)(receipt_region_size (block_key_address bs) arr) ->
owns packet(w2n stop-w2n packet) ->
mapped after ->frame_record frame ->gas_cell after frame 112=Word msg ->
message_warm_handle after frame msg ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->w2n stop<=scratchStart ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
owns fence(w2n first-w2n fence) ->Data frame after ->
initial_dispatch_sites after frame ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link (w & Ev & Slot & Handle) Recipient (w' & Target & Floor & Msg & Bound)
Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as <-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:active_child depth frame)by(unfold active_child;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);
apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:gas_cell depth frame 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Facts:ordinary_recipient_cells en msg bs /\gas_cell en frame 168=Word w /\ordinary_warm_target en msg w).
{ refine(dispatch_seed_from_delegation depth en frame msg bs w Md Cur Cells Rec DepthLink _
ltac:(unfold gas_cell;rewrite Mem;exact Slot) _ Floor ltac:(lia) _ Entry).
- destruct Recipient as(ptr & Low & High & Src & Dest);exists ptr;unfold gas_cell in *;rewrite Mem;auto.
- unfold ordinary_warm_target,gas_cell in *;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(delegation_entry_memory depth x q args (proj1 Md)Visit Here) Same)as Copy.
pose proof(entry_reached depth_prepare depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ To Inside)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,gas_cell depth msg 8=Word te /\gas_cell depth te 152=Word(n2w 0)).
{ intros(te & Env & Zero).
pose proof(empty_depth_no_delegation depth x frame msg te q (proj1 Md) Cur
(scalar_frame_access depth frame 112 Md Rec ltac:(lia) eq_refl) DepthLink Env Zero Visit)as Bad.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in *.
assert(Ac:active_child c frame)by(unfold active_child;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));
rewrite (f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
after c Rec Region M (f_equal snd Copy) (reached_domain _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit) _ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia) Ac Prior)
w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0 & Slot0 & Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables & Cat) & Sep).
pose proof Tables as(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & _).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia) BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite <-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia) ltac:(lia) Origin Root Layout To Same Entry Active
(proj1(proj2(proj2(proj2 Init)))) Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock)
(conj(conj Small Cat)Sep)) gate AtGate).
Qed.
End Tail.
End Qz3620.

Module Qz3621.
Import Qz360d Qz3610 Qz3611 Qz361d Qz281 Qzd6c.
Import Qz361e Qz3620 Qz1e5c Qz1de3 Qz1dab Qz1dc4 Qz1dc1 Qz85c Qz847 Qz186a Qz487 Qz190 Qza0.
Import Qz1847 Qz45e.
Import Qz361f Qz1839 Qzf20 Qz30c Qz7ca Qz18d5 Qz1e47.
Import Qz1e4b Qz7a1.
Import Qz1e50 Qze9e Qz1e48 Qz35bd Qze0d.
Import Qz18dd Qz1e54.
Import Qz35af Qz1e3b.
Import Qz1e45 Qz35b1 Qz987 Qz81c.
Import Qz35b2 Qz18dc.
Import Qz35b3 Qzd80 Qzd77 Qza01.
Import Qz35aa.
Import Qz35b4 Qzed0 Qz9f5 Qz876 Qz45f Qz1e33 Qz96.
Import Qz12dc.
Import Qz35b0 Qz79d Qz85b Qzde1 Qz37d Qz1e2 Qz257.
Import Qz30f.
Import Qz35a9 Qz18ce Qz1773 Qz18cb Qz791 Qz1d0 Qz489 Qz4f8 Qze8f.
Import Qzea3 Qz79a.
Import Qz35b5 Qz192c.
Import Qz35a7.
Import Qz359e.
Import Qz35a6 Qz190f.

Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition journal_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached Qz15.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last.

Theorem delegation_from_journal_loop (after:S) frame:
mapped start ->reached Qz15.entry_call start process_child_tail after ->
frame_record frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->message_warm_handle after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n log+journal_bytes<=w2n tx ->
journal_authorization_loop after frame ->
delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient (tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active (Live & Fee & Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) To)as Md.
pose proof(eq_trans(delegation_entry_memory depth x site args (proj1 Md)Visit Here) Eq)as Copy.
assert(Same:memory_globals call=memory_globals after)by exact Copy.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof(entry_reached depth_prepare depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ Md Visit)) Fn Look)as Shape;subst body.
assert(Rd:eval call authorization_msg=Some(ValWord msg)).
{ apply(frame_slot_read call frame 112 msg Active (scalar_frame_access call frame 112 Mc Rec ltac:(lia) eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:ordinary_recipient_cells call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold gas_cell in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=preparation_outcome raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[finish_or_error]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(authorization_count_cut call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet)msg fence first owns
Mc (proj1 Live) Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & CountKeep & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names & Dom & Byte & (hp & h & P & Q & Le) & Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns (proj1(proj1(proj1 Live)))
Region H Q Le _ _ Dom Byte _ LogBefore CountKeep Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same (ex_intro _ depth(conj To(conj Eq Inside))) Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia) Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region
(mapped_preserved _ head _ _ Run (path_mapped _ _ _ _ Mc Site)) (f_equal (@globals _ _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End) _ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal (@memory _ _) End:memory y=memory last)).
Qed.
End Tail.
End Qz3621.

Module Qz3622.
Import Qz3611 Qza0.
Import lemmas.
Import Qz35a9 Qz3610 Qz30fc Qz360e Qzdec Qz281 Qzd6c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz85b Qz12c Qzd Qz257 Qz4f8 Qze9e Qzb Qz791 Qzde1 Qz12dc Qzd7d Qz37d Qz96 Qz136 Qze0d Qz176e Qzd9f Qz18cb Qz483 Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz18d6 Qz18dd Qz2ef Qz36b Qze8f Qze16 Qzda3 Qz30f Qz1d0 Qza14 Qz489 Qza1 Qz18ce Qz1773 Qz18d5 Qz34c Qz1e3 Qzf20 Qzf Qz15 Qz9f4 Qz1a0 Qz209 Qz1e3b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2c90 Qz35a0 Qz35a8 Qz35a7 Qz30e8 Qz3595 Qz359e Qz9b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+journal_bytes<=w2n tx.

Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation D:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma same_journal (s t:S):
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee St.
pose proof Gr as(hp & old & fresh & warm & Ptr & _).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _) ltac:(now rewrite Gl) ltac:(now rewrite Gl) Dom Byte _ Bound ltac:(now rewrite Gl) Fee St).
intros;now rewrite (f_equal fst Eq:memory t=memory s).
Qed.

Theorem depth_replay (after depth finish handler:S) v:
runtime_tables_owning after bs tx msg fence first owns ->
fee_links tx log after ->untouched_storage after tx fence ->
reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
mapped depth ->active_child depth ev ->frame_record ev ->handler_frame_cells ev ->
D depth ->owns fence(w2n first-w2n fence) ->
evaluate(depth_prepare,depth)=(preparation_outcome true v,finish) ->
lower<=clock finish ->state_frame handler=state_frame finish ->
(forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare depth site x ->Qz1d0.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->J call ->J y) ->

fee_links tx log handler /\untouched_storage handler tx fence.
Proof.
intros Gr Fee St Hit Eq M Active Rec Cells Data Own Run Cut Same Calls.
pose proof(same_journal after depth Gr Own Eq (reached_domain _ _ _ _ Hit)
(Qze0d.reached_byte_order _ _ _ _ Hit) Fee St)as Seed.
destruct(depth_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
Bound depth finish _ M Active Rec Cells (conj Data Seed) Own Run ltac:(simpl;auto) Cut Calls)as(F & Links & Stored).
refine(same_journal finish handler (proj1(proj1(proj1 F))) Own _ _ _ Links Stored).
- exact(f_equal memory_globals Same).
- exact(f_equal memaddrs Same).
- exact(f_equal be Same).
Qed.
End Depth.
End Qz3622.

Module Qz3623.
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
Import Qzd7f Qz12c Qz1ef8 Qz1741 Qz96 Qzd6c Qzdec Qz281 Qz2e71 Qz160e Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e Qz18b3.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz30fc Qzdfe Qzf20 Qz1a8a Qz1ef6.
Lemma fee_links_allocation {F}(e site:state 64 F)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->
table_heap_frame e site hp top ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->fee_links tx log site.
Proof.
intros Group [H Last Al [Grow _] Bs Ts D B Keep] Below Key (Links & OldJournal).
pose proof Group as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
split.
- refine(payment_links_packet e site bs tx msg fence first hp top owns hp 0 Group H Last Grow ltac:(lia)
(or_intror eq_refl) Bs Ts D B _ Links).
intros x Bound _;exact(Keep x Bound).
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
unfold contained_word in In;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz3623.

Module Qz3624.
Import Qz18b7 Qz1e76.
Import panLang.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cd5 Qz1f0b Qz1cdf Qz30f0 Qzd81 Qzf20.

Import Qz20f7 Qz257 Qz258 Qzb Qz345 ProtectedGlobal Qz1570 Qz1e Qz12c Qz1210 Qz45e.
Import pan_commonProps.


Import Qz3591 Qz1574 Qz1575.
Import list.


Import Qz3592 Qz3594 Qzdff Qz1d0 Qza0 Qz2ef.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz159f Qzf51 Qzf52 Qzf50 Qzf53 Qze16 Qz3ba Qzd9f Qz7ca Qz136 Qz258 ProtectedGlobal Qz257 Qz7f7 Qzb Qz2c1 Qz15 Qz1e Qz2ef Qzf Qzd Qz1dd Qz1d0 Qza1 Qza0 Qz1e3.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz3595 Qz15a1 Qz2dbf.
Import Qzd77 Qzd Qz190f Qz174c Qz17d2 Qz1935 Qz483 Qz1e Qz2ef Qz95a Qz30f Qz1d0 Qz3318 Qz3315 Qz1a95 Qz18bb Qzf Qz819 Qz1a0 Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.

Import Qz1a94 Qz193b Qz1a70 Qz1934 Qz432 Qz1a82 Qz1ef6 Qz3591.


Import Qz3599 Qzc7 Qz281 Qz35bc Qz3bb Qz1a95.
Local Example restore_keeps_ev:
call_global_check (strlit "ev")(preserves_key (strlit "ev") 9)(function_body guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem replay_handler_cache (start h t:S) child msg bank rv bs pl rows n bo arr tx log buf address fence first floor packet:
mapped h ->frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->
has_word h(strlit "prep_reservoir")bank ->
caller_table_links h ->creation_journal_bounds bs tx log bo arr floor ->
floored_live h bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
cache_journal_clear h bs arr tx log ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
process_cache_exit start h bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Mh Fr Ev Msg Bank Links Bounds (prior & Live & Floor) Clear Eval Init.
destruct(returning_handler_error_word h t _ Eval)as(err & Err).
destruct(returning_handler_cleanup h t _ Eval)as(_ & EndRun);rewrite(proj2 cleanup_order)in EndRun.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl EndRun)as(u & Call & Rest).
pose proof(mapped_preserved _ _ _ _ Call Mh)as Mu.
assert(Both:process_cache_exit start u bs arr tx msg fence first packet /\active_child u child /\locals u=locals h).
{ destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & value & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn Look)as ->.
set(en:=set_locals ls(dec_clock h))in *.
split.
- apply(process_exit_frame start z (set_locals (locals h) z) bs arr tx msg fence first packet eq_refl).
refine(restore_process_cache start en z bs pl rows n bo arr tx log buf address msg fence first floor packet value prior
Mh (caller_table_links_frame h en eq_refl Links) Bounds (rollback_live_p_frame h en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live) Floor _ Body _).
{ intros world item Cache Place b len Seg Up Late count i hp r N Lt Slot H Ready No.
exact(Clear world item (live_cache_same en h world item Cache eq_refl eq_refl eq_refl) Place b len Seg Up Late
count i hp r N Lt Slot H (reusable_ready_frame en h hp r eq_refl Ready) No). }
exact(process_exit_frame start h en _ _ _ _ _ _ _ eq_refl Init).
- split;[|reflexivity].
change(active_child z child);unfold active_child.
rewrite(full_globals_sound (strlit "ev") _ (preserves_key_sound (strlit "ev") 9) _ restore_keeps_ev en z _ (proj1 Mh) Body).
exact Ev. }
destruct Both as((world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place &
(hp & Ptr & A & Cap & Low & Ready) & Gap & Apart & Tables) & Evu & Names).
assert(Keys:forall k,List.In k (map strlit ["ws";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;pose proof handler_cache_keys_ok as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 4) cleanup_stores (Check k I) u t _ (proj1 Mu) Rest). }
assert(Words:forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Lo Ne;refine(cleanup_heap_word u t child msg bank err rv a Mu Fr Evu _ _ _ Lo Ne Rest);
unfold has_word;rewrite Names;assumption. }
pose proof Tables as(top & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory u a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite frame_slot_offset in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame u t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+ exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(cache_regions_frame u t hp hp world item Ready (N.le_refl _) (Keys _ (or_introl eq_refl)) Dom Byte _).
intros b len a Reg Cell;pose proof(cache_regions_fit u hp world item Low Ready b len Reg)as Fit.
unfold contained_word in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold segment_apart in MsgGap;lia.
+ split;[exact Gap|split;[exact Apart|]].
refine(runtime_message_field_frame u t bs tx msg fence first owns hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia)
Tables Region Ptr Top A (conj(N.le_refl _)Cap) _ Dom Byte Keep).
intros k [-> | ->];apply Keys;cbn;tauto.
Qed.
End Qz3624.

Module Qz3625.
Import Qzd8c.
Import Qza1.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd80 Qz18b7 Qzd77 Qz12c Qzd Qz788 Qz190f Qz1cfd Qz1b78 Qz2daa Qz12dc Qzd7d Qz13c3 Qz45e Qz96 Qz136 Qz2dba Qz2dbc Qz13c4 Qzc4 Qze0d Qzd9f Qz26 Qzd6c Qz377 Qz483 Qz1e Qz959 Qz869 Qz2ef Qz7ca Qz36b Qz81c Qzd78 Qz95a Qz375 Qz118d Qz1dd Qz30f Qz1d0 Qz2db7 Qza0 Qz1a8b Qz35a1 Qz35a2 Qz190a Qz18bb Qz18c0 Qz1b47 Qz18d5 Qz2db8 Qz2db9 Qz1c5e Qz1e3 Qzf Qz819 Qz15 Qz1a0 Qzdfe Qz13c7 Qz1e2 Qz1b46 Qz1847 Qz18b3.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import Qz359e Qz35a6 Qz30e8 Qz192c Qz1e91 Qz1f0b Qzd80 Qzf20 Qza0.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.


Import Qz35a7 Qz18c6 Qz18c4 Qz1869 Qz80b Qzd7b Qz1905 Qz1a0 Qz9b.
Import alignment.
Import lemmas.


Import Qz2cc0 Qz2cbe Qz2cbf Qz1dc4.

Lemma wrapper_tx_rows (s en after:S) bs tx msg fence first packet stop h owns:
message_tables_owning s bs tx msg fence first owns ->
cold_message_rows s bs tx fence ->
table_heap_frame s en packet stop ->table_heap_frame en after h h ->
tx_rows_ready after tx.
Proof.
intros (p & _ & _ & _ & H & _ & _ & _ & Tx & Fm & Mf & Fp & _) Cold
[Ptr Top _ [Mono _] _ _ Dom Byte Keep]
[Ph Th _ _ _ _ D B K].
pose proof(eq_trans(eq_sym H)Ptr)as EPtr;injection EPtr as <-.
pose proof(eq_trans(eq_sym Top)Ph)as EPh;injection EPh as <-.
pose proof(tx_rows_of_cold s bs tx fence p Cold H ltac:(lia))as R.
pose proof(tx_rows_ready_low s en tx p stop R H Top Mono Dom Byte ltac:(lia) Keep)as Mid.
exact(tx_rows_ready_low en after tx stop stop Mid Top Th (N.le_refl _) D B ltac:(lia) K).
Qed.

Lemma loop_head_tx_rows (after call head:S) tx written:
tx_rows_ready after tx ->memory_globals call=memory_globals after ->
memaddrs call=memaddrs after ->be call=be after ->
heap_ptr_at call written ->w2n tx+72<=w2n written ->
written_frame call head written ->tx_rows_ready head tx.
Proof.
intros Rd Eq D B H Fit (_ & Dh & Bh & (hp & top & Hp & Ht & Le) & Keep).
pose proof(eq_trans(eq_sym H)Hp)as EHp;injection EHp as <-.
assert(Ha:heap_ptr_at after written)by(unfold heap_ptr_at;rewrite<-(f_equal snd Eq:globals call=globals after);exact H).
assert(R:tx_rows_ready call tx).
{ refine(tx_rows_ready_low after call tx written written Rd Ha H (N.le_refl _) D B Fit _).
intros a _;rewrite(f_equal fst Eq:memory call=memory after);reflexivity. }
exact(tx_rows_ready_low call head tx written top R H Ht Le Dh Bh Fit (fun a Bound=>Keep a(or_introl Bound))).
Qed.
End Qz3625.

Module Qz3626.
Import Qz21cc.
Import Qz13fc Qz14fd.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3342.
Import Qz1ce7 Qz34bf Qzd77 Qzd80 Qz170b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qza12 Qz15d0 Qz1cd5 Qz1f0b Qz30e8 Qz3595 Qz20f7 Qz1f5c Qz1314 Qz3124 Qzc46.
Import Parameters.


Import Qz35d6 Qz2cad Qz1a70 Qz18d2.
Definition cache_below (s:S) cut:=
forall world item,live_cache s world item ->witness_storage_cache s cut world item.

Lemma cache_below_seed (s:S) cut:heap_ptr_at s cut ->cache_below s cut.
Proof.
intros H w i (h & Ptr & _ & _ & _ & Ready).
pose proof(heap_fold s cut h H Ptr)as ->;exact Ready.
Qed.

Lemma packet_lookup (start s t:S) hp top cut bs pl rows n bo arr tx log buf msg fence first packet
(other:word 64->N->Prop):
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
w2n bs<=w2n cut ->w2n cut<=w2n hp ->
(forall a,w2n a+8<=w2n cut ->memory t a=memory s a) ->
lookup_kept s t bs tx msg other ->cache_below s cut ->
runtime_tables_owning s bs tx msg fence first other ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
cache_below t cut /\creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Bound Span Mem Read Below More
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof(Below world item Live)as Old.
pose proof(witness_cache_word_frame s t cut cut world item Old (N.le_refl _) Dom Byte W (fun a _=>Mem a))as NewCut.
assert(New:live_cache t world item).
{ pose proof Live as(_ & _ & _ & _ & Low & _).
exists top;exact(conj Top(conj Al(conj(proj2 Grow)(conj Low
(witness_cache_word_frame s t cut top world item Old ltac:(lia) Dom Byte W (fun a _=>Mem a)))))). }
assert(P:cache_placed t world bs).
{ destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Old as(_ & (_ & Slot) & Size & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros;apply Mem;lia. }
assert(Frame:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X).
{ intros X RT.
pose proof(join_reservations s bs tx msg fence first other X More RT)as Both.
pose proof(runtime_read_transport s t bs tx msg fence first other _ hp top Both (fun _ _ O=>or_introl O)
H Read Top Al Grow BG TG Dom Byte)as Next.
exact(runtime_table_restriction t bs tx msg fence first _ X (fun _ _ O=>or_intror O)Next). }
split.
- intros w i Actual;destruct(live_cache_unique t world item w i New Actual)as(-> & ->);exact NewCut.
- split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qz3626.

Module Qz3627.
Import Qz145a.
Import Qz21cc.
Import Qz13fc Qz14fd.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3342.
Import Qz1ce7 Qz34bf Qzd77 Qzd80 Qz170b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qza12 Qz15d0 Qz1cd5 Qz1f0b Qz30e8 Qz3595 Qz20f7 Qz1f5c Qz1314 Qz3124 Qzc46.
Import Parameters.


Import Qz35d6 Qz2cad Qz1a70 Qz18d2.

Import Qz3626 Qz35a8.
(* A cache may be mutated later in execution. During authorization, keeping
   the storage table's placement words is enough to retain its old bound. *)
Lemma cache_below_instance (s t:S)cut world item:
cache_below s cut ->live_cache s world item ->live_cache t world item ->cache_below t cut.
Proof.
intros Low Old New w i Actual.
destruct(live_cache_unique t world item w i New Actual)as(-> & ->).
destruct(Low world item Old)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit & _).
destruct New as(_ & _ & _ & _ & _ & W & Slot & B & Room & Base & Width & Stride & Min & K & N & O & _ & Body).
exact(conj W(conj Slot(conj B(conj Room(conj Base(conj Width(conj Stride(conj Min(conj K(conj N(conj O(conj Limit Body)))))))))))).
Qed.

Lemma cache_below_header (s t:S) cut world item bs:
cache_below s cut ->live_cache s world item ->cache_placed s world bs ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
cache_below t cut.
Proof.
intros Low Old (_ & _ & _ & tab & _ & _ & _ & _ & Eq & Span & _) G Keep w i New.
pose proof Old as(h & _ & _ & _ & _ & Key & (_ & Field) & _ & Room & Ready).
pose proof New as(top & _ & _ & _ & _ & Key' & (_ & Field') & _ & _ & Ready').
rewrite G,Key in Key';injection Key' as <-.
unfold gas_cell in Field,Field';rewrite Eq in Field;injection Field as ->.
rewrite Keep in Field' by(rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia).
rewrite Eq in Field';injection Field' as Addr.
assert(Word:forall j,j<=80 ->read_table_word t (table_address item) j=read_table_word s (table_address item) j).
{ intros j J;unfold read_table_word,gas_cell;rewrite Keep;[reflexivity| |];rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
assert(Id:i=item).
{ rewrite <-(read_reusable_instance t top i (fresh_instance_is_reusable t top i Ready')),<-Addr.
rewrite <-(read_reusable_instance s h item (fresh_instance_is_reusable s h item Ready))at 2.
unfold read_table_instance;repeat rewrite Word by lia;reflexivity. }
subst i;exact(cache_below_instance s t cut world item Low Old New world item New).
Qed.
End Qz3627.

Module Qz3628.
Import Qz145a.
Import Qz21cc.
Import Qz13fc Qz14fd.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3342.
Import Qz1ce7 Qz34bf Qzd77 Qzd80 Qz170b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qza12 Qz15d0 Qz1cd5 Qz1f0b Qz30e8 Qz3595 Qz20f7 Qz1f5c Qz1314 Qz3124 Qzc46.
Import Parameters.


Import Qz35d6 Qz2cad Qz1a70 Qz18d2.

Import Qz3626 Qz35a8.

Import Qz3627 Qz1e50 Qz18d5 Qz45e Qzd44 Qz1847 Qz130e Qz1dc4 Qz1de3 Qz85c Qz9c3 Qz248 Qz257 Qz1e Qz489 Qza1 Qze0d.

Definition auth_band (start:S) (bs a:word 64):=
w2n a+8<=w2n bs /\w2n sponge_frontier<=w2n a /\digit_workspace_before start a /\input_nibble_order start a.

Lemma auth_band_cases (start:S) bs pl bo frame msg tab a:
(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a ->
(wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a) \/auth_band start bs a.
Proof. tauto. Qed.

Local Example auth_ws:keeps_key(strlit "ws")outside_state_init deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma authorization_cache_bound (start after call head u:S) q ls bs arr tx msg fence first packet written:
mapped call ->memory_globals call=memory_globals after ->
heap_ptr_at call written ->written_frame call head written ->w2n bs<=w2n written ->
reached deleg_body call q u ->
process_cache_exit start after bs arr tx msg fence first packet ->
(forall a,auth_band start bs a ->memory(set_locals ls(dec_clock u))a=memory head a) ->
cache_below(set_locals ls(dec_clock u))written.
Proof.
intros M Eq H (_ & _ & _ & _ & Words) Bound Path
(world & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live & _) Keep.
assert(G:globals call=globals after)by exact(f_equal snd Eq).
assert(Ptr:heap_ptr_at after written)by(unfold heap_ptr_at in *;now rewrite <-G).
refine(cache_below_header after _ written world item bs (cache_below_seed _ _ Ptr) Live Place _ _).
- change(FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals after)(strlit "ws")).
rewrite (proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 M) auth_ws Path)),G;reflexivity.
- intros a Lo Hi;rewrite Keep.
+ rewrite Words by(left;lia);now rewrite(f_equal fst Eq:memory call=memory after).
+ destruct Work as(Front & _ & (digits & Hp & Early) & nib & Nib & NibEarly).
split;[exact Hi|split;[lia|split]].
* intros d Hd;unfold heap_ptr_at in Hp,Hd;rewrite Hp in Hd;injection Hd as <-;lia.
* intros k K;rewrite Nib in K;injection K as <-;lia.
Qed.
End Qz3628.

Module Qz3629.
Import Qz12c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf43 Qz489 Qz785 Qza1 Qz2ef Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3.
Open Scope N_scope.

Import Qz18d7 Qz78f Qz505 Qza2 Qzf Qzd Qza14 Qz487 Qz483 Qz12dc Qze0d Qz1e2.
Local Opaque evaluate guest_table guestAst.


Import Qz85c Qz1de3.

Import SourceSemantics Parameters.
Import Qz1dac Qz1de4 Qz1de5 Qz1de2 Qz1773 Qz18ce Qz18cb Qz186a Qz1dab Qz847 Qz96 Qz1a0 Qz9b Qze0d.

Import Qz1974 Qz1029 Qz1e5f Qz1daa.

Import Qz1e60 Qz35a9 Qz35a8 Qz35a0 Qz136 Qz4f8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz15d0 Qz197e Qzf20 Qzd81 Qzc45 Qzd80 Qz819 Qzdff Qz2c9e.
Section LoopRegions.
Context (start head:S) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex.

Local Definition Inv (s:S):=layout s /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a.
(* The address reservation used by the eventual transfer stays fixed.
   The runtime group may reserve another temporary key during a read. *)
Definition reserved_loop_live u:=Inv u /\Data u.

Theorem reserve_loop (s:S) fresh:
reserved_loop_live s ->runtime_tables_owning s bs tx msg fence first fresh ->
(authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first fresh s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first fresh /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a) /\
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end fresh ev addresses s.
Proof.
intros (((hp & a0 & b0 & X & H & A & Cap & Pair & Bound & Pre & Cov & RC & Idx) &
((RT & Cat) & Sep) & Tb & Wt) & _ & Rest) New.
split;[split;[|exact(conj(conj(conj New Cat)Sep)(conj Tb Wt))]|exact(conj(conj(conj New Cat)Sep)Rest)].
exists hp,a0,b0,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[exact Pair|split;[exact Bound|split;[exact Pre|split]]]]]].
2:{ exact(conj(read_covered_scan_swap s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns fresh X New RC)Idx). }
intros h' os' fs' ws' H' O' R' W' Group'.
destruct RT as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _).
unfold heap_ptr_at in Ptr,H';rewrite Ptr in H';injection H' as <-.
assert(Os:os=os').
{ apply(bound_reusable_rows_unique s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(bound_reusable_rows_unique s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))). }
assert(Ws:ws0=ws').
{ apply(bound_reusable_rows_unique s h h msg _ ws0 ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_intror I)))). }
subst os' fs' ws'.
exact(Cov h os fs ws0 Ptr O R W Group).
Qed.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Lemma reserved_loop_same s t:mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
reserved_loop_live s ->reserved_loop_live t.
Proof.
intros M E D B (A & C);split.
- destruct A as(L & Gr & Pair & Words).
pose proof Pair as(h & a & b & Ptr & Al & Max & _).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
split;[|split;[exact(registered_scan_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+ refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h h Ex L (proj2 Gr) M Ptr Top Al (conj (N.le_refl _) Max) _ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+ exact(authorization_tables_frame s t written second h h Pair Ptr Top Al ltac:(lia) D B (fun c _ _=>f_equal(fun m=>m c)Mem) ltac:(lia)).
+ intros;rewrite Mem;auto.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses s t rec owned M (f_equal snd E) D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Lemma reserve_forget s:reserved_loop_live s ->
authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch s /\Data s.
Proof.
intros ((L & Rest) & Dat);exact(conj(conj(authorization_layout_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Ex L)Rest)Dat).
Qed.
End LoopRegions.
End Qz3629.

Module Qz362a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf43 Qz489 Qz785 Qza1 Qz2ef Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3.
Import Qz18d7 Qz78f Qz505 Qza2 Qzf Qzd Qza14 Qz487 Qz483 Qz12dc Qze0d Qz1e2.
Import Qz85c Qz1de3.
Import Qz1974 Qz1029.
Import Base.
Import words alignment.
Import lemmas.
Import Qzb Qz1033 Qz1283 Qz125c Qz953 Qz102a Qz1029 Qz1038 Qz1d0 Qz1dd.
Import Qz1de3 Qz1d1 Qz10e2 Qz1dff Qz1e2 Qz30f Qz1974.
Import Qz1e00 Qz8a Qz22 Qz186a Qz4a3 Qz2fc Qz16f2 Qzd Qz1e Qz2ef Qzf Qz96 Qza0 Qz1cad Qz1cae Qz80b Qz819.
Import SourceSemantics Parameters.
Import Qz30a Qz1857 Qz306 Qz5d7 Qz633 Qz5d8 Qz5d6 Qz432 Qz5d4.
Import Qz30c Qz15 Qz79e Qz463 Qz464 Qz1ee Qz309 Qz248 Qz12dc Qza14 Qz1e3 Qz9b Qz1a0.
Import Qz1de4 Qz1e01.
Open Scope N_scope.

Import Qz2c93.
Definition outside_capture f:=writer_nowarm f &&negb(bool_decide(f=strlit "validate_authorization_checks")).
Lemma outside_capture_cases f:outside_capture f=true ->
writer_nowarm f=true /\f<>strlit "validate_authorization_checks".
Proof.
unfold outside_capture;intros W;apply andb_prop in W as(A & N);split;[exact A|intros ->;discriminate N].
Qed.






Import Qz2c96 Qz2c95 Qz1e86.
End Qz362a.

Module Qz362b.
Import Qz362a.
Import Qz12c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf43 Qz489 Qz785 Qza1 Qz2ef Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3.
Open Scope N_scope.

Import Qz18d7 Qz78f Qz505 Qza2 Qzf Qzd Qza14 Qz487 Qz483 Qz12dc Qze0d Qz1e2.
Local Opaque evaluate guest_table guestAst.


Import Qz85c Qz1de3.

Import SourceSemantics Parameters.
Import Qz1dac Qz1de4 Qz1de5 Qz1de2 Qz1773 Qz18ce Qz18cb Qz186a Qz1dab Qz847 Qz96 Qz1a0 Qz9b Qze0d.

Import Qz1974 Qz1029 Qz1e5f Qz1daa.

Import Qz1e60 Qz35a9 Qz35a8 Qz35a0 Qz136 Qz4f8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section loop.
Context (start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s (fun _ _=>False).

Local Abbreviation Inv:=(authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch).
Definition cache_loop_live u:=Inv u /\Data u.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Lemma loop_live_same s t:mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
cache_loop_live s ->cache_loop_live t.
Proof.
intros M E D B (A & C);split.
- exact(authorization_same_data head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch owned ordered s t M E D B A).
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns s t rec owned M (f_equal snd E) D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Import Qz2c93 Qz2c96 Qz1e01 Qz342 Qz174f.





End loop.
End Qz362b.

Module Qz362c.
Import Qz2cd4 Qz2cd5 Qz2cd6.
Import Qz3628 Qz192c.
Import Qz3629.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz1905 Qz89e Qz84d.
Import Qz2c9f Qz2ca1 Qz362b Qz1e60 Qz1e5f Qz18d5 Qz1e50 Qz136 Qz96 Qz1a68 Qz80b Qz81c Qz35ac Qz15af Qz1a70 Qz1773 Qz18cb.

Import Qz2cbe Qz2cd2 Qz35ab Qzf8b Qz1ef6 Qz18c7 Qzc42.
Open Scope N_scope.
Theorem loop_mark_rows {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s(mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
tx_rows_ready s tx ->(forall off,off=16 \/off=48 ->gas_cell t tx off=gas_cell s tx off) ->
tx_rows_ready t tx.
Proof.
intros RT Rin Nrow Slot M T Kk V Run(hq & Hq & Rd)SlotK.
pose proof RT as(h1 & os & fs & ws & Ptr & Al1 & Cap1 & _).
pose proof(Qz1ef6.warm_heap_unique _ hq h1 Hq Ptr)as E0;subst hq.
destruct(setter_layout_globals _ t h1 ret M Ptr Al1 Cap1 Run)as(_ & (top & Ht & At & Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(Rd off Hoff)as(kept & Sk & Ready).
destruct(tx_row_specs off Hoff)as(spec & Tin & Eoff).
destruct(List.In_nth_error tx_rows spec Tin)as(j & Nj).
assert(Neq:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact I.
intros E;subst row;cbn in Nrow;lia. }
assert(Sp:gas_cell s tx(record_offset spec)=Word(table_address kept))by(rewrite Eoff;exact Sk).
exists kept;split.
- rewrite(SlotK off Hoff);exact Sk.
- apply(instance_grow_floor t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret spec j kept h1 RT Rin Nj Neq Slot Sp
(fresh_instance_is_reusable s h1 kept Ready)M T Kk V Run).
Qed.

Lemma loop_rows_same {F}(s t:state 64 F)tx:
tx_rows_ready s tx ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->tx_rows_ready t tx.
Proof.
intros(h & H & Rd0)Me Ge Dm Bm.
exists h;split;[unfold heap_ptr_at;rewrite Ge;exact H|].
intros off Hoff;destruct(Rd0 off Hoff)as(r & Sl & Ry).
exists r;split;[unfold gas_cell;rewrite Me;exact Sl|].
exact(ready_frame s t h h r Ry(N.le_refl _)Dm Bm(fun b n c _ _=>f_equal(fun m=>m c)Me)).
Qed.
End Qz362c.

Module Qz362d.
Import Qz30fc Qz360e Qz3610 Qz3622 Qzd6c Qz281 Qza01.
Import Qz362c Qz2cbe Qz2cbf Qz2cc3 Qz2ce9.
Import Qz125c Qzf43 Qz489 Qz78f Qza2.
Import Qz3629.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz483 Qzaf Qz2ca Qz4db Qz867 Qz4a1 Qz49f Qz49e Qzb0 Qz1d0 Qz1e Qz785 Qzf20 Qz18d5 Qz15af Qz819 Qz18ce Qz1773 Qz18cb Qz9b Qz1a0 Qzc42 Qzc45 Qz96 Qzb Qz255 Qz2ef Qz26 Qzf Qzd Qz864.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz79d Qz18eb Qz505 Qza1 Qza0 Qz18d7 Qz30f Qza14 Qz258 Qz257 ProtectedGlobal Qz18fb Qz969 Qz30c Qz95a Qz17d4 Qz1e2.
Import Qz9cc Qz487 Qz987 Qz18dc.

Import Qz18fd Qz18fc Qz35a9 Qz2c9c Qz35a8 Qz35a0 Qz15 Qz136 Qz12c Qz96 Qze0d Qz12dc Qz1e3.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz362b Qz1dac Qz1e60 Qz1daa Qz1dc1 Qz1e5f.
Definition loop_readers:=map strlit ["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example read_checked:forallb(phrase_tree_check account_atom account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.

Definition loop_rollback (bs tx log fence:word 64)(u:S):=
w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n log /\w2n log+journal_bytes<=w2n tx /\
fee_links tx log u /\untouched_storage u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.

Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_read_sites (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->Qz1d0.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Local Definition reader_plan (b:prog 64):=invariant_check (fun q=>account_atom q ||pure_statement q) (phrase_tree_check account_atom account_leaf 8) b.
Lemma getter_plan: reader_plan(function_body guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_read_body input ctxt s0 k (call z:S) body r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped call ->reader_plan body=true ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz15.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial (Witness & Calls).
set(Live:=fun s=>P s /\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm ((Init0 & Rows0) & Trk);split.
2:{ intros First;destruct(Trk First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t (proj1(proj1(proj1(proj2 Init0)))) Region E Dm Bm Fee St). }
split;[|exact(loop_rows_same s t tx Rows0 (f_equal fst E)(f_equal snd E) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }

assert(Atom:forall q u o v,account_atom q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->launch_flow o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply account_witness_site_exact in A;subst a;destruct(Witness u o t At Run Out Time (proj1 Prior))as(Post & TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+ destruct(dispatch_set_site_exact a A)as[tab ->].
destruct(dispatch_set_exit tab u t o (proj1(path_mapped _ _ _ _ (M:mapped call) At)) Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
refine(Same fin (set_locals(locals u)fin) (mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl _).
destruct(Calls (dispatch_set_call tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl))) ltac:(discriminate) At (conj eq_refl eq_refl) En SetRun I Time
(proj1(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior)))as(Post & Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior) I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->calls_here q g xs ->
Qz1d0.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t (or_introl Good) Other At H En Run Out Time (proj1 Prior))as(Post & Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root (entry_reached body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior & Track0).
destruct Prior as(((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0).
destruct(quiet_call_finishes_as_return u t (strlit "acct_empty") xs p loc sh o (proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(empty_account_floor (w2n h)sub t _ Mu (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run I)as(top & Top & Grow).
destruct(empty_account_alignment sub t _ Mu (ex_intro _ h(conj Ptr Al)) Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(full_globals_sound name _ (preserves_key_sound name 5) (function_body guestFn_acct_empty) (Check name K) sub t _ (proj1 Mu) Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns (proj1 Gr) Region Ptr Top
(proj1 Grow) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Before _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_count sub t _ (proj1 Mu) Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\index_message_separation t msg).
{ exact(registered_scan_handler_field sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold heap_ptr_at in H0;rewrite Ptr in H0;injection H0 as <-.
exact(tx_rows_ready_low sub t tx h top Rows0 Ptr Top (proj1 Grow) Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B (fun c Fit=>Keep c ltac:(lia))).
* exact(authorization_tables_frame sub t written second h top Pair Ptr Top Align Grow Dom B (fun c _ Fit=>Keep c ltac:(lia)) ltac:(lia)).
* pose proof(authorization_tables_floor sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(empty_account_high input ctxt s0 k sub t a v D Reach High Run).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_ws sub t _ (proj1 Mu) Run).
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub t bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(empty_account_high input ctxt s0 k sub t (ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:preserves_phrase body call Live body).
{ refine(mapped_invariant_check body call Live (fun q=>account_atom q ||pure_statement q) (phrase_tree_check account_atom account_leaf 8) body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(reached_return_time _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia) Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & B & _).
exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound a Good s t o (proj1 Ms)Run) Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(entry_reached body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(reached_return_time _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(checked_phrase_tree body call Live lower account_atom account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry (path_mapped body call _ _ M V) eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I)) Eval);destruct r;exact Flow || contradiction.
Qed.

Theorem loop_read_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->List.In f loop_readers ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
calls_here site f args ->Qz1d0.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz15.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial (Witness & Calls).

refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial (conj Witness Calls)).
rewrite(Qz125c.entry_body _ _ _ _ _ _ (proj1 M) Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End Qz362d.

Module Qz362e.
Import Qz26 Qz1e Qz489 Qze0d.
Import Qz9b Qz12dc Qz136.
Import Qzf Qza1 Qzd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45f Qz257 Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3 Qz2ef Qz1a0 Qz483 Qz1efe Qz432 Qz45e Qz256 Qz1e1e Qz1cae Qz85c Qz487 Qz3ba Qz125c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7a5 Qz7a6 Qz130d Qz9c3 Qz248 Qzd44 Qz362b Qz35a9 Qz359c Qz3595 Qz35a7 Qz2db8 Qz130e Qz1cd5 Qz1f5c Qz1e5c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition recover_site(p:prog 64):=match p with
| panLang.Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority")
| _=>false end.
Local Example observe_recovery:digit_observer_checked recover_site=true.
Proof. vm_compute;reflexivity. Qed.
Local Example recovery_ws:keeps_key(strlit "ws")outside_state_init recovery_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_cache_band input ctxt s0 k (x t:S) site args b ls rt o hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz1d0.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->finish_or_error o ->heap_ptr_at entry hp ->w2n hp<=w2n heap_limit ->
(forall a,w2n sponge_frontier<=w2n a ->digit_workspace_before start a ->w2n a+8<=w2n hp ->memory t a=memory entry a) /\
(forall a,scratchStart<=w2n a ->memory t a=memory entry a) /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws").
Proof.
intros D start G Here Enter entry Run Fin H Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Mark:recover_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(reached_digit_workspace start x recover_site site M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) observe_recovery Mark G)as(digits & Hp & W & _).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
split;[|split].
- intros a Sp Dig Hi.
assert(Al8:allocated_through(w2n a+8)(globals entry))by(exists hp;auto).
refine(recovery_cell_frame start entry a digits M(declaration_base _ _ _ D)Re Al8 Sp (Dig _ Hp) _ o t Run ltac:(destruct o;[exact Fin|exact I])).
intros q u Path;rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (proj1(path_mapped _ _ _ _ M Re))
(eq_refl:keeps_key workspace_key post_workspace_function recovery_body=true)Path));exact W.
- intros a High;exact(run_memory_cell recovery_body entry a Cx(initialized_recovery_writes input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _)
(Qz256.checked_callee _ _ _ _ _ _ Cx Enter)o t Run).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (_,entry) Cx recovery_ws _ _ Run).
Qed.
End Qz362e.

Module Qz362f.
Import Qz362d Qz361a Qz258 Qz281 Qzd6c Qz30fc Qz360e Qza01.
Import Qz362c Qz2cbe Qz2cc3.
Import Qz3628 Qz192c.
Import Qza12.
Import Qz26 Qz1e Qz489 Qze0d.
Import Qz9b Qz12dc Qz136.
Import Qzf Qza1 Qzd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45f Qz257 Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3 Qz2ef Qz1a0 Qz483 Qz1efe Qz432 Qz45e Qz256 Qz1e1e Qz1cae Qz85c Qz487 Qz3ba Qz125c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7a5 Qz7a6 Qz130d Qz9c3 Qz248 Qzd44 Qz362b Qz35a9 Qz359c Qz3595 Qz35a7 Qz2db8 Qz130e Qz1cd5 Qz1f5c Qz1e5c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz362e Qz1f00 Qz1f01 Qz1efa Qz1de8 Qz1b7c Qzf20 Qz1773 Qz19cf Qz1dac Qz1e5f Qz18e1 Qz96 Qz18d5 Qz15af Qz1e50 Qz819 Qz12c Qz1ef6 Qz19cd Qzc42 Qza0c Qz30e8 Qz1314 Qzd78.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)recovery_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_rollback input ctxt s0 k (x t:S) site args b ls rt o bs pl tx log msg fence first written second (owns:word 64->N->Prop) :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz1d0.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->finish_or_error o ->
owns(n2w 88)(w2n bs+80-88) ->owns (block_key_address bs) 64 ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
runtime_tables_owning entry bs tx msg fence first owns ->authorization_tables entry written second ->
loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb (BSKey & KeyLog & LogTx & Fee & St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(finish_resumes o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns (block_key_address bs) (w2n pl)
ltac:(lia) BSKey KeyLog KeyOwn Pre RT H Ht Sp1 (Names _ (or_introl eq_refl))
(Names _ (or_intror(or_introl eq_refl))) Dm Bm (fun a Lw Hi _=>Band a Lw Hi) LogTx
(full_globals_sound _ _ (preserves_key_sound _ 8) _ recovery_count entry t _ (proj1 Me)Run) Fee St).
Qed.
End Qz362f.

Module Qz3630.
Import Qz14fd Qz1e65.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Import Qz15d6 Qz1532 Qz1507 Qz14eb Qz152a Qz1508 Qz14d4 Qz1457 Qz13fc Qz145a Qz15d5.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15dc Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d Qz15dd Qz1565 Qz1569 Qz1509 Qz1564.
Import Qz15e4 Qz18c3 Qz18ff.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz81c Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
(* The insertion during authorization still has a zero free head. Keep
   the directory reads without requiring a rollback traversal witness. *)
Theorem fresh_warm_directory_reads {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:
catalog_directory s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns warm ->List.NoDup(map table_address warm) ->
catalog_warm_rows s hp parts records zones msg ->owns msg 176 ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
gas_cell s msg 152=Word dst ->
(forall row,List.In row warm ->table_address row=dst ->instance_ready s hp row) ->
owned_query 20 owns key ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
exists top later,let more:=external_regions parts hp top in
w2n hp<=w2n top /\directory_growth hp parts records zones more records zones /\catalog_directory t top dir more records zones /\
catalog_warm_rows t top more records zones msg /\List.Forall2(represents_block_row t msg)message_access_rows later /\
reusable_instance_group t top owns later /\(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,directory_read_piece s hp dir parts records zones b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong (Fit & Query) M T K V Run.
pose proof(catalog_bound_warm_rows s hp parts records zones msg Heat warm Bind (fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & _);change(gas_cell s msg 152=Word(table_address item))in S;
change(table_bytes item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->table_address item<>table_address r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
assert(Q:forall x,query_words key(table_bytes item)x ->exists b len,other_segments owns rest b len /\contained_word b len x).
{ rewrite Bytes;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(mixed_insert_preserves_directory s t hp owns item rest key value dir parts records zones ret M ltac:(congruence) K V Q ltac:(congruence)
Ne Bounds Dir A Max (Strong item(or_introl eq_refl)(eq_sym Addr)) Gr Sep Run)
as(top & arrays & Ptr & Al & Span & Final & Growth & New & Group & SepNew & ReadCells & Keep).
assert(WordFrame:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(represents_block_row t msg)message_access_rows(replace_arrays item arrays::rest)).
{ apply(updated_row_bindings t msg _ [] item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
exists top,(replace_arrays item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame ReadCells)))]]]].
split;[exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ (proj1 Heat) (proj2(proj2(Bounds _ _ Msg))) Growth)|].
exists(replace_arrays item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.

Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Import Qz15d6 Qz1532 Qz1507 Qz14eb Qz152a Qz1508 Qz14d4 Qz1457 Qz13fc Qz145a Qz15d5.
Import alignment.
Import Qz15dc Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d Qz15dd Qz1565 Qz1569 Qz1564.
Import Qz15e4 Qz18c3.
Import Qz80b Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz81c Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import words alignment.
Import Qz15d4 Qzd7a Qza12 Qza0c Qz819 Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qzb Qz1a0 Qz9b Qz2ef Qz1e3.
Import Qz15d6 Qz15d9 Qzd81.
Import Qz15d7 Qz80b Qz143c.
Import Qz1938 Qz18b4 Qze32.
Import Parameters.
Import Qza12 Qzd8d Qza0c Qz1502 Qza11 Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d.
Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Open Scope N_scope.



(* registered_warm_insertion threading the directory read cover X. *)
Theorem fresh_warm_cover {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
index_message_separation s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
gas_cell s msg 152=Word dst ->
(forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->instance_ready s h target) ->
owned_query 20 owns key ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X /\index_message_separation t msg) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(RunTables & Catalog) Index Bo To Fence Slot Strong Query M T K V Run.
destruct(runtime_warm_insertion s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final & Frame).
split;[|exact Frame].
set(extra:=fun (top:word 64) parts records zones=>(catalog_protected_region parts records zones packet bytes /\catalog_warm_rows t top parts records zones msg) /\
(forall b len,directory_read_piece t top dir parts records zones b len ->X b len)).
assert(After:packet_catalog_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h ps rs zs=>extra h ps rs zs /\index_message_separation t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto))as Global.
refine(transport_packet_catalog_fields s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep ((Packet & Heat) & Cov).
destruct(warm_insertion_regions_ready s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx
(fun r I=>proj1(proj1 Group r I)))as(Bounds & warm & Bind & Unique & Gr).
set(ext:=warm_insertion_regions owns msg old fresh index)in *.
destruct RunTables as(h & os & fs & ws & H & A & Max & _);unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Q:owned_query 20 ext key).
{ split;[exact(proj1 Query)|intros a W;destruct(proj2 Query a W)as(b & len & O & C);exists b,len;split;[left;exact O|exact C]]. }
destruct(fresh_warm_directory_reads s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat
(or_intror(or_introl(conj eq_refl eq_refl))) Bounds Slot (fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))
Q M T K V Run)
as(top & later & Grow & Step & EndDir & Heated & BoundRows & NewGroup & Keep & ReadCells).
exists top,(external_regions parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r & [->|I] & Piece)]].
+ now left.
+ now left.
+ right;right;now left.
+ right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(registered_packet_after_growth s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(directory_read_piece_origin s t hp top dir parts(external_regions parts hp top)records zones Dir
(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
refine(index_message_separation_from_rows t msg top index later _ _ BoundRows (fun r I=>proj1(proj1 NewGroup r I)) _).
+ now rewrite Global.
+ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+ intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h & ps & rs & zs & old & fresh & index & H & D & B & Tx & Group & Rdy & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heated & IX) & Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End Qz3630.

Module Qz3631.
Import Qz2cc2.
Import Qz186a Qz1dab Qze66.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import Qz2c9f Qz2ca1 Qz362b Qz1e60 Qz1e5f Qz18d5 Qz1e50 Qz136 Qz96 Qz1a68 Qz80b Qz81c Qz35ac Qz15af Qz1a70 Qz1773 Qz18cb.
Import Qz2c9e Qz2c9d Qz1e78 Qz1ef6 Qz1e40 Qzf12 Qz1e7c Qz1c13 Qz18d2 Qzd7b Qz1569 Qz18c3 Qz1457 Qzd75 Qz145a Qzdff Qzf0f Qz19cd Qz1a23.
Open Scope N_scope.


Import Qz15e9 Qz35ae Qza0f Qz3630 Qzf0f Qz1dac Qz1daa Qz14fd Qz19cd.
Theorem fresh_warm_layout_scan {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (dst key value:word 64) ret:
mapped s ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->
index_message_separation s msg ->
runtime_tables_owning s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
gas_cell s msg 152=Word dst ->gas_cell s dst 72=Word(n2w 0) ->
w2n key+20<=dimword 64 ->
(forall x,query_words key(20)x ->exists b len,Kx b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex /\
(registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns /\index_message_separation t msg) /\
runtime_tables_owning t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\
(forall b len a,owns b len \/Kx b len ->contained_word b len a ->memory t a=memory s a) /\
(forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell) /\
gas_cell t dst 72=Word(n2w 0).
Proof.
intros M Lay Ix KR Sub Slot Free Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp & a0 & b0 & X & H & Al & Cap & Group & Bound & Pre & Cov & RC & IxCov).
assert(GroupB:instance_group s hp(below_owns prefix_base written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R & Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(layout_owns_authorization_pair s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>other_segments owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:runtime_tables_owning s bs tx msg fence first K)by exact(combine_runtime_regions s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)
by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,query_words key(20)x ->exists b len,K b len /\contained_word b len x).
{ intros x W;destruct(QK x W)as(b & len & Kb & C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(read_covered_scan_swap s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).

assert(Strong:forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->instance_ready s h target).
{ intros h target P R E;apply(instance_ready_without_free_nodes s h target R);now rewrite E. }
destruct(fresh_warm_cover s t X bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first dst key value ret K RCK Ix
(OwnsK _ _ Bo)(OwnsK _ _ To)(OwnsK _ _ Fo) Slot Strong(conj Fit QKK) M T Kk V Run)as((RCt & Ixt) & FrK).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof KK as(h1 & os & fs & wl & Ptr & _ & Lim & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & Bl & Tl & Wl & GK & ND & Bnd).
pose proof(warm_heap_unique s h1 hp Ptr H)as E1;subst h1.
assert(G:reusable_instance_group s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R & A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }

inversion Wl as[|spec item tail rest Fields Rest];subst wl.
destruct Fields as((_ & SlotI) & Dw & _).
change(gas_cell s msg 152=Word(table_address item))in SlotI;change(table_bytes item=20)in Dw.
assert(Ai:table_address item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(It:List.In item((os++fs)++item::rest))by(apply in_or_app;right;now left).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:has_word s(strlit "t")(table_address item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->apart_from(fun c k=>c=base /\k=bytes)item ->
contained_word base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(reusable_set_segment s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(apart_single_outside item bq nq Ap)Cc). }

assert(Q:forall x,query_words key(table_bytes item)x ->exists b len,other_segments K((os++fs)++rest)b len /\contained_word b len x).
{ rewrite Dw;intros x W;destruct(QKK x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(mixed_ordered_insertion s t hp K (os++fs) item rest key value ret M Ti Kk V ND Bnd Q ltac:(congruence) H Al Cap (Strong hp item H Ri Ai) GK Run)
as(top & arrays & Ht & At & (Sp1 & Sp2) & Origin & Rm & G2 & _).
set(mv:=replace_arrays item arrays)in *.
assert(Am:table_address mv=dst)by exact Ai.
pose proof(fresh_instance_is_reusable t top mv Rm)as Rmv.
assert(Fown:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(lookup_cover_after_warm s t bs tx msg fence first owns X hp os fs (item::rest) item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv
(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0 & parts & records & zones & old & fresh & index & HPcat & _ & Block & Txw & Group2 & _ & _ & Name & _ & _ & Ready & IxAp & _).
pose proof(warm_heap_unique s h0 hp HPcat H)as E3;subst h0.
assert(Gz:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by exact(block_set_names s t ret M Run(builder_index_name false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(fresh_instance_is_reusable s hp index Ready)as(Bi & Wi & Si & Rix).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rix Bi Si(table_address index)88(or_introl(conj eq_refl eq_refl)))as(H88 & _ & Hh).
assert(Apx:apart_from(fun c k=>c=table_address index /\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.

exact(proj2(Ix hp index H Name Ready(table_address index)88(or_introl(conj eq_refl eq_refl)))(item::rest)item c k Wl(or_introl eq_refl)Ri Sg). }
assert(Hd:unchanged_index_header s t(table_address index)).
{ intros c Cc;exact(Keep(table_address index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(builder_cover_after_warm s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:instance_group t top(below_owns prefix_base written)[auth_row written a0;auth_row second b0]).
{ apply(group_data_frame s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(fresh_instance_is_reusable s hp r(proj1(proj1 GroupB r Ir)))as(Br & Wr & Sr & Rr).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88 & L24 & Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(I2:List.In mv((os++fs)++mv::rest))by(apply in_or_app;right;now left).
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->apart_from(instance_segments row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(pair_group_after_warm_ex s t t hp top X[auth_row written a0;auth_row second b0]mv prefix_base written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:runtime_tables_owning t bs tx msg fence first owns)by exact(runtime_table_restriction t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(read_covered_scan_swap t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/instance_segments mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(read_covered_scan_mono t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+ destruct(Bound base len Xb)as(B1 & B2 & B3);split;[exact B1|split;[exact B2|lia]].
+ destruct Rmv as(Bm2 & Wm2 & Sm2 & Rpm);exact(reusable_table_contents_segments t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(runtime_table_restriction t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+ exact(reusable_set_high s t hp item key value ret Ri H Cap M Ti Kk V Run).
+ rewrite<-Ai;exact(table_contents_free_head t top _ _ _ _ (proj2(proj2(proj2 Rm)))).
Qed.
End Qz3631.

Module Qz3632.
Import Qz362c Qz2cbe Qz2cbf Qz2cc3 Qz2ce9.
Import Qz2cd4 Qz2cd5 Qz2cd6.
Import Qz3628 Qz192c.
Import Qz3629.
Import Qz3631.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import Qz2c9f Qz2ca1 Qz362b Qz1e60 Qz1e5f Qz18d5 Qz1e50 Qz136 Qz96 Qz1a68 Qz80b Qz81c Qz35ac Qz15af Qz1a70 Qz1773 Qz18cb.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_warm_mark (s t:S) key value ret Kx:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->
runtime_tables_owning s bs tx msg fence first Kx ->owned_query 20 Kx key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\tx_rows_ready s tx ->live t /\tx_rows_ready t tx.
Proof.
intros M Fr Sub Pl Bo Link Head Keys (Fit & Cover) T K V Run (((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).

assert(Slot:gas_cell s msg 152=Word tab).
{ unfold gas_cell;rewrite Wt by(right;left;right;left;reflexivity);exact Link. }
assert(Free:gas_cell s tab 72=Word(n2w 0)).
{ unfold gas_cell;rewrite Wt by(right;left;right;right;reflexivity);exact Head. }
assert(Step:forall R:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first R ->
Lay t /\Scan t owns /\runtime_tables_owning t bs tx msg fence first R /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a) /\
gas_cell t tab 72=Word(n2w 0)).
{ intros R RT.
pose proof(join_reservations s bs tx msg fence first owns _ (proj1 Sc)
(join_reservations s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,query_words key 20 x ->exists b len,(Kx b len \/R b len) /\contained_word b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct(fresh_warm_layout_scan s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ tab key value ret M L Ix Full Sub Slot Free Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|exact(conj High Warm)]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(loop_mark_rows s t bs tx msg fence first owns None (Build_record_table 152 20 24 4) tab key value ret (proj1 Sc) ltac:(now left) I Slot M T K V Run Rows0 _).
intros j J;unfold gas_cell;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ exact(eq_trans Warm(eq_sym Free)).
+ apply Mw;lia.
+ apply Mw;lia.
- refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None (Build_record_table 152 20 24 4) tab key value ret M Fr Sub ltac:(now left) I Slot T K V Run _ Data).
intros R _ ((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End Qz3632.

Module Qz3633.
Import Qz362c Qz2cbe Qz2cbf Qz2cc3 Qz2ce9.
Import Qz2cd4 Qz2cd5 Qz2cd6.
Import Qz3628 Qz192c.
Import Qz3629.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import Qz2c9f Qz2ca1 Qz362b Qz1e60 Qz1e5f Qz18d5 Qz1e50 Qz136 Qz96 Qz1a68 Qz80b Qz81c Qz35ac Qz15af Qz1a70 Qz1773 Qz18cb.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_read_mark (s t:S) (block:bool) row dst key value ret Kx:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
List.In row(mark_schedule(Some block)) ->
(if block then True else List.In(record_offset row)[8;24;40;56]) ->
gas_cell s (mark_holder(Some block) bs tx msg)(record_offset row)=Word dst ->
runtime_tables_owning s bs tx msg fence first Kx ->owned_query (record_key_size row) Kx key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\tx_rows_ready s tx ->live t /\tx_rows_ready t tx.
Proof.
intros M Fr Sub Pl Bo Link Member Off Slot Keys (Fit & Cover) T K V Run (((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).
assert(Step:forall R:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first R ->
Lay t /\Scan t owns /\runtime_tables_owning t bs tx msg fence first R /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a) /\
(forall h r,heap_ptr_at s h ->reusable_instance_ready s h r ->gas_cell s msg 152=Word(table_address r) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a)).
{ intros R RT.
pose proof(join_reservations s bs tx msg fence first owns _ (proj1 Sc)
(join_reservations s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,query_words key(record_key_size row)x ->exists b len,(Kx b len \/R b len) /\contained_word b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct block.
- destruct(block_leaf_layout_scan_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]].
- destruct(tx_leaf_layout_scan_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Off Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(loop_mark_rows s t bs tx msg fence first owns (Some block) row dst key value ret (proj1 Sc) Member Off Slot M T K V Run Rows0 _).
intros j J;unfold gas_cell;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_ & Sl) & _);change(gas_cell s msg 152=Word(table_address r))in Sl.
assert(E:tab=table_address r).
{ unfold gas_cell in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:instance_segments r(table_address r)88)by(left;auto).
pose proof(ready_segments_below s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ apply Mw;lia.
+ apply Mw;lia.
- eapply(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t (Some block) row dst key value ret M Fr Sub Member);[|exact Slot|exact T|exact K|exact V|exact Run| |exact Data].
+ destruct block;[exact I|];split;[|intros ->;change(List.In 16 [8;24;40;56])in Off];simpl in Off;lia.
+ intros R _ ((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End Qz3633.

Module Qz3634.
Import Qz362c Qz2cbe Qz2cbf Qz2cc3 Qz2ce9.
Import Qz2cd4 Qz2cd5 Qz2cd6.
Import Qz3628 Qz192c.
Import Qz3629.
Import Qz3632.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import Qz2c9f Qz2ca1 Qz362b Qz1e60 Qz1e5f Qz18d5 Qz1e50 Qz136 Qz96 Qz1a68 Qz80b Qz81c Qz35ac Qz15af Qz1a70 Qz1773 Qz18cb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.

Import Qz1e43 Qz988 Qz987 Qz18dc Qz257 Qz3633.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).

Theorem loop_mark_site (x z:S) field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->gas_cell head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached Qz15.entry_call start(dispatch_set_call field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Qz1d0.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->live call /\tx_rows_ready call tx ->
(match field with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning call bs tx msg fence first Kx /\owned_query 20 Kx key
end) ->live z /\tx_rows_ready z tx.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Hint.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(account_setter_entry x field body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & Fields & Actual).
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z true account_index_table dst key (n2w 1) v Kx Mx Rec Sub Pl Bo Link ltac:(apply in_or_app;right;now left) I Slot R Q Dst Key Val Eval Seed).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false (Build_record_table 8 20 24 32) dst key (n2w 1) v Kx Mx Rec Sub Pl Bo Link ltac:(now left) ltac:(now left) Slot R Q Dst Key Val Eval Seed).
- set(key:=block_key_address bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false (Build_record_table 40 52 56 8) dst key (n2w 1) v owns Mx Rec Sub Pl Bo Link
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(right;right;left;reflexivity) Slot RT _ Dst Key Val Eval Seed).
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call ev 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;left;reflexivity);exact TabChild. }
change(gas_cell call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
exact(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z key (n2w 1) v Kx Mx Rec Sub Pl Bo Link FreeChild R Q Dst Key Val Eval Seed).
Qed.
End Storage.
End Qz3634.

Module Qz3635.
Import Qz3634 Qz3616 Qz30fc Qz360e Qz1a70 Qz3611 Qz35ab.
Import Qz362c Qz2cbe Qz2cbf Qz2cc3 Qz2ce9.
Import Qz2cd4 Qz2cd5 Qz2cd6.
Import Qz3628 Qz192c.
Import Qz3629.
Import Qz3632.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import Qz2c9f Qz2ca1 Qz362b Qz1e60 Qz1e5f Qz18d5 Qz1e50 Qz136 Qz96 Qz1a68 Qz80b Qz81c Qz35ac Qz15af Qz1a70 Qz1773 Qz18cb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.

Import Qz1e43 Qz988 Qz987 Qz18dc Qz257 Qz3633.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).

Theorem journal_loop_mark_site (x z:S) field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->gas_cell head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached Qz15.entry_call start(dispatch_set_call field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Qz1d0.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->(live call /\tx_rows_ready call tx) ->fee_links tx log call ->untouched_storage call tx fence ->
(match field with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning call bs tx msg fence first Kx /\owned_query 20 Kx key
end) ->(live z /\tx_rows_ready z tx) /\fee_links tx log z /\untouched_storage z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(account_setter_entry x field body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & Fields & Actual).
assert(Apply:forall side row Kx,
List.In row(mark_schedule side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell call (mark_holder side bs tx msg)(record_offset row)=Word dst ->
runtime_tables_owning call bs tx msg fence first Kx ->
(match side with Some block => (block=true ->row=account_index_table) /\owned_query (record_key_size row) Kx actual|None=>True end) ->
has_word call(strlit "t")dst ->has_word call(strlit "key")actual ->has_word call(strlit "value")(n2w 1) ->
fee_links tx log z /\untouched_storage z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual (n2w 1) v
(join_reservations call bs tx msg fence first owns Kx RT Extra) Member Diff Slot Mx D K V Eval
_ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only & Size & Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b & len & O & C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply (Some true) account_index_table Kx ltac:(apply in_or_app;right;now left) I Slot R
(conj(fun _=>eq_refl)Q) Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply (Some false) (Build_record_table 8 20 24 32) Kx ltac:(now left) ltac:(now left) Slot R
ltac:(split;[discriminate|exact Q]) Dst Key Val).
- set(key:=block_key_address bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(Apply (Some false) (Build_record_table 40 52 56 8) owns
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(right;right;left;reflexivity) Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call ev 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;left;reflexivity);exact TabChild. }
change(gas_cell call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
refine(Apply None (Build_record_table 152 20 24 4) Kx ltac:(now left) I _ R I Dst Key Val).
change(gas_cell call msg 152=Word tab);unfold gas_cell.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.
End Qz3635.

Module Qz3636.
Import Qz1ea8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz1a86 Qz4a9 Qz477 Qz13db Qze0d Qz209.
Import Qz2da Qz4a6 Qz256 ProtectedGlobal Qz258 Qzc4.
Import Qz1a0 Qz1a84 Qz754 Qz822 Qzc7 Qz96 Qz9b Qzf11 Qz1163 Qz13b Qzd5 Qzf60 Qz1bd Qz1d0 Qz9d.
Import lemmas.
Import Qz1ea4.
Import extra.
Import Qz11 Qz424 Qz422 Qz648 Qz428 Qz647 Qz426 Qz3c6 Qz17c2 Qza12 Qza0c Qzdff Qze32 Qze6a Qz769.
Import Qz101.
Import Qz1ea1 Qza0 Qz13fc.
Local Definition deposit_hash_statement:=
discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "journal_n"].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key (preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Theorem receipt_hash_count {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "journal_n"] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qza0.state_frame t=Qza0.state_frame fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 32) val (proj1 M) eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
specialize(Grow Fit);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;destruct(seq_return_after q rest c last ret (frame_statement_exit q eq_refl) Tail)as(u & Hash & Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:has_word c(strlit "h")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "code_len")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:keccak_scratch_layout c st pad frontier).
{ destruct Scratch as(St & Pd & Rest);unfold keccak_scratch_layout;unfold c;cbn [set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
destruct(returning_local_call c u None _ _ Hash)as(hbody & hls & hsh & hval & hfin & Hen & Hrun & Hframe & Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs & pc & ls & sh & v & mid & fin & _ & L & _ & Eq & Hit & Updates & ->).
pose proof(path_code _ _ (proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls sh L (set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(V:forall k w,k<>strlit "eq" ->has_word c k w ->has_word en k w).
{ intros k w Ne H;unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm & _ & Bm & _).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(full_globals_sound k _ (@preserves_key_sound F k 6)deposit_hash_statement (All k K) c u None (path_code _ _ (proj1 M)_ _ At) Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du & _ & Bu & _).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V (strlit "h")hp ltac:(discriminate) D)|split;[exact(V (strlit "code_len")n ltac:(discriminate) Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold heap_ptr_at;rewrite Ge,(Keys _ (or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+ intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+ split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St & Pad & Ast & Ap & Sp & Pf).
eapply(keccak_preserves_separate_cell c u (Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h")) st pad hp n a (path_code _ _ (proj1 M)_ _ At) St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt heap_limit);lia.
Qed.

Import Qz1ea4.
Import extra.
Import Qz10b5 Qz1ba.

Import Qz1ea3 Qz1194 Qzdfe Qz1ea0 Qza0 Qz314.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key (preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem receipt_account_count {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin /\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold set_code_account_tail in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest s _ _ (frame_statement_exit q eq_refl)Run)as(u & Copy & Tail);
pose proof(reached_child set_code_account_tail s _ _ _ _ (reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(local_account_copy_globals s u (strlit "a")hp M H Al Fit Copy)as(Au & End & _ & Fm & HighCopy).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound (strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest u _ _ (frame_statement_exit q eq_refl) Tail)as(v & Put & Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(increment_eval u _ _ _ Au)).
destruct(ProofBatch0088.Qz1ea0.scalar_descriptor_store u v (increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
destruct(evaluate_invariants _ _ _ _ Put)as(D & _ & Bt & _).
assert(Updated:table_heap_frame s v hp(heap_next hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold heap_ptr_at;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt heap_limit);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest v _ _ (frame_statement_exit q eq_refl) Next)as(z & Commit & Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(returning_local_call v z None _ _ Commit)as(p & ls & sh & value & fin & Ent & Body & Last & Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args & Get & Look & Tick).
assert(Fs:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:has_word v(strlit "a")hp)by(unfold has_word;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as <-|discriminate Get].
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(return_zero_state _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _ (conj Body (conj Last _))))))).
- intros key Key;unfold has_word in Key;rewrite Loc,(frame_slot_sound (strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as <-;reflexivity.
- eapply(table_heap_frame_exit s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(full_globals_sound key _ (preserves_key_sound key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(heap_next hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz3636.

Module Qz3637.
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
Import Qz2c1 Qz12c Qzd Qzb Qz1742 Qz96 Qzd6c Qz3110 Qzdee Qz164e Qz281 Qzdf3 Qz1bd Qz1e Qz1d0 Qza0 Qz2e71 Qz3111 Qzdf4 Qzf Qz9c9 Qz1a0 Qzc7 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Theorem mutable_jset_writer {F}(s t:state 64 F)hp tx log tab key val ret field:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
aligned 3 hp ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n hp ->List.In field [16;48;64] ->leaf_table_slot s tx field tab ->owner_journal s tx log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached (function_body guestFn_jset) s(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_older_frame s en hp log /\ owner_journal en tx log.
Proof.
intros M H Fit Bound J Cap T K V Al0 Before TxFit Field Slot (Hist & num & Count & CapN & Targets) Run.
set(root:=function_body guestFn_jset);set(start:=s).
pose proof(reached_root root start)as At.
destruct(jset_before_publication_frame root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z & last & next & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
change(FLOOKUP(globals s)journal_key=Some(ValWord n))in N.
change(FLOOKUP(globals s)journal_key=Some(ValWord num))in Count.
rewrite Count in N;injection N as EqN;subst num.
destruct(jset_records_all_key_frames root start s t hp log n tab ret M H Fit ltac:(lia) J Cap Count T Al0 At Run)
as(top & other & _ & Reach & _ & _ & _ & _ & _ & Ph & Retained & Older & _).
pose proof(publication_unique s z other (proj1 M) Site Reach)as <-.
unfold heap_ptr_at in Ph;rewrite G,FLOOKUP_UPDATE in Ph;injection Ph as EqTop;subst top.
destruct(jset_publishes_catalog root start s t hp log n tab ret
(fun tb _=>exists off,List.In off[16;48;64] /\leaf_table_slot s tx off tb)
M H Fit ltac:(lia) J Cap Count T (ex_intro _ field(conj Field Slot)) Targets At Run)
as(_ & zz & _ & Reach2 & _ & _ & _ & _ & _ & _ & NewTargets).
pose proof(publication_unique s z zz (proj1 M) Site Reach2)as <-.
pose proof Count as N.
destruct(returning_sequence journal_increment (Seq journal_set_call(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z)in *.
assert(AtCall:reached root start journal_set_call u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_set_call _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _ (or_introl eq_refl)),(L _ (or_intror(or_introl eq_refl))),(L _ (or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached (function_body guestFn_jset) s(function_body guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|refine(conj D(conj B(conj Older _)))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
assert(Small:w2n n+1<dimword 64)by(change(journal_capacity)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia).
split.
- exact(owner_hist_at_entry s z en tx log hp next n Hist Count H Older D B
ltac:(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity) (proj1 Size) Before TxFit Retained eq_refl Small).
- exists(n+n2w 1)%w;split.
+ change(FLOOKUP(globals z |+(journal_key,ValWord(n+n2w 1)%w))journal_key=Some(ValWord(n+n2w 1)%w));rewrite FLOOKUP_UPDATE;reflexivity.
+ rewrite frame_slot_offset by lia;split;[lia|].
intros i Lt;destruct(NewTargets i Lt)as(tb & ky & val0 & Cell & K0 & V0 & off & I & Dom & Sl).
exists tb,ky,val0;refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split].
* assert(De:memaddrs en=memaddrs s)by exact D;rewrite De;exact Dom.
* change(gas_cell z tx off=Word tb).
assert(SmallOff:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
unfold gas_cell;rewrite Older;[exact Sl| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz3637.

Module Qz3638.
Import Qzd81 Qzf20 Qz3108 Qz1a90 Qz1a72.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz80b Qz84d Qzd77 Qz1564 Qz12c Qzd Qzb Qz1741 Qz96 Qzd79 Qz194c Qzd6c Qzdec Qz281 Qz18b5 Qz1e Qzc45 Qz174d Qz26f5 Qzd78 ProtectedGlobal Qzf0f Qz2e71 Qzd81 Qzf Qz819 Qza12 Qz848 Qz1a0 Qzd7b Qz89e Qze32 Qz194b Qz145a Qz18b3 Qzd8a.
Import Qze6d Qza0c Qz162e Qz162f Qze6a.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Section RuntimeMarks.
Context {F:Type}(bs tx log msg fence first:word 64).
Variable extra:word 64->N->Prop.
Lemma runtime_set_history (s t:state 64 F) (in_block:bool) row tab key value ret:
runtime_tables_owning s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->extra log journal_bytes ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owner_journal s tx log ->owner_journal t tx log.
Proof.
intros (hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Log Links BlockOnly Member Slot M T K V Fit Query Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Unique:List.NoDup(map table_address(old++fresh))).
{ rewrite map_app in ND;now apply NoDup_app_remove_r in ND. }
assert(Group:reusable_instance_group s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
pose proof Group as Full.
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Live:truncate_row s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(reusable_address_unique s hp hp item br Ready (proj1 Rb));
pose proof(proj2 Sb);change(gas_cell s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
assert(E:item=r)by(apply(reusable_address_unique s hp hp item r Ready (proj1 Tr));congruence).
now subst item. }
destruct(linked_ordered_insertion s t hp extra pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,extra b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).

intros (Hist & num & Count & Room & Targets).
assert(Check:globals_check journal_key (routine_keeps_global journal_key 16) (function_body guestFn_htab_set)=true)
by(vm_compute;reflexivity).
assert(Ct:FLOOKUP(globals t)journal_key=Some(ValWord num)).
{ rewrite(globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) _ Check s t _ (proj1 M) Run);exact Count. }
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off FitO;unfold gas_cell;apply(proj2 Tframe);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }

destruct(Range _ _ Log)as(_ & _ & LogEnd).
assert(Record:forall i off,w2n i<w2n num ->off+8<=32 ->
gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt FitO.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply(W _ _ _ Log);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros hp0 c H0 C0 off I.
unfold heap_ptr_at in H0,P;rewrite P in H0;injection H0 as <-.
rewrite Ct in C0;injection C0 as <-.
destruct(Hist hp num H Count off I)as(r & S & Tr & Away & Saved).
assert(Off:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
assert(KeyFrame:forall i o,w2n i<w2n num ->(o=0 \/o=8) ->
gas_cell t(journal_slot log i)o=gas_cell s(journal_slot log i)o).
{ intros i o Lt Case;apply Record;clear - Lt Case;lia. }
destruct(bool_decide(table_address item=table_address r))eqn:Match.
+ apply bool_decide_spec in Match.
assert(E:r=item)by(exact(reusable_address_unique s hp hp r item (proj1 Tr)(proj1 Live)(eq_sym Match))).
subst r;exists(replace_arrays item a);split;[rewrite Cells by exact Off;exact S|].
split;[exact New|split].
* intros b len b' len' [-> ->] Seg;apply(proj2(proj1 Kept (replace_arrays item a) ltac:(apply in_elt))
_ _ _ _ Log Seg).
* refine(retained_keys_transport s t log(w2n num)(w2n num)hp stop item(replace_arrays item a)
(N.le_refl _)eq_refl KeyFrame _ Saved).
intros ky Region;destruct Origin as[Same|Fresh].
-- rewrite Same;exact(journal_key_region_grow hp item ky stop Region (proj1 Span)).
-- exact(key_region_after_insertion t hp item ky stop a Fresh Region New (proj1 Span)).
+ assert(Ne:table_address item<>table_address r)by(intro E;assert(Bb:bool_decide(table_address item=table_address r)=true)by(now apply bool_decide_spec);congruence).
exists r;split;[rewrite Cells by exact Off;exact S|].
split;[|exact(conj Away(retained_keys_transport s t log(w2n num)(w2n num)hp stop r r
(N.le_refl _)eq_refl KeyFrame (fun k R=>journal_key_region_grow hp r k stop R (proj1 Span)) Saved))].
apply(widen_truncate_row t hp stop r (proj1 Span));apply(truncate_row_segments s t hp r Tr Dom Byte).
intros b len x Seg InX.
assert(Ij:List.In off[16;32;48;64;24;56])by(clear - I;destruct I as[<-|[<-|[<-|[]]]];cbn[List.In];tauto).
destruct(journal_row off Ij)as(spec & Mem & Eq).
destruct(row_binding_member s tx _ fresh spec Tx Mem)as(xs & q & ys & E & ((_ & Gq) & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite E;apply in_elt).
change(gas_cell s tx(record_offset spec)=Word(table_address q))in Gq;rewrite Eq in Gq.
assert(EqR:r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));congruence).
subst q;rewrite ListEq in InQ;apply in_app_iff in InQ.
apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact InX].
apply in_or_app;destruct InQ as[L|[E1|R]];[auto|subst r;congruence|auto].
- exists num;refine(conj Ct(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tb & ky & val & Cell & K0 & V0 & off & I & D & Sl).
exists tb,ky,val;rewrite !Record by (clear - Lt;lia).
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Cells;[exact Sl|clear - I;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End RuntimeMarks.
End Qz3638.

Module Qz3639.
Import Qz3638 Qz81c Qz89e.
Import Qzdff.
Import Qzd.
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
Import Qzd7f Qz12c Qz1ef8 Qz1741 Qz96 Qzd6c Qzdec Qz281 Qz2e71 Qz160e Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e Qz18b3.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz30fc Qzdfe Qzf20 Qz1a8a Qz1ef6.

Import Qz17c6 Qz1a6d Qzc45 Qz1bd Qzd7b Qz360e Qz360f Qz18c4.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35ab Qz3614 Qzf8b Qz1f34 Qz1e Qz1dd Qz1e3 Qzb Qz3c6 Qz847.

Import Qz1a91 Qz3615 Qz1a8f Qz80b Qzf12 Qz1a69 Qz1210 Qz316d Qz1723 Qza0c Qz18c3 Qz84d.

Theorem mutable_set_rollback (s t:S)bs tx msg fence first owns log row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns log journal_bytes ->
List.In row tx_rows ->record_offset row<>32 ->
gas_cell s tx(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
owned_query (record_key_size row) owns key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Group Bs Tx Log Member Diff Slot M T K V Q Run (Links & J) St.
split.
- split.
+ exact(payment_runtime_set_by s t bs tx msg fence first owns false row dst key value ret
Group Bs Tx Links ltac:(discriminate) Member Slot M T K V (or_intror Q) Run).
+ exact(runtime_set_history bs tx log msg fence first owns s t false row dst key value ret
Group Bs Tx Log Links ltac:(discriminate) Member Slot M T K V (proj1 Q) (proj2 Q) Run J).
- refine(mark_keeps_untouched s t bs tx msg fence first owns (Some false) row dst key value ret
Group Member Diff Slot M T K V Run St _).
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns (Some false) row dst key value ret
Group Member Slot M T K V Run))as Keep.
pose proof Group as(hp & _ & _ & _ & _ & _ & _ & _ & Bound & _).
unfold gas_cell;apply(Keep tx 72 _ Tx).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qz3639.

Module Qz363a.
Import Qz18b8.
Import Qz3637 Qz3639 Qz30fc Qz360e Qz360f Qz3109 Qzd7b Qz1bd Qz18c4 Qzf20 Qz2e71.
Import HostMemory.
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
Import Qzd80 Qz18b7 Qz1a7b Qz13fc Qzd77 Qz12c Qzd Qzb Qz190f Qzd7d Qz96 Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qza0 Qzf0f Qz1a8a Qz1a91 Qz18bb Qz1907 Qz18c0 Qz1a7c Qzdf4 Qz819 Qz848 Qz1a0 Qz89e Qz18b3.
Open Scope N_scope.

Import alignment.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Theorem mutable_jset_rollback (s t:state 64 HostMemory.HostMemory)bs tx log msg fence first (owns:word 64->N->Prop) spec dst key val rv:
mapped s ->owns bs 80 ->owns tx 72 ->owns log journal_bytes ->creation_journal_names s log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
List.In(record_offset spec)[16;48;64] ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->runtime_tables_owning s bs tx msg fence first owns ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Ms OwnB OwnT Jown (J & Cap) Before After Member Off Slot Mut Query Tab K0 Value R Run (Links & J0) St.
pose proof R as(h & os & fs & ws0 & Ptr & Ah & Max & BL & TL & MF & Ff & Fh & Bs & Ts & _ & Tr & _ & _ & _ & Bounds).
destruct(row_binding_member s tx _ _ spec Tr Member)as(xs & q & ys & _ & (Dd & _) & _).
destruct(mutable_jset_writer s t h tx log dst key val rv (record_offset spec) Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)
J Cap Tab K0 Value Ah ltac:(lia) ltac:(lia) Mut (conj Dd Slot) J0 Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write & Je).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(reserved_tables_across_journal s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown
(Nm _ (or_introl eq_refl)) (Nm _ (or_intror(or_introl eq_refl))) Dom Byte Write)as Ren.
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 R Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown) _ _ Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Se:untouched_storage en tx fence).
{ refine(untouched_by_frame s en tx fence St _ Dom _).
- destruct St as((addr & _ & (_ & Field0) & _ & Low & High) & _).
intros tab Sl;rewrite Field0 in Sl;injection Sl as <-.
split;[rewrite <-Field0|split];unfold gas_cell;apply Write;
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia) Field (path_mapped _ _ _ _ Ms Visit) T K V Query Exec (conj L Je) Se)
as((Lf & Jf) & Sf).
split;[exact(conj(caller_table_links_frame fin t End Lf)(admission_journal_frame fin t tx log End Jf))|].
change(untouched_storage (state_frame t) tx fence);rewrite End.
exact Sf.
Qed.
End Qz363a.

Module Qz363b.
Import Qz13fc.
Import Qz3629 Qz2cc1 Qz2cbe Qz2cc3.
Import Qz3628 Qz192c.
Import Qza12.
Import Qz26 Qz1e Qz489 Qze0d.
Import Qz9b Qz12dc Qz136.
Import Qzf Qza1 Qzd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45f Qz257 Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3 Qz2ef Qz1a0 Qz483 Qz1efe Qz432 Qz45e Qz256 Qz1e1e Qz1cae Qz85c Qz487 Qz3ba Qz125c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7a5 Qz7a6 Qz130d Qz9c3 Qz248 Qzd44 Qz362b Qz35a9 Qz359c Qz3595 Qz35a7 Qz2db8 Qz130e Qz1cd5 Qz1f5c Qz1e5c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz362e Qz1f00 Qz1f01 Qz1efa Qz1de8 Qz1b7c Qzf20 Qz1773 Qz19cf Qz1dac Qz1e5f Qz18e1 Qz96 Qz18d5 Qz15af Qz1e50 Qz819 Qz12c Qz1ef6 Qz19cd Qzc42 Qza0c Qz30e8 Qz1314 Qzd78.

Theorem reserved_sponge_frame (start head entry t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp top:
mapped entry ->heap_ptr_at entry hp ->heap_ptr_at t top ->aligned 3 top ->
w2n hp<=w2n top ->w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals entry)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws") ->
memaddrs t=memaddrs entry ->be t=be entry ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a) ->
(forall a,w2n heap_limit<=w2n a ->memory t a=memory entry a) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
live entry ->live t /\(tx_rows_ready entry tx ->tx_rows_ready t tx).
Proof.

intros Me H Ht At Sp1 Sp2 Names World Dm Bm Low High Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live Old.
pose proof Old as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
pose proof Tb as(hq & a0 & b0 & Hq & Al & Cap & Grp).
pose proof(warm_heap_unique entry hq hp Hq H)as ->.
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split.
2:{ intros R;exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre R H Ht Sp1 ltac:(lia) Dm Bm (fun a Bound Hi=>Band a ltac:(lia) Hi)). }
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|lia]. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End Qz363b.

Module Qz363c.
Import Qz362d Qz361a Qz3610 Qz3636 Qza01 Qze0e Qz3622 Qz281 Qz363a Qz89e.
Import Qzb.
Import Qz13fc.
Import Qz3629 Qz2cc1 Qz2cbe Qz2cc3.
Import Qz3628 Qz192c.
Import Qza12.
Import Qz26 Qz1e Qz489 Qze0d.
Import Qz9b Qz12dc Qz136.
Import Qzf Qza1 Qzd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45f Qz257 Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3 Qz2ef Qz1a0 Qz483 Qz1efe Qz432 Qz45e Qz256 Qz1e1e Qz1cae Qz85c Qz487 Qz3ba Qz125c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7a5 Qz7a6 Qz130d Qz9c3 Qz248 Qzd44 Qz362b Qz35a9 Qz359c Qz3595 Qz35a7 Qz2db8 Qz130e Qz1cd5 Qz1f5c Qz1e5c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz362e Qz1f00 Qz1f01 Qz1efa Qz1de8 Qz1b7c Qzf20 Qz1773 Qz19cf Qz1dac Qz1e5f Qz18e1 Qz96 Qz18d5 Qz15af Qz1e50 Qz819 Qz12c Qz1ef6 Qz19cd Qzc42 Qza0c Qz30e8 Qz1314 Qzd78.


Import Qz363b Qz1ea8 Qz1ea1 Qz251c Qz81c Qz80b Qz9c3 Qz257 Qz248 Qz186a Qz1ea9 Qz15 Qza0.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")outside_state_init root=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reserved_code_hash (start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start root s ->
heap_ptr_at s hp ->has_word s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->owns(block_key_address bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in
live owns s ->exists en fin,reached root s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")clen /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
live larger en /\owned_query 32 larger hp /\(tx_rows_ready s tx ->tx_rows_ready en tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_ & (Sc & _) & (hq & a0 & b0 & Hq & Al & Cap & _) & _) & _).
pose proof(warm_heap_unique _ hq hp Hq H)as ->.
destruct(receipt_hash_count s t hp clen _ _ _ ret Ms H Cap Clen (reached_set_code_workspace start s M Base Root) Run)
as(en & fin & Visit & Hh & Hc & Loc & Top & Span & AllNames & Dm & Bm & Keep & Eu & Back).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In] in I|-*;tauto).
pose proof(aligned_heap_next hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Ms) hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)
Names World Dm Bm (fun a Lo Hi=>Keep a Lo(or_introl Hi))
ltac:(intros a Up;apply Keep;[change(w2n sponge_frontier)with 2701132496;change(w2n heap_limit)with 2952790016 in Up;lia|right;lia])
Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid & Rows).
assert(Group:runtime_tables_owning en bs tx msg fence first larger).
{ refine(runtime_tables_with_block s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate (proj1 Span)(proj2 Span)
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns (block_key_address bs) (w2n pl)
ltac:(lia) A B KeyOwn Pre (proj1 Sc) H Top ltac:(lia) (Names _ (or_introl eq_refl))
(Names _ (or_intror(or_introl eq_refl))) Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt heap_limit);change(dimword 64)with 18446744073709551616 in *;lia).
split;[exact Fit|].
intros x(j & Jj & ->);exists hp,32;split;[right;auto|unfold contained_word].
rewrite(query_cell_address hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End Qz363c.

Module Qz363d.
Import Qz3636.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qz1e Qz96 Qz136 Qzf63 Qz1ea0 Qz1ea1 Qz953 Qz314 Qzb1 Qzb Qzc7 Qz754 Qz7f8.
Import asm.
Import Qz1a88.
Import extra.
Import Qz1ea2 Qz1ea4 Qz1ea5 Qzdfe Qza0 Qz12c Qz314 Qzb Qz2ef Qz9b Qz1a0 Qz96 Qz1ea3.
Import Parameters.
Import Qz1ea6.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz9c3 Qz257 Qz248.
(* Both allocation paths preserve the world-state pointer. *)
Local Example updates_ws:keeps_key(strlit "ws")outside_state_init code_account_updates=true.
Proof. vm_compute;reflexivity. Qed.
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=set_code_updates.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->state_frame y=state_frame x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall k,List.In k [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->P x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem receipt_code_updates t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")ptr ->has_word s(strlit "code_len")n ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If code_cache_guard code_slice_install panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]code_account_updates).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall (u v:state 64 F) w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(seq_return_after g q s t ret Exit Run)as(u & Test & Rest).
pose proof(reached_root set_code_updates s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & V & NZ & Install)| ->];[|exact Ps].
assert(Site:reached root s code_slice_install s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run code_cache_guard code_slice_install panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp & H & Al & Max).
destruct(placed_code_slice_high s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back & Hi).
assert(HS:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(mapped_preserved _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp (reached_trans _ _ _ _ _ _ Site Visit) T K Val Slot
(Transfer s x _ _ M Fm ltac:(apply G;discriminate) ltac:(intros k [<-|[<-|[<-|[]]]];apply G;discriminate)(fun a0 A0=>Hi a0 ltac:(lia)) Ps) Ev). }
assert(Address:forall key,has_word s(strlit "addr")key ->has_word u(strlit "addr")key)
by(intros key K;unfold has_word;rewrite(frame_slot_sound(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound(strlit "h") g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args & p & ls & sh & val & z & last & A & Look & Site & Ev & Body & E & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Key:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as <-;reflexivity. }
pose proof(Account _ en z val (or_introl eq_refl) Site Key (Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:has_word c(strlit "h")hash)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,has_word s(strlit "addr")key ->has_word c(strlit "addr")key)
by(intros key K;unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp & Ptr & Al & Max).
destruct(receipt_account_count c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back & Hi).
eapply(Same fin);[exact(mapped_preserved _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v (or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _ (path_mapped _ _ _ _ M Body) Frame (proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1(path_mapped _ _ _ _ M Body)) updates_ws Visit)) Keys Hi Pc) Exec).
Qed.
End UpdatesHigh.
End Qz363d.

Module Qz363e.
Import Qz362d Qz361a Qz3610 Qz3636 Qza01 Qze0e Qz3622 Qz281 Qz363a Qz89e.
Import Qzb.
Import Qz13fc.
Import Qz3629 Qz2cc1 Qz2cbe Qz2cc3.
Import Qz3628 Qz192c.
Import Qza12.
Import Qz26 Qz1e Qz489 Qze0d.
Import Qz9b Qz12dc Qz136.
Import Qzf Qza1 Qzd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45f Qz257 Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3 Qz2ef Qz1a0 Qz483 Qz1efe Qz432 Qz45e Qz256 Qz1e1e Qz1cae Qz85c Qz487 Qz3ba Qz125c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7a5 Qz7a6 Qz130d Qz9c3 Qz248 Qzd44 Qz362b Qz35a9 Qz359c Qz3595 Qz35a7 Qz2db8 Qz130e Qz1cd5 Qz1f5c Qz1e5c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz362e Qz1f00 Qz1f01 Qz1efa Qz1de8 Qz1b7c Qzf20 Qz1773 Qz19cf Qz1dac Qz1e5f Qz18e1 Qz96 Qz18d5 Qz15af Qz1e50 Qz819 Qz12c Qz1ef6 Qz19cd Qzc42 Qza0c Qz30e8 Qz1314 Qzd78.


Import Qz363b Qz1ea8 Qz1ea1 Qz251c Qz81c Qz80b Qz9c3 Qz257 Qz248 Qz186a Qz1ea9 Qz15 Qza0.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Import Qz363c Qz363d Qz18d2 Qzdfe.
Theorem reserved_set_code (start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start root s ->
heap_ptr_at s hp ->has_word s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->owns(block_key_address bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in

has_word s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->
let Q:=fun x=>live larger x /\tx_rows_ready x tx in
(forall en x y v dst desc,reached root s set_code_updates en ->reached set_code_updates en(function_body guestFn_jset)x ->
owned_query 32 larger hp ->has_word x(strlit "t")dst ->has_word x(strlit "key")hp ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word dst ->Q x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
(forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->tx_rows_ready s tx ->(live owns t /\tx_rows_ready t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia) Sp Pl Bo Bt Mt Tw Old)
as(en & fin & Visit & Hh & Hc & Loc & Eu & Back & Jen & Words & Rows & TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback bs tx log fence).
set(Q:=fun y=>Q0 y /\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->state_frame y=state_frame x ->Q x ->Q y).
{ intros x y My E ((Jx & Rx) & TrackX).
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y (proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Fee St). }
split;[|change(tx_rows_ready(state_frame y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex
(or_introl Own) Ord Fr x y Mx (f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gts & _);exact Gts. }
assert(CodeEn:has_word en(strlit "code")ptr).
{ unfold has_word in *;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key K;unfold has_word in *;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y /\(Track x ->Track y)) ->Q y)
by(intros x y (_ & Tx) (Ly & Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(receipt_code_updates en Q tx ptr clen hp Men Same _ _
(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx (proj1 Qx) E))
(fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(reached_trans _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx) E))fin ret Ts Hh CodeEn Hc Eu (conj (conj Jen(Rows Rd))TrackEn)).
- intros x((((_ & _ & (h0 & a0 & b0 & H0 & Al0 & Cap0 & _) & _) & _) & _) & _);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx & Rx) & J0).
assert(Names:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm)
(proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World (table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a _=>table_older_words _ _ _ _ Fm a) High Fr (or_introl Pre) BsA ArrF BsW ltac:(lia) Sp Pl Bo Bt Mt Tw Jx)as(Jy & Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger
(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm))
(table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm)
(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a Bound _=>table_older_words _ _ _ _ Fm a Bound) L
(Nm _ (or_intror(or_intror(or_introl eq_refl)))) Fee St). }
destruct(Same fin t(mapped_preserved _ _ _ _ Run Ms)Back End)as((Lt & Rt) & Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(runtime_table_restriction t bs tx msg fence first larger owns (fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End Qz363e.

Module Qz363f.
Import Qz2cbe Qz2ce9 Qz1907 Qz362e Qz2db8 Qz1905.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz35a9 Qz35a5 Qz35a7 Qz1773 Qz18cb Qz136.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables (ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\index_message_separation u msg).


Theorem loop_journal_data (s t:S) hp top cnt:
mapped s ->heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
globals t=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord cnt) ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp top log ->
frame_record ev ->owns log journal_bytes ->creation_journal_bounds bs tx log bo arr floor ->
P s ->Scan t ->P t /\(tx_rows_ready s tx ->tx_rows_ready t tx).
Proof.
intros M Ptr Al Span Gl Dom Byte Write Fr Owned (BL & LB & BA & AT & AF)
((Sc & _) & Cache & (Storage & cap & Hcap & Account) & Link & (src & From & Src) & dst & To & Dst) St.
pose proof(proj1 Sc)as Tables.
pose proof Tables as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Fp & _).
pose proof(eq_trans(eq_sym H0)Ptr)as Eq0;injection Eq0 as ->.
pose proof(eq_trans(eq_sym Hcap)Ptr)as Ec;injection Ec as ->.
assert(After:heap_ptr_at t top)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Old:journal_older_frame s t hp log)by(intros a Ha;exact(Write a(or_introl Ha))).
split.
2:{ intros R;refine(tx_rows_ready_hole_below s t bs tx msg fence first owns log journal_bytes hp top Tables Owned ltac:(lia) ltac:(lia) R Ptr After (proj1 Span) Dom Byte _).
intros a Ha Hole;apply Old;lia. }
split;[exact St|split].
2:{ destruct(journal_keeps_creation_rows s t bs tx msg fence first owns hp log hp Tables Ptr Owned ltac:(lia) (N.le_refl _) Storage Account Ts Dom Byte Old)as(Empty & Ready).
split;[exact(conj Empty(ex_intro _ top(conj After(raise_account_row t tx hp top Ready(proj1 Span)))))|].
split.
- unfold gas_cell;rewrite Write;[exact Link| |];destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;
change(w2n hp<=w2n top<=scratchStart)in Span;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell s msg j).
{ intros j Hj;unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));split;[exists src|exists dst];auto. }
destruct Cache as((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
pose proof Live0 as(h & H & A & Max & Base & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Size & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a /\exists b len,R b len /\contained_word b len a /\
~(w2n log<=w2n a<w2n log+journal_bytes)).

pose proof(eq_trans(eq_sym H)Ptr)as Eh;injection Eh as ->.
assert(New:runtime_tables_owning t bs tx msg fence first R).
{ refine(reserved_tables_across_journal s t bs tx msg fence first hp top R log Full Ptr After Al Span BL ltac:(lia)(or_introl Owned) _ Ts Dom Byte Old).
rewrite Gl,!FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall a,watch a ->memory t a=memory s a).
{ intros a (_ & b & len & O & (Low & High) & Away);apply Old;[|exact Away].
destruct Full as(h1 & _ & _ & _ & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H1)Ptr)as Eq1;injection Eq1 as ->.
destruct(Bounds b len O);lia. }
pose proof(proj1 Span)as Grow;pose proof(proj2 Span)as Limit.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists (n2w 88),(w2n bs+80-88).
split;[right;left;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
assert(Cache:live_cache t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(cache_regions_frame s t hp top w item Ready Grow
ltac:(rewrite Gl,!FLOOKUP_UPDATE;reflexivity) Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low & _);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(instance_segment_after_header s hp item (proj2(proj2(proj2(proj2 Ready)))) b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold contained_word in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split.
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).
Qed.
End Transfer.
End Qz363f.

Module Qz3640.
Import Qz2cbe Qz2cf1.
Import Qz1dac.
Import Qz2cf0 Qz18c5.
Import Qz2cd4 Qz2cd5 Qz2cd6.
Import Qz3628 Qz192c.
Import Qz3629.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import Qz2c9f Qz2ca1 Qz362b Qz1e60 Qz1e5f Qz18d5 Qz1e50 Qz136 Qz96 Qz1a68 Qz80b Qz81c Qz35ac Qz15af Qz1a70 Qz1773 Qz18cb.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).

Definition commit_layout (s:S):=Lay s /\Scan s owns /\authorization_tables s written second /\
forall a,(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a ->
memory s a=memory head a.

Theorem loop_account_layout (s t:S) row dst key value ret:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
List.In row tx_rows ->~List.In(record_offset row)[8;24;40;56] ->record_offset row<=64 ->
strong_transaction_target s row dst ->gas_cell s tx(record_offset row)=Word dst ->
owned_query (record_key_size row) owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
commit_layout s ->commit_layout t /\
((record_offset row=16 \/record_offset row=48) ->tx_rows_ready s tx ->tx_rows_ready t tx).
Proof.
intros M Fr Sub Pl Bo Link Member Off Size Linked Slot (Fit & Cover) T K V Run (L & (Sc & Ix) & Tb & Wt).
pose proof(join_reservations s bs tx msg fence first owns owns (proj1 Sc) (proj1 Sc))as Full.
destruct(tx_leaf_layout_scan_strong_s s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns owns row dst key value ret M L Ix Full Sub Member Off Size Linked Slot Fit Cover T K V Run)as(Lt & St & New & Stable & High & Warm0 & _ & Exp).
split.
2:{ intros Offs Rows.
refine(tx_rows_after_strong_set s t bs tx msg fence first owns row dst key value ret (proj1 Sc) Member Offs Slot M T K V Run Rows _ Exp).
intros i OffI;unfold gas_cell;apply(Stable tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto))).
destruct(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & Fp & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Keep:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O;exact(Stable b len a(or_introl O))).
assert(Warm:forall h r,heap_ptr_at s h ->reusable_instance_ready s h r ->gas_cell s msg 152=Word(table_address r) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a)
by(intros h r H Rr;exact(Warm0 h r 152 H Rr(or_introl eq_refl))).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
- destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
- apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
- apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply Mw;lia.
- inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_ & Sl) & _);change(gas_cell s msg 152=Word(table_address r))in Sl.
assert(E:tab=table_address r).
{ unfold gas_cell in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:instance_segments r(table_address r)88)by(left;auto).
pose proof(ready_segments_below s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply Mw;lia.
- apply Mw;lia.
Qed.
End Storage.
End Qz3640.

Module Qz3641.
Import Qz1210.
Import Qz3640 Qz2cf4 Qz2cf3 Qz2cc8 Qz19cd Qz2cad Qzdee.
Import Qz1dac.
Import Qz1a7b.
Import Qz2cd4 Qz2cd5 Qz2cd6.
Import Qz3628 Qz192c.
Import Qz3629.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import Qz2c9f Qz2ca1 Qz362b Qz1e60 Qz1e5f Qz18d5 Qz1e50 Qz136 Qz96 Qz1a68 Qz80b Qz81c Qz35ac Qz15af Qz1a70 Qz1773 Qz18cb.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Theorem loop_journal_layout (s t:S) (next cnt:word 64):
mapped s ->frame_record ev ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->
owns log journal_bytes ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord cnt) ->
memaddrs t=memaddrs s ->be t=be s ->aligned 3 next=true ->
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n next /\w2n next<=w2n heap_limit /\journal_write_frame s t hp next log) ->
L s ->L t.
Proof.
intros Ms Fr Pre Ord OwnLog JLo JB BA AT ArrF PB MT TW G Dm Bm Al Grow (Lay & (Sc & Ix) & Tb & Wt).
assert(JHi:w2n log+journal_bytes<=w2n tx)by lia.
pose proof Tb as(hp & a0 & b0 & H & Alh & Cap & Grp).
destruct(Grow hp H)as(Lo1 & Hi1 & Write).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique_rd _ h1 hp H1 H)as E1;subst h1.
assert(Ht:heap_ptr_at t next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n log \/w2n log+journal_bytes<=w2n a) ->memory t a=memory s a).
{ intros a Hi Hole;apply Write;[left;exact Hi|lia]. }
assert(Span:w2n hp<=w2n next<=w2n heap_limit)by lia.
destruct(authorization_layout_hole_frame_sz_rd s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp next log journal_bytes
Lay Ix Ms H Ht Al Span
(fun old fresh warm _ _ _ G0 a C=>lookup_cells_avoid_hole_sz_rd s bs tx msg fence first hp log journal_bytes owns old fresh warm RT OwnLog JLo JHi H G0 a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm Band)as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).

split;[exact Lt|split;[exact(conj(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns _ RCt)Ixt)|split]].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n log+journal_bytes<=w2n a)by(intros ax Wax;lia).
exact(authorization_tables_frame s t written second hp next Tb H Ht Al Span Dm Bm(fun a Wa Ha=>Band a Ha(or_intror(Ab a Wa)))Ord).
- intros a Hit;rewrite<-(Wt a Hit).
pose proof(authorization_tables_floor s written second hp Tb H).
destruct(auth_band_cases start bs pl bo ev msg tab a Hit)as[W|(EndA & _)];[|apply Band;lia].
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Inside;apply Band;lia.
+ subst a;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n next<=scratchStart)in Hi1.
apply Write;[right|];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Storage.
End Qz3641.

Module Qz3642.
Import Qz363f Qz35ac Qz2cbe Qz2cf1 Qz18d2.
Import Qz18ce Qz1daa.
Import Qz3641 Qz190f Qz1e91.
Import Qz1210.
Import Qz3640 Qz2cf4 Qz2cf3 Qz2cc8 Qz19cd Qz2cad Qzdee.
Import Qz1dac.
Import Qz2cf0 Qz18c5.
Import Qz2cd4 Qz2cd5 Qz2cd6.
Import Qz3628 Qz192c.
Import Qz3629.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import Qz2c9f Qz2ca1 Qz362b Qz1e60 Qz1e5f Qz18d5 Qz1e50 Qz136 Qz96 Qz1a68 Qz80b Qz81c Qz35ac Qz15af Qz1a70 Qz1773 Qz18cb.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).

Local Abbreviation row48:=(Build_record_table 48 32 32 8).
Local Abbreviation Qst:=(fun x=>live x /\tx_rows_ready x tx).
Lemma code_48_set (s t:S) dst key val ret:
mapped s ->(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
owned_query 32 owns key ->gas_cell s tx 48=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Qst s ->Qst t.
Proof.
intros M Sub Fr PB BT Link Q Slot T K V Run ((Ls & Data) & Rs).
pose proof Ls as(LayS & (Sc & Ix) & _).
assert(Tin:List.In row48 tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
assert(Off:~List.In(record_offset row48)[8;24;40;56])by(vm_compute;intuition discriminate).
pose proof(strong_target_of_rows s tx row48 dst Rs (or_intror eq_refl) Slot)as Strong.
pose proof(loop_account_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex s t row48 dst key val ret M Fr Sub PB BT Link Tin Off ltac:(cbn;lia) Strong Slot Q T K V Run Ls)as(Lt & NextRows).
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->runtime_tables_owning s bs tx msg fence first R ->
runtime_tables_owning t bs tx msg fence first R).
{ intros R Inc RT.
pose proof(join_reservations s bs tx msg fence first owns R (proj1 Sc) RT)as Full.
assert(QR:owned_query 32 R key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & O & Fit);exists b,len;exact(conj(Inc _ _ O)Fit)]. }
destruct(tx_leaf_layout_scan_strong_s s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns R row48 dst key val ret
M LayS Ix Full Sub Tin Off ltac:(cbn;lia) Strong Slot (proj1 Q) (proj2 QR) T K V Run)as(_ & _ & New & _).
exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror O) New). }
split;[split;[exact Lt|]|exact(NextRows (or_intror eq_refl) Rs)].
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t (Some false) row48 dst key val ret M Fr Sub Tin _ Slot T K V Run _ Data).
- split;discriminate.
- intros R Inc ((RT & _) & _);destruct Lt as(_ & ((_ & Cat) & Sep) & _).
exact(conj(conj(Post R Inc RT)Cat)Sep).
Qed.

Theorem loop_code_publish (root:prog 64)(entry s t:S) dst key val rv:
mapped entry ->reached root entry jset s ->
(forall b len,base b len ->owns b len) ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written+88<=w2n second ->gas_cell head msg 152=Word tab ->
creation_journal_names s log ->
owned_query 32 owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
gas_cell s tx 48=Word dst ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Qst s ->Qst t.
Proof.
intros M At Base Fr Geo PB MT TW Ord Link (J & Cap) Q Tab K0 Value Slot Run ((Init & Data) & Rows).
pose proof Geo as(Before & JB & BA & AT & FloorLo).
pose proof Init as(_ & (R & _) & _).
pose proof(proj1 R)as(h & os & fs & ws0 & H & _ & Max & BL & TL & MF & Ff & Fh & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer_frame root entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Field:gas_cell en tx 48=Word dst).
{ unfold gas_cell;rewrite Write;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,heap_ptr_at s q ->w2n q<=w2n top /\w2n top<=w2n heap_limit /\journal_write_frame s en q top log).
{ intros q Hq;rewrite(warm_heap_unique_rd _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(loop_journal_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply message_prefix_region) ltac:(lia) Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
destruct(loop_journal_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s en h top _ Ms H Al Span Names Dom Byte Write Fr Jown Geo Data (proj1(proj2 Mid)))as(MidData & Rnext).
destruct(code_48_set en fin dst key val v Me Base Fr PB ltac:(lia) Link Q Field T K V Exec (conj(conj Mid MidData)(Rnext Rows)))as(Last & Rd).
split;[|change(tx_rows_ready(state_frame t)tx);rewrite End;exact Rd].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second _ ev addresses Ex ltac:(apply Base;left;right;auto) Ord Fr fin t(mapped_preserved _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End) Last).
Qed.
End Storage.
End Qz3642.

Module Qz3643.
Import Qz848.
Import Qz362d Qz361a Qz3610 Qz3636 Qza01 Qze0e Qz3622 Qz281 Qz363a Qz89e.
Import Qz1e00 Qz1029 Qz483 Qzd7d Qz15af.
Import Qz363e Qz3642 Qz1ca0 Qz85c Qz2cb4 Qz2cae Qz1974 Qz95a Qza14 Qz190f Qzd80 Qzd77 Qz18d2 Qz1d0.
Import Qzb.
Import Qz13fc.
Import Qz3629 Qz2cc1 Qz2cbe Qz2cc3.
Import Qz3628 Qz192c.
Import Qza12.
Import Qz26 Qz1e Qz489 Qze0d.
Import Qz9b Qz12dc Qz136.
Import Qzf Qza1 Qzd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45f Qz257 Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3 Qz2ef Qz1a0 Qz483 Qz1efe Qz432 Qz45e Qz256 Qz1e1e Qz1cae Qz85c Qz487 Qz3ba Qz125c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7a5 Qz7a6 Qz130d Qz9c3 Qz248 Qzd44 Qz362b Qz35a9 Qz359c Qz3595 Qz35a7 Qz2db8 Qz130e Qz1cd5 Qz1f5c Qz1e5c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz362e Qz1f00 Qz1f01 Qz1efa Qz1de8 Qz1b7c Qzf20 Qz1773 Qz19cf Qz1dac Qz1e5f Qz18e1 Qz96 Qz18d5 Qz15af Qz1e50 Qz819 Qz12c Qz1ef6 Qz19cd Qzc42 Qza0c Qz30e8 Qz1314 Qzd78.


Import Qz363b Qz1ea8 Qz1ea1 Qz251c Qz81c Qz80b Qz9c3 Qz257 Qz248 Qz186a Qz1ea9 Qz15 Qza0.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Import Qz363c Qz363d Qz18d2 Qzdfe.

Theorem authorization_code_site (start head call hs u t:S) (lower:N) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body call ->
reached deleg_body call valid_authority_body hs ->has_word hs(strlit "authority")key ->owned_query 20 owns key ->
lreach valid_authority_body hs q u ->calls_here q(strlit "set_code")xs ->Qz1d0.entry_call u(strlit "set_code")xs b ls rt ->
let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->finish_or_error o ->lower<=clock t ->
frame_record child ->(forall a len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet endp a len ->owns a len) ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->gas_cell head msg 152=Word tab ->
(forall x,reached deleg_body call(function_body guestFn_jset)x ->creation_journal_names x log) ->
let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
(forall (R:word 64->N->Prop) p x y v,(forall a len,owns a len ->R a len) ->
(p=function_body guestFn_get_account \/p=function_body guestFn_modify_state_commit) ->
reached deleg_body call p x ->has_word x(strlit "addr")key ->owned_query 20 R key ->
evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
live R x ->tx_rows_ready x tx ->(live R y /\tx_rows_ready y tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->tx_rows_ready s tx ->(live owns t /\tx_rows_ready t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(reached_trans _ _ _ _ _ _ Hs(lreach_reached _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(delegation_set_code_entry call u q xs b ls rt (proj1 Mc) Ru Here Enter)as(-> & ptr & clen & Hcode & Hlen & _).
pose proof(valid_body_mutation_addr hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(quiet_call_finishes_as_return u t (strlit "set_code") xs _ ls rt o (proj1 Mu) ltac:(vm_compute;reflexivity) Enter Run Fin)as[ret ->].
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_ & _ & (hp & a0 & b0 & H & _) & _) & _).
pose proof Geo as(BL & LB & BA & AT & AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret
M Base (reached_trans _ _ _ _ _ _ Root At) H Hlen Run Fr ltac:(apply Sub;left;apply message_prefix_region) ltac:(apply Sub;left;left;apply active_key_region)
ltac:(lia) AF BsW Ord Sp Pl ltac:(lia) ltac:(lia) Mt Tw Hcode ltac:(apply Sub;left;right;auto) _ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first (fun a len=>owns a len \/(a=hp /\len=32))
row dst hp desc v (path_mapped _ _ _ _ (Mu:mapped s) (reached_trans _ _ _ _ _ _ Visit Rj))
_ _ _ (Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))
BL L _ _ Slot _ Q T K V (proj1(proj1(proj1(proj2(proj1 OldX))))) EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex
set_code_updates en x y dst hp desc v (path_mapped _ _ _ _ (Mu:mapped s) Visit) Rj _ Fr Geo Pl Mt Tw Ord Link
(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj))) Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh (X & RX) EvalX.
pose proof(reached_return_time _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step (fun a len=>owns a len \/(a=hp /\len=32)) p x y v (fun _ _ O=>or_introl O) Kind
(reached_trans _ _ _ _ _ _ At Hit)(Inh key Addr) _ EvalX ltac:(lia) X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a & len & O & Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End Qz3643.

Module Qz3644.
Import Qz2cbe Qz2ce9.
Import Qz18ce Qz1daa.
Import Qz3641 Qz190f Qz1e91.
Import Qz1210.
Import Qz3640 Qz2cf4 Qz2cf3 Qz2cc8 Qz19cd Qz2cad Qzdee.
Import Qz1dac.
Import Qz1a7b.
Import Qz2cd4 Qz2cd5 Qz2cd6.
Import Qz3628 Qz192c.
Import Qz3629.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import Qz2c9f Qz2ca1 Qz362b Qz1e60 Qz1e5f Qz18d5 Qz1e50 Qz136 Qz96 Qz1a68 Qz80b Qz81c Qz35ac Qz15af Qz1a70 Qz1773 Qz18cb.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).
Lemma commit_layout_same s t:owns fence(w2n first-w2n fence) ->w2n written<=w2n second ->
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->L s ->L t.
Proof.
intros owned Ord M E D B A.
- destruct A as(Layout & Gr & Pair & Words).
pose proof Pair as(h & a & b & Ptr & Al & Max & _).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
split;[|split;[exact(registered_scan_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+ refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s t h h Ex Layout (proj2 Gr) M Ptr Top Al (conj (N.le_refl _) Max) _ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+ exact(authorization_tables_frame s t written second h h Pair Ptr Top Al ltac:(lia) D B (fun c _ _=>f_equal(fun m=>m c)Mem) ltac:(lia)).
+ intros;rewrite Mem;auto.

Qed.

Theorem loop_jset_layout (entry s t:S) key rv:
mapped entry ->reached commit entry jset s ->has_word entry(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->gas_cell head msg 152=Word tab ->
creation_journal_names s log ->
commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
L s ->L t /\(tx_rows_ready s tx ->tx_rows_ready t tx).
Proof.
intros M At Addr Q Base Fr (Before & JB & BA & AT & FloorLo) PB MT TW Ord Link (J & Cap) (Storage & hp & H & Account) Run Init.
pose proof Init as(_ & (R & _) & _).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
destruct(commit_jset_operands entry s tx (proj1 M) At Ts)as(dst & arg & val & _ & Slot & Tab & Key & Value).
pose proof(modify_state_commit_journal_key entry s key (proj1 M) Addr At)as K0.
change(has_word s(strlit "key")key)in K0;unfold has_word in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer_frame commit entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
destruct(journal_keeps_creation_rows s en bs tx msg fence first owns h log h (proj1 R) H Jown After
(N.le_refl _) Storage Account (Nm _ (or_intror(or_introl eq_refl)))Dom Byte (fun a Hi=>Write a(or_introl Hi)))as(Empty & Ready).
assert(TxWord:forall i,i<=64 ->gas_cell en tx i=gas_cell s tx i).
{ intros i Bound;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Field:gas_cell en tx 16=Word dst)by(now rewrite TxWord by lia).
assert(Strong:strong_transaction_target en modified_account_spec dst).
{ apply(creation_account_destination en tx h dst Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as <-;lia. }
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.

assert(Grow:forall q,heap_ptr_at s q ->w2n q<=w2n top /\w2n top<=w2n heap_limit /\journal_write_frame s en q top log).
{ intros q Hq;rewrite(warm_heap_unique_rd _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(loop_journal_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply message_prefix_region) Ord Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
pose proof(loop_account_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en fin modified_account_spec dst key val v Me Fr Base PB ltac:(lia) Link Member ltac:(vm_compute;intuition discriminate) ltac:(unfold modified_account_spec;cbn;lia) Strong Field Q T K V Exec Mid)as(Last & NextRows).
split.
2:{ intros Rs;change(tx_rows_ready(state_frame t)tx);rewrite End.
apply(NextRows (or_introl eq_refl)).
refine(tx_rows_ready_hole_below s en bs tx msg fence first owns log journal_bytes h top (proj1 R) Jown After ltac:(lia) Rs H Top (proj1 Span) Dom Byte _).
intros a Hi Hole;apply Write;lia. }
exact(commit_layout_same fin t ltac:(apply Base;left;right;auto) Ord (mapped_preserved _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End) Last).
Qed.
End Storage.
End Qz3644.

Module Qz3645.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz35a9 Qz35a5 Qz35a7 Qz1773 Qz18cb Qz136.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables (ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\index_message_separation u msg).

Theorem loop_commit_data input ctxt s0 k lower (s t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start commit s ->lower<=clock t ->
creation_journal_names s log ->
mapped s ->has_word s(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
P s ->Scan t ->P t.
Proof.
intros D Init U Pair Root Time Names M Addr Q Sub Room Fr Bounds Run
((Sc & Ix) & Cache & Rows & Link & (src & From & Src) & dst & To & Dst) End.
assert(Reg:registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
destruct(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower commit s t key ret D Init U Pair Root Time (or_introl(conj eq_refl Names))
M Addr Q Owned Room Bounds Rows Run(conj Reg Cache))as(Next & _ & CT).
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _).
pose proof(w2n_lt h)as HL.
destruct Bounds as(BL & LB & BA & AT & AF).
destruct Names as(J & Cap).
set(watch:=fun a:word 64=>a=(ev+n2w 112)%w \/a=(msg+n2w 16)%w \/a=(msg+n2w 32)%w).
assert(Cover:forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len /\contained_word b len a).
{ intros a [->|Cases].
- left;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|].
unfold contained_word;destruct Cases as[->| ->];rewrite frame_slot_offset by lia;lia. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a Hit;destruct(Cover a Hit)as[H|_].
- change(2952790016<=w2n a)in H;change(w2n h<=2952790016)in Max;lia.
- destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n h<=2952790016)in Max.
destruct Hit as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(registered_regular_commit_cells s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Addr Q Sub Room Cover Away BL ltac:(lia) ltac:(lia) ltac:(lia) J Cap Reg Rows Run)as(_ & _ & Keep).
split;[exact End|split;[exact CT|]].
split;[exact Next|split;[unfold gas_cell;rewrite Keep by(now left);exact Link|]].
split;[exists src|exists dst];split;try assumption;unfold gas_cell;rewrite Keep by(right;auto);assumption.
Qed.
End Transfer.
End Qz3645.

Module Qz3646.
Import Qz362d Qz363a Qz3622 Qz1909 Qz1908 Qz89e.
Import Qz2cbe.
Import Qz3644 Qz3645 Qz1e8d Qz1daa Qz18ce Qz18c6 Qz190a Qz190b Qzd85.
Import Qz3641 Qz190f Qz1e91.
Import Qz1210.
Import Qz3640 Qz2cf4 Qz2cf3 Qz2cc8 Qz19cd Qz2cad Qzdee.
Import Qz1dac.
Import Qz1a7b.
Import Qz2cd4 Qz2cd5 Qz2cd6.
Import Qz3628 Qz192c.
Import Qz3629.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import Qz2c9f Qz2ca1 Qz362b Qz1e60 Qz1e5f Qz18d5 Qz1e50 Qz136 Qz96 Qz1a68 Qz80b Qz81c Qz35ac Qz15af Qz1a70 Qz1773 Qz18cb.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_commit input ctxt s0 k lower (en t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start commit en ->lower<=clock t ->
creation_journal_names en log ->
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->
w2n msg+176<=w2n packet ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->gas_cell head msg 152=Word tab ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
live en ->live t /\(tx_rows_ready en tx ->tx_rows_ready t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run (Layout & Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence /\L x /\(tx_rows_ready en tx ->tx_rows_ready x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St & hp & H & A) & Ls & Ready & TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0 & B0 & L0 & Fee & St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z (proj1(proj1(proj1(proj2 Ls)))) Owned Eq Dom Byte Fee St0). }
2:{ exact(commit_layout_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq & Hq & Rq).
exists hq;split;[unfold heap_ptr_at;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0 & Sl & Ry).
exists r0;split;[unfold gas_cell;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(carried_storage_before s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(observed_commit_return en t IH ret Map Run _ Same _ (fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite<-Eq;exact My).
exact(Same x y Mx (f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C & Lu & ReadyU & Ju0).
destruct Kind as[->| ->].
2:{ pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm & _ & Bm & _);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) (proj1 Map) Visit)as Bind.
assert(Ju:creation_journal_names u log).
{ destruct Names as(J & Cap);split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(loop_jset_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv & KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A & B & L0 & Fee & St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands en u tx (proj1 Map) Visit Ts)as(dst & arg & val & _ & Slot & Tab & Arg & Value).
pose proof(modify_state_commit_journal_key en u key (proj1 Map) Key Visit)as K0.
change(has_word u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns modified_account_spec dst key val value
Mu _ _ _ Ju (proj1 Bounds) L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL & LB & BA & AT & AF).
refine(proj1(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base _ BL ltac:(lia) ltac:(lia) ltac:(lia)(proj1 Ju)(proj2 Ju) C Eval)).
destruct Lu as(_ & (Sc & _) & _).
destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }

pose proof(proj2(Final(mapped_preserved _ _ _ _ Run Map)))as(Lt & Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret
D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data (proj1(proj2 Lt))).
Qed.
End Storage.
End Qz3646.

Module Qz3647.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2c1 Qzd Qzb Qz96 Qz1d1 Qzc58 Qz1e Qzb0 Qz2ef Qza8 Qza0 Qz1dd Qz1d0 Qz822 Qz1e3 Qz1a0 Qzdfe Qz1e2 Qzc7 Qz255 Qz9b.
Import Qzf.
Import Qz1194.
Import Parameters.
Open Scope N_scope.


Local Abbreviation nonce_body:=(function_body guestFn_increment_nonce).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example nonce_shape:
nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.

Local Example nonce_callee_bindings:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:
has_word s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn [eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base [Word(x+y)%w](memaddrs s)(memory s) with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base [Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Below].
apply(misses_words_sound a base [Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:
has_word s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn [eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base [Word(x+y)%w](memaddrs s)(memory s) with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base [Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Ne].
apply(misses_words_sound a base [Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.

Import Qz258 Qz2e9 Qz8e.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key (preserves_key key 5) nonce_copy)
[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_increment_nonce_entry {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u v,state_frame v=state_frame u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->state_frame en=state_frame s ->(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,heap_ptr_at pre hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->
(forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite nonce_shape in Run.
destruct(returning_binding_state _ _ _ _ _ nonce_body s s t ret ltac:(rewrite <-nonce_shape;apply reached_root)Run)
as(vs & body & ls & rt & value & loaded & finish & Args & Lookup & ReadAt & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Arg:forall key,has_word s(strlit "addr")key ->has_word(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in LocalKey;rewrite LocalKey in Args;injection Args as <-.
destruct(Qz2e9.unary_entry_value _ _ _ _ _ _ _ _ (proj1 nonce_callee_bindings) Lookup)as(w & E & Name & _).
injection E as <-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl
(Read _ _ _ ReadAt eq_refl Arg (Same s (set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp & Heap & Align & Cap).
destruct(returning_sequence nonce_copy (Seq nonce_store nonce_finish) before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied (strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)
Heap Align Cap Copy)as(Ptr & Fit & _ & Frame & HighCopy).
destruct(returning_sequence nonce_store nonce_finish copied finish ret eq_refl Suffix)
as(updated & Store & Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Store))as AtFinish.
destruct(returning_sequence nonce_commit (panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)
as(saved & CommitRun & End).
apply return_zero_state in End;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)
as(pc & ls' & rt' & v & last & Entry & Body & Exit & Bind).
pose proof Entry as(vs' & Args' & Lookup' & Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,has_word s(strlit "addr")key ->
has_word(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:has_word updated(strlit "addr")key).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I),
(framed_sound (strlit "addr") nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:has_word updated(strlit "a")hp).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn [nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names & Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_ & Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n heap_limit=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_ & Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & B & _).
assert(Updated:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold heap_ptr_at;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(full_globals_sound key _ (preserves_key_sound key 5) nonce_copy (Check key In)
before copied None (path_code _ _ (proj1 Map) _ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(state_frame saved=state_frame last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg
(Same updated (set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys High))Body).
Qed.

Theorem receipt_increment_nonce_high {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u v,state_frame v=state_frame u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,heap_ptr_at pre hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->
(forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
exact(receipt_increment_nonce_entry s t ret R Post Map Initial Same ReturnFrame
(fun en last v At _=>Read en last v At)Position Transfer Edit Run).
Qed.
End Qz3647.

Module Qz3648.
Import Qz362d Qz3610 Qz3622 Qz281.
Import Qz362c Qz2cbe Qz2cbf Qz1ef6.
Import Qzdfe Qz3647.
Import Qz3629.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz483 Qzaf Qz2ca Qz4db Qz867 Qz4a1 Qz49f Qz49e Qzb0 Qz1d0 Qz1e Qz785 Qzf20 Qz18d5 Qz15af Qz819 Qz18ce Qz1773 Qz18cb Qz9b Qz1a0 Qzc42 Qzc45 Qz96 Qzb Qz255 Qz2ef Qz26 Qzf Qzd Qz864.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz79d Qz18eb Qz505 Qza1 Qza0 Qz18d7 Qz30f Qza14 Qz258 Qz257 ProtectedGlobal Qz18fb Qz969 Qz30c Qz95a Qz17d4 Qz1e2.
Import Qz9cc Qz487 Qz987 Qz18dc.

Import Qz18fd Qz18fc Qz35a9 Qz2c9c Qz35a8 Qz35a0 Qz15 Qz136 Qz12c Qz96 Qze0d Qz12dc Qz1e3.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz362b Qz1dac Qz1e60 Qz1daa Qz1dc1 Qz1e5f.
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).


Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_nonce (s t:S) ret:
mapped s ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
frame_record ev ->owns fence(w2n first-w2n fence) ->
evaluate(function_body guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->
P s ->
(forall f, f=guestFn_get_account \/f=guestFn_modify_state_commit ->
forall en last v,reached(function_body guestFn_increment_nonce)s(function_body f)en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->P en ->
evaluate(function_body f,en)=(Some(panSem.Return v),last) ->P last /\(Track en ->Track last)) ->P t /\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm (Init0 & Rows0);split;[|exact(loop_rows_same ss tt tx Rows0 (f_equal fst E)(f_equal snd E) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }

set(R:=fun u:S=>mapped u ->P u /\(Track s ->Track u)).
assert(Lift:forall u v,state_frame v=state_frame u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu & Ju);split.
2:{ intros First;destruct(Ju First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v (proj1(proj1(proj1(proj2(proj1 Pu))))) Region
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(receipt_increment_nonce_high s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(mapped_preserved _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _ (or_introl eq_refl) en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_ & _ & (h & a0 & b0 & H & Al & Cap & _) & _) & _) & _).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0) & J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns (proj1 Gr) Region
Ptr Top (proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)
Dom B (fun a Bound _=>Keep a Bound) L0 (Nm _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\index_message_separation y msg).
{ exact(registered_scan_handler_field sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm0 & Mf & End & _).
pose proof(warm_heap_unique sub h0 h H0 Ptr)as Eq0;subst h0.
exact(tx_rows_ready_low sub y tx h top Rows0 Ptr Top (proj1 Grow) Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B (fun c Fit=>Keep c ltac:(lia))).
* exact(authorization_tables_frame sub y written second h top Pair Ptr Top Align Grow Dom B (fun c _ Fit=>Keep c ltac:(lia)) ltac:(lia)).
* pose proof(authorization_tables_floor sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+ split.
* refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub y bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo & Up & _);change(w2n ev+280<=2965299200)in Up.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _ (or_intror eq_refl) en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End Qz3648.

Module Qz3649.
Import Qz316d Qz35d6 Qz1723 Qz1210 Qz819 Qz89e Qzf0f.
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
Import Qzd7f Qz12c Qz1ef8 Qz1741 Qz96 Qzd6c Qzdec Qz281 Qz2e71 Qz160e Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e Qz18b3.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz30fc Qzdfe Qzf20 Qz1a8a Qz1ef6.

Import Qz17c6 Qz1a6d Qzc45 Qz1bd Qzd7b Qz360e Qz360f Qz18c4.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_lookup (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->
lookup_kept e site bs tx msg owns ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->untouched_storage e tx fence ->
fee_links tx log site /\untouched_storage site tx fence.
Proof.
intros Group H Last Grow Bs Ts D B Low Read Below Key (Links & OldJournal) St.
pose proof Group as(h & old & fresh & warm & Layout).
pose proof Layout as(Ptr & _ & _ & BT & TF & FM & MF & FH & B0 & T0 & Block & Tr & Warm & Gr & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
pose proof(Read hp old fresh warm H Block Tr Warm Gr)as Rows.
split.
2:{ refine(untouched_by_frame e site tx fence St _ D (eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold gas_cell;apply Low;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(payment_cold_growth e site bs tx msg fence first hp top old fresh warm owns
Layout _ Last Grow (eq_trans Bs B0) (eq_trans Ts T0) D B Links).
intros a A;apply Rows.
destruct A as[X|[X|[X|(r & b & len & I & Seg & Cell)]]];[now left|now right;left|now right;right;left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|now split].
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(row_binding_member e tx _ _ spec Tr Tin)as(xs & q & ys & Eq & (Dom & Field) & _).
assert(Slot:leaf_table_slot e tx(record_offset spec)(table_address r))by(split;[exact Dom|now rewrite Off]).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(reusable_address_unique e hp hp q r Rq (proj1 T)).
rewrite(proj2 Slot)in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg In)).
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz3649.

Module Qz364a.
Import Qz3649 Qz362d Qz258 Qz281 Qzd6c Qz257.
Import Qz362c Qz2cbe Qz2cbf Qz1ef6.
Import Qzb.
Import Qz362a.
Import Qz12c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf43 Qz489 Qz785 Qza1 Qz2ef Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3.
Open Scope N_scope.

Import Qz18d7 Qz78f Qz505 Qza2 Qzf Qzd Qza14 Qz487 Qz483 Qz12dc Qze0d Qz1e2.
Local Opaque evaluate guest_table guestAst.


Import Qz85c Qz1de3.

Import SourceSemantics Parameters.
Import Qz1dac Qz1de4 Qz1de5 Qz1de2 Qz1773 Qz18ce Qz18cb Qz186a Qz1dab Qz847 Qz96 Qz1a0 Qz9b Qze0d.

Import Qz1974 Qz1029 Qz1e5f Qz1daa.

Import Qz1e60 Qz35a9 Qz35a8 Qz35a0 Qz136 Qz4f8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3629 Qz1e00 Qz2cae Qz2c93 Qz1e01 Qz1038.

Import Qz3626 Qz35d6 Qz2cbd Qzf8b Qz989 Qz257 Qz1cd1 Qz125c Qzf20 Qz1773 Qzc45 Qz18d2.
Theorem cache_authorization_setter (start head u t:S) ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns
q args body rt o initial key0 (watch:word 64->Prop) child addresses:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start authorizations_loop head ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->written<>second ->
lreach authorizations_loop head q u ->calls_here q(strlit "htab_set")args ->
Qz1d0.entry_call u(strlit "htab_set")args body ls rt ->
let entry:=set_locals ls(dec_clock u) in
evaluate(body,entry)=(o,t) ->finish_or_error o ->
heap_ptr_at head initial ->w2n initial<=w2n heap_limit ->
has_word u(strlit "authority")key0 ->w2n fence<=w2n written ->
(forall c,watch c ->w2n c+8<=w2n written \/w2n heap_limit<=w2n c) ->
frame_record child ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses (fun b len=>b=key0 /\len=24) in
live entry /\tx_rows_ready entry tx ->cache_below entry written ->
(live t /\tx_rows_ready t tx) /\cache_below t written /\
(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Fields) & Rows0) Below.
pose proof(auth_setter_keeps_rows head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(authorization_setter_read_frame_x head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt & (Sct & Ixt) & Tbt & Kept & Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(lreach_reached _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qz125c.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=function_body guestFn_htab_set)in Id;subst body.
destruct(setter_completed_return _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(setter_layout_globals _ t hp ret Me H Al Cap E)as(Gk & (stop & Ht & At & Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm & _ & Bm & _).
pose proof(authorization_tables_floor entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_ & _ & _ & _ & _ & _ & _ & Bs & Tx & _).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)
ltac:(lia) ltac:(lia) (fun a K=>Kept a(or_introl K)) Read Below (proj1 Sc) Cold Cache)as(Bt & Ct & Pt).
split.
2:{ split;[exact Bt|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns (proj1 Sc) H Ht (proj1 Span)
BG TG Dm Bm ltac:(intros;apply Kept;left;lia) Read L _ Fee St).
exact(full_globals_sound journal_key _ (preserves_key_sound journal_key 10)(function_body guestFn_htab_set)
ltac:(vm_compute;reflexivity) entry t _ (proj1 Me) E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(transfer_fields_lookup entry t bs tx msg fence first addresses hp stop child owns (proj1 Sc) H Ht (proj1 Span)
Dm Bm TG ltac:(intros;apply Kept;left;lia) Read _ Fields).
unfold gas_cell;apply Kept;right.
destruct Fr as(Lo & Hi & _);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz364a.

Module Qz364b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18fe Qz18bb Qzf20 Qz1901 Qz1903 Qz18c3 Qz81c Qzd80 Qzd7d Qzd77 Qz2ef Qz1e Qz987 Qz988 Qzd24 Qzc45 Qz848 Qz84d Qz89e Qz1d0 Qz1dd Qz1e3 Qz30f Qz96 Qzb Qzf Qzd Qz1a0 Qz819 Qz1bd Qza1 Qz95a Qz1e2 Qz49f Qz12dc.
Import Qz18df Qz18dc Qz7f2 Qz310 Qz248 Qz850.
Import Qz1904 Qz2ca4 Qz18eb.
Import Qz785.
Import Qz78f.
Open Scope N_scope.

Import Qz2ca5 Qz1475 Qz795 Qz1265 Qz125c Qz362d Qz2c93 Qz79a.
Local Opaque evaluate guest_table guestAst.
Local Definition check_tail:=match function_body guestFn_validate_authorization_checks with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Definition code_family:=Eval vm_compute in grow_preparation 14 [strlit "get_code";strlit "is_valid_delegation"].
Local Definition code_member f:=existsb(fun k=>bool_decide(k=f))code_family.
Local Example tail_only_code:
forallb(excluded_entry foreign_code_set code_member)(functions guestAst)=true /\
excludes_site foreign_code_set code_member check_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma getter_mark_key {F} root(s u:state 64 F) field key:
extended_read_root root ->code s=guest_table ->has_word s(strlit "addr")key ->
reached root s(dispatch_set_call field)u ->has_word u(strlit "addr")key.
Proof.
intros Source C Addr Visit.
pose proof(excluded_reach _ _ (proj1 deploy_reads_only) root s _ _ C
ltac:(destruct Source as[->|[->|[->| ->]]];first [exact(proj2 deploy_reads_only)|vm_compute;reflexivity]) Visit)as Allowed.
refine(read_key_at_site root s key C ltac:(destruct Source as[->|[->|[->| ->]]];first [exact deploy_read_path|vm_compute;reflexivity]) Addr _ u Visit _).
destruct field;first [reflexivity|discriminate Allowed].
Qed.

Local Lemma reached_first_step {F} root(start:state 64 F) q u:reached root start q u ->
(q=root /\u=start) \/exists p1 s1,child_run root start p1 s1 /\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1 & s1 & S1 & R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|eapply reached_child;eassumption].
Qed.
Lemma validation_mark_key {F}(s u:state 64 F) field key:
code s=guest_table ->has_word s(strlit "authority")key ->field<>transaction_code ->
reached(function_body guestFn_validate_authorization_checks)s(dispatch_set_call field)u ->
has_word u(strlit "addr")key.
Proof.
intros C Auth Ne Visit.
change(reached(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]check_tail)s(dispatch_set_call field)u)in Visit.
destruct(reached_first_step _ _ _ _ Visit)as[[Bad _]|(p & x & Step & Rest)];[discriminate Bad|].
pose proof(path_code _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))as Cx.
inversion Step;subst;clear Step.
- assert(Lk:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
match goal with H:Qz1d0.entry_call s _ _ _ _ _|-_=>
destruct(checked_scalar_call_argument s _ _ _ _ _ _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C H Lk eq_refl eq_refl)
as(a & -> & V & K)end.
cbn[eval lookup_kvar]in V;unfold has_word in Auth;rewrite Auth in V;injection V as <-.
exact(getter_mark_key _ _ _ field key (or_intror(or_introl eq_refl)) Cx K Rest).
- pose proof(excluded_reach _ _ (proj1 tail_only_code) _ _ _ _ Cx (proj2 tail_only_code) Rest)as E.
destruct field;first [discriminate E|contradiction].
Qed.

Definition loop_key_name f:=if decide(f=strlit "validate_authorization_checks")then strlit "authority" else strlit "addr".

Theorem authorization_mark_key {F}(s u:state 64 F)f field:
writer_nowarm f=true ->List.In f loop_readers ->code s=guest_table ->
reached(bodyof f)s(dispatch_set_call field)u ->field<>transaction_code ->
f<>strlit "get_code" /\forall key,has_word s(loop_key_name f)key ->has_word u(strlit "addr")key.
Proof.
intros W Read C Visit Ne.
unfold loop_readers in Read;cbn[map List.In]in Read.
destruct Read as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- discriminate W.
- split;[discriminate|intros key A;exact(validation_mark_key s u field key C A Ne Visit)].
- split;[discriminate|intros key A;exact(getter_mark_key (function_body guestFn_account_exists)s u field key
(or_intror(or_intror(or_intror eq_refl))) C A Visit)].
- split;[discriminate|intros key A;exact(getter_mark_key (function_body guestFn_get_pre_state_account)s u field key
(or_intror(or_intror(or_introl eq_refl))) C A Visit)].
- pose proof(excluded_reach _ _ (proj1 code_set_sites_checked) _ _ _ _ C (proj2 code_set_sites_checked) Visit)as E.
destruct field;first [discriminate E|contradiction].
Qed.


Import Qz1a70.
End Qz364b.

Module Qz364c.
Import Qz1de3 Qz176f Qz1029 Qze0d Qz1974.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18fe Qz18bb Qzf20 Qz1901 Qz1903 Qz18c3 Qz81c Qzd80 Qzd7d Qzd77 Qz2ef Qz1e Qz987 Qz988 Qzd24 Qzc45 Qz848 Qz84d Qz89e Qz1d0 Qz1dd Qz1e3 Qz30f Qz96 Qzb Qzf Qzd Qz1a0 Qz819 Qz1bd Qza1 Qz95a Qz1e2 Qz49f Qz12dc.
Import Qz18df Qz18dc Qz7f2 Qz310 Qz248 Qz850.
Import Qz1904 Qz2ca4 Qz18eb.
Import Qz785.
Import Qz78f.
Open Scope N_scope.

Import Qz2ca5 Qz1475 Qz795 Qz1265 Qz125c Qz362d Qz2c93 Qz79a.
Local Opaque evaluate guest_table guestAst.

Import Qz364b Qz1265 Qz1038 Qz1e5c Qz2cb3 Qz18d2 Qz489.
Local Example loop_authority_arguments:
allcalls(strlit "account_exists")authorizations_loop=[[Var Local(strlit "authority")]] /\
allcalls(strlit "get_pre_state_account")authorizations_loop=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
End Qz364c.

Module Qz364d.
Import Qz362c Qz2cbe Qz2cc3.
Import Qz3628 Qz192c.
Import Qza12.
Import Qz26 Qz1e Qz489 Qze0d.
Import Qz9b Qz12dc Qz136.
Import Qzf Qza1 Qzd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45f Qz257 Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3 Qz2ef Qz1a0 Qz483 Qz1efe Qz432 Qz45e Qz256 Qz1e1e Qz1cae Qz85c Qz487 Qz3ba Qz125c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7a5 Qz7a6 Qz130d Qz9c3 Qz248 Qzd44 Qz362b Qz35a9 Qz359c Qz3595 Qz35a7 Qz2db8 Qz130e Qz1cd5 Qz1f5c Qz1e5c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz362e Qz1f00 Qz1f01 Qz1efa Qz1de8 Qz1b7c Qzf20 Qz1773 Qz19cf Qz1dac Qz1e5f Qz18e1 Qz96 Qz18d5 Qz15af Qz1e50 Qz819 Qz12c Qz1ef6 Qz19cd Qzc42 Qza0c Qz30e8 Qz1314 Qzd78.
Theorem cache_recovery_step input ctxt s0 k(head x t:S) site (child:word 64)args b ls rt o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz1d0.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->finish_or_error o ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in
live entry /\tx_rows_ready entry tx ->live t /\tx_rows_ready t tx.
Proof.
intros D start G Here Enter entry Run Fin Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(finish_resumes o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(authorization_layout_band_frame entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia) Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|exact DigA|lia]. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia| |exact Hi].
intros d Hd;pose proof(warm_heap_unique _ digits d Hp Hd)as ->;lia. }
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End Qz364d.

Module Qz364e.
Import Qz362c Qz2cbe Qz2cc3.
Import Qz3629 Qz2cc1.
Import Qz3628 Qz192c.
Import Qz364d Qz251b Qz1de9 Qz1cad Qz1cae Qz81c Qzf20.
Import Qza12.
Import Qz26 Qz1e Qz489 Qze0d.
Import Qz9b Qz12dc Qz136.
Import Qzf Qza1 Qzd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45f Qz257 Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3 Qz2ef Qz1a0 Qz483 Qz1efe Qz432 Qz45e Qz256 Qz1e1e Qz1cae Qz85c Qz487 Qz3ba Qz125c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7a5 Qz7a6 Qz130d Qz9c3 Qz248 Qzd44 Qz362b Qz35a9 Qz359c Qz3595 Qz35a7 Qz2db8 Qz130e Qz1cd5 Qz1f5c Qz1e5c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz362e Qz1f00 Qz1f01 Qz1efa Qz1de8 Qz1b7c Qzf20 Qz1773 Qz19cf Qz1dac Qz1e5f Qz18e1 Qz96 Qz18d5 Qz15af Qz1e50 Qz819 Qz12c Qz1ef6 Qz19cd Qzc42 Qza0c Qz30e8 Qz1314 Qzd78.
Theorem cache_authority_seed input ctxt s0 k(head x t:S) site (child:word 64)args b ls rt rv
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz1d0.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),t) ->rv<>ValWord(n2w 0) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in
live entry /\tx_rows_ready entry tx ->exists key,heap_ptr_at entry key /\rv=ValWord key /\reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child owns (fun p len=>p=key /\len=24) t /\
tx_rows_ready t tx /\runtime_tables_owning t bs tx msg fence first(with_authority owns key) /\
owned_query 20 (with_authority owns key) key.
Proof.
intros D start G Here Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Seed.
pose proof(cache_recovery_step input ctxt s0 k head x t site child args b ls rt _ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run I Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw Seed)as (Final & RowsT).
destruct Seed as[Seed Rows0].
pose proof Seed as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & oldb & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt _ hp D G Here Enter Run I H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp (Some(panSem.Return rv))(proj1 Me)BaseE H SrcHp Al Cap Run (finish_resumes (Some(panSem.Return rv)) I))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t _ (proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }

destruct(successful_authority_at_entry_heap entry t hp rv Me H Al Cap Run Nz)as(Erv & Hz & B1 & B2).
pose proof(warm_heap_unique _ top(heap_next hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(successful_authority_region start entry t rv M(declaration_base _ _ _ D)Re Run Nz)as(gate & key2 & _ & Ek & _ & _ & _ & _ & _ & Words).
rewrite Erv in Ek;injection Ek as <-.
assert(Ex:authorization_regions_at written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp).
{ apply(authorization_layout_with_query written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp Lay).
intros h row Ph Ready _ b0 len Seg.
rewrite(warm_heap_unique entry h hp Ph H)in Ready.
destruct(instance_span entry hp row b0 len Ready Seg)as(_ & Le);unfold segment_apart;right;exact Le. }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Ex Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & _).
exists hp;split;[exact H|split;[exact Erv|split;[exact(conj(conj Lt(proj2(proj1 Final)))(proj2 Final))|split;[exact RowsT|split]]]].
- exact(runtime_tables_with_key entry t bs tx msg fence first hp _ owns RT Pre H Hz At B1 B2
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi)).
- split;[pose proof(w2n_lt top);lia|].
intros a A;exists hp,24;split;[right;auto|exact(Words a A)].
Qed.
End Qz364e.

Module Qz364f.
Import Qz362d Qz362f Qz3616 Qz3622 Qze0e Qza01 Qz89e Qz848.
Import Qz362c Qz2cbe Qz2cc3.
Import Qz3628 Qz192c.
Import Qz3629 Qz18d2.
Import Qzd7d Qzb Qz30f.
Import Qz364d Qz251b Qz1de9 Qz1cad Qz1cae Qz81c Qzf20.
Import Qza12.
Import Qz26 Qz1e Qz489 Qze0d.
Import Qz9b Qz12dc Qz136.
Import Qzf Qza1 Qzd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45f Qz257 Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3 Qz2ef Qz1a0 Qz483 Qz1efe Qz432 Qz45e Qz256 Qz1e1e Qz1cae Qz85c Qz487 Qz3ba Qz125c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7a5 Qz7a6 Qz130d Qz9c3 Qz248 Qzd44 Qz362b Qz35a9 Qz359c Qz3595 Qz35a7 Qz2db8 Qz130e Qz1cd5 Qz1f5c Qz1e5c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz362e Qz1f00 Qz1f01 Qz1efa Qz1de8 Qz1b7c Qzf20 Qz1773 Qz19cf Qz1dac Qz1e5f Qz18e1 Qz96 Qz18d5 Qz15af Qz1e50 Qz819 Qz12c Qz1ef6 Qz19cd Qzc42 Qza0c Qz30e8 Qz1314 Qzd78.

Import Qz1e01 Qz364e Qz176f Qz1efb Qz2c1 Qz17de Qz1265 Qz3632 Qzd80 Qzd77 Qz18dc Qz988 Qz987.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start capture_authority x ->
Qz1d0.entry_call x(strlit "recover_authority")[auth_arg]b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in

(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
w2n written+88<=w2n second ->gas_cell head msg 152=Word tab ->gas_cell head tab 72=Word(n2w 0) ->
gas_cell head child 168=Word tab ->
let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
Qz1d0.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->
let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->finish_or_error o ->
live x /\tx_rows_ready x tx ->exists key,rv=ValWord key /\
reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first (with_authority owns key) written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child owns (fun p len=>p=key /\len=24) t /\tx_rows_ready t tx /\owned_query 20 (with_authority owns key) key /\
(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin (Old & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:calls_here capture_authority(strlit "recover_authority")[auth_arg])by(destruct selection_ast as(_ & _ & ->& _);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->memory_globals y=memory_globals s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z capture_authority child [auth_arg] b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab
D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw (conj (Same x entry Mx eq_refl eq_refl eq_refl Old) Rows0))
as(key & Ptr & Erv & Recovered & RowsZ & RT & Q).
set(watch:=(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a)).
set(Ex:=fun (p:word 64)(len:N)=>p=key /\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call (mapped_preserved _ _ _ _ Run Mx) eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(mapped_preserved _ _ _ _ Run Mx).
destruct(checked_scalar_call_argument u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc) En warm_address_lookup eq_refl eq_refl)
as(arg & -> & A & K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as <-.
destruct(warm_finish_returns call t o(proj1 Mc)Eval Fin)as(ret & ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>returning_sequence _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid & SetRun & EndRun).
destruct(dispatch_set_exit warm_addresses call mid None (proj1 Mc) SetRun I)as(pb & ll & rr & v & fin & Callee & Body & ->).
destruct(account_setter_entry call warm_addresses pb ll rr (proj1 Mc) Callee)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
change(has_word call(strlit "addr")actual)in Actual;fold call in K;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call child 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1 Seed)))) by(right;left;left;reflexivity);exact TabHead. }
change(gas_cell call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:runtime_tables_owning sub bs tx msg fence first(with_authority owns key)).
{ pose proof RT as(hz & _ & _ & _ & Hz & Az & Lz & _).
destruct(runtime_group_snapshot z bs tx msg fence first hz _ RT Hz)as(os & fs & wm & _ & _ & _ & _ & Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=with_authority owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R
(Transport call sub Mc eq_refl eq_refl eq_refl Seed) Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex
sub fin key (n2w 1) v R Mc Fr (fun b0 len H=>Inc b0 len(Sub b0 len H)) Pl Bt Link Free Full Q Dst Key Val Body (conj Init RowsZ))as (Final & RowsF).
pose proof(mapped_preserved _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm & _ & Bm & _).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex
(Inc _ _ Own) Order Fr fin t Mf (read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl (set_locals(locals call)fin) t _ (proj1 Mf)EndRun) Dm Bm Final). }
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl (set_locals(locals call)fin) t _ (proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(loop_rows_same fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback bs tx log fence entry).
{ destruct Track as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry (proj1(proj1(proj1(proj2 Old)))) Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z capture_authority [auth_arg] b ls rt (Some(panSem.Return rv)) bs pl tx log msg fence first written second owns
D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region) Dig Sp Pl Group
(proj1(proj2(proj2(proj1 LiveE)))) InitJ)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT (Inc _ _ Own) eq_refl eq_refl eq_refl Fee St)as(Fs & Ss).
assert(MsgSlot:gas_cell sub msg 152=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1 Init)))) by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None (Build_record_table 152 20 24 4) tab key (n2w 1) v
Full ltac:(now left) I MsgSlot Mc Dst Key Val Body
ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own) I
ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)
ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)
Fs Ss)as(Ff & Sf).
exact(same_journal bs msg tx log fence first R L fin t (proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own) Read Dm Bm Ff Sf).
Qed.
End Qz364f.

Module Qz3650.
Import Qz361a Qz3610 Qz30fc Qz360e Qzd6c Qz281 Qzd22.
Import Qz362c Qz2cbe Qz2cbf Qz2cc3 Qz2ce9.
Import Qz2cc1.
Import Qz3628 Qz192c.
Import Qz3629.
Import Qz1e5c Qz1e50.
Import Qz258 Qz45f Qz26 Qz1f00.
Import Qz34c Qza1 Qz869 Qz788.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Qzf.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d96 Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz190e Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qzd78 Qz18c8 Qz1906 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz18eb Qz18d7 Qz785 Qz489.
Import Qz1905 Qz190a Qz18c6 Qza12 Qza0c.
Local Opaque evaluate guest_table guestAst.

Import Qz2d98 Qz190a Qz1e91 Qz2d99.

Import Qz35a9 Qz35a7 Qz359c Qz1ac5 Qz18e6 Qze13 Qz79a Qz1dbd Qz870 Qz9f5 Qz3ba Qz136 Qz9b Qz2db8 Qz1905 Qz1847.
Import Qz362e Qz1f00 Qz1f01 Qz1efa Qz1de8 Qz1b7c Qzf20 Qz1773 Qz19cf Qz96 Qz18d5 Qz15af Qz1e50 Qz819 Qz12c Qz1ef6 Qz19cd Qzc42 Qza0c Qz30e8 Qz1314 Qzd78.

Import Qz362b Qz13d0 Qz18e1 Qz1de3 Qz1dac Qz1e5f Qz362d.
Local Example tail_names_checked:
List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_witness input ctxt s0 k lower (head after depth entry t:S) (child:word 64) r
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz15.entry_call start process_child_tail after ->opened_child_layout after child ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
reached depth_prepare depth after_block_read entry ->
evaluate(after_block_read,entry)=(r,t) ->launch_flow r ->lower<=clock t ->
owns(n2w 88)(w2n bs+80-88) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
live entry /\tx_rows_ready entry tx ->(live t /\tx_rows_ready t tx) /\
(owns (block_key_address bs) 64 ->w2n bs+80<=w2n(block_key_address bs) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fee_links tx log entry ->untouched_storage entry tx fence ->
fee_links tx log t /\untouched_storage t tx fence).
Proof.
intros D start U Pa Origin Root (Fr & _ & rec0 & Cur & Ahead) At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(witness_flow_return entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & NibEarly).
assert(Order:input_nibble_order start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry w D Origin
(reached_trans _ _ _ _ _ _ At Rel) Order)as(nib & Bound & Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry pl D Origin
(reached_trans _ _ _ _ _ _ At Rel) Npl)as(nib1 & Name1 & GapPl).
rewrite Bound in Name1;injection Name1 as <-.
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & a & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(account_witness_registered_owned input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns
Pre D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Ht & Atop & Sp2 & _).
destruct(returning_marked_heap_floor after_block_read entry t (w2n hp) v Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Ht;rewrite Ht in Hn;injection Hn as <-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(full_globals_sound key _(preserves_key_sound key 14)after_block_read Check entry t _ Code Run). }
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (after_block_read,entry) Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(witness_word_kept entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qz257.entry_ok journal_key ws_member)(functions guestAst)=true /\
keeps_key journal_key ws_member after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns (block_key_address bs) (w2n pl)
ltac:(lia) BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm (fun a Lw Hi _=>Band a Lw Hi) LogTx
(run_keeps_key _ _ (proj1 Check)(after_block_read,entry) Code (proj2 Check) _ _ Run) Fee St);
apply Names;cbn;tauto. }
destruct(reached_depth_record_order _ depth (proj1 M) To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(depth_witness_order depth entry _ (path_code _ _ (proj1 M) _ _ To)Order0 Rel)as(fp & sp & Fp & Spp & Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(reached_witness_high_cell input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia) H Cap Spp ltac:(lia) U Pa Cut Bound ltac:(lia) Run). }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht Atop(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) ltac:(lia) BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia) Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry a D Origin
(reached_trans _ _ _ _ _ _ At Rel) NibA)as(na & Na & GapA).
rewrite Bound in Na;injection Na as <-;apply Keep;lia. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(SameJ:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End Qz3650.

Module Qz3651.
Import Qz30fc Qz360e Qz3610 Qz3622 Qzd6c Qz281 Qza01.
Import Qz361a.
Import Qz362c Qz2cbe Qz2cbf Qz2cc3 Qz2ce9.
Import Qz2cdc.
Import Qz3628 Qz192c.
Import Qz3629.
Import Qz257.
Import Qz30f.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz89e Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz136 Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35b3 Qz362b Qz362d Qz2ca0 Qz1dac Qz1e5f Qz1ef6 Qz19cd Qz1dc1 Qz1e50 Qz1daa Qz85c Qz1e5c.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex u /\tx_rows_ready u tx).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Theorem authorization_key_write (s t:S):
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(block_key_address bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around (((Lay & (Sc & Ix) & Tb & Wt) & Seed) & Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.

pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(block_key_address bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
assert(Hi:w2n(block_key_address bs)+64<=w2n tx)by lia.
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k _;rewrite Gl;reflexivity).
destruct(authorization_layout_hole_frame_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(block_key_address bs)
Lay Ix Me H Ht Al(conj(N.le_refl _)Cap)
(fun old fresh warm _ _ _ G a C=>lookup_cells_avoid_hole s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt & Ixt).
split;[|exact(tx_rows_ready_hole_below s t bs tx msg fence first owns (block_key_address bs) 64 hp hp RT OwnKb Hi ltac:(lia) Rows0 H Ht (N.le_refl _) Dm Bm (fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(authorization_tables_frame s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(authorization_tables_floor s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a;right;destruct Fr as(Low & High & _);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_set_sites lower (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall tab xs u p loc sh o t,reached body call (dispatch_set_call tab) u ->
calls_here (dispatch_set_call tab) (strlit "htab_set") xs ->
Qz1d0.entry_call u (strlit "htab_set") xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Theorem loop_key_sites lower (origin:S) body call:
mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(block_key_address bs)) ->
reached deleg_body origin body call ->mapped call ->
frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(block_key_address bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
loop_set_sites lower body call ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab (Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & dst & ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (proj1 M0) (eq_refl:keeps_key sk_key after_init_name deleg_body=true)
(reached_trans _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args p ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range en z (block_key_address bs) v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:heap_ptr_at z h)by(unfold heap_ptr_at;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns (block_key_address bs) 0 (N.le_0_l _) BsKey KeyLog
_ _ (proj1(proj1(proj1(proj2(proj1 Seed))))) Ptr Top (N.le_refl _) ltac:(now rewrite G) ltac:(now rewrite G)
Dom B _ Before ltac:(now rewrite G) Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply message_prefix_region.
- intros;apply W;lia.
Qed.
End Storage.
End Qz3651.

Module Qz3652.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz483 Qz18d6 Qz1e3d Qz791 Qzde1 Qz85b Qz793 Qz30f Qz12dc Qz37d Qz255 Qz1e39 Qz1e3c Qzed2 Qz4f8 Qz36b Qz45f Qz196e Qz18ce Qz1773 Qz18cb Qze16 Qzd81 Qz176e Qz18bb Qz18c0 Qzf20 Qz1e32 Qz1e34 Qz18d5 Qzd80 Qzd77 Qz1839 Qz15af Qz819 Qz9f5 Qz9f4 Qze9e Qzdfe Qz1a0 Qz12c Qz96 Qz9b Qze92 Qzed1 Qz3bb Qze91 Qzda3 Qz312 Qz1d1 Qz3ba Qz1e3 Qza0 Qza1 Qza14 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz2ef Qz2c4 Qz34c Qzb Qz26 Qz7ca Qze0d Qz209 Qz1e33 ProtectedGlobal Qz258.
Import Qz18dd Qz18de Qz1e42 Qzde7.
Import Qz1e3b.
Import Qz1e41 Qz1e44 Qz987 Qz18dc Qz18ea Qz1847 Qz45e Qz1518 Qz9cc Qz1e45 Qza01 Qz18fd Qzd9f Qz1e46 Qzeb4 Qz1e47 Qz18e1 Qz876 Qz1e2 Qz79a Qz79d Qz79c Qz7a2 Qz7a3.
Import Qz1e48 Qz1e50 Qz1e5b Qz1dbd Qz1e51 Qz1e53 Qz1e4e Qzec5 Qz864 Qz489 Qz1e4b Qz1e4a Qz1e49 Qz1e4d Qz1e54 Qz7a1 Qz18df Qzd7d.
Import Qz136 Qz1de3 Qz1dab Qz1dc4 Qz1dc1 Qz85c Qz847 Qz186a Qze8f Qz487 Qz190.
Import Qz1e5c Qz1e60 Qz1dac Qz1de4.
Import Qz85e Qz256 Qz257.
Import Qz1e5f.
Import Qz2cc1 Qz2cc2.
Import Qz18c4.
Import Qz2cbe Qz2cbf Qz2cc3 Qz2cc7 Qz2cd1 Qz2cd2.
Open Scope N_scope.

(* AuthorizationFeeInvocation with the authorization layout extra region generalized to Ex. *)
Lemma authorization_fee_apart_rd frame msg tab pl bo a i:
frame_record frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->
wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->
List.In i [64;72;184;192] ->a<>(frame+n2w i)%w.
Proof.
intros (Lo & Hi & Al) Pl Bo Msg Tab At I EQ;apply(f_equal w2n)in EQ.
change(w2n frame+280<=2965299200)in Hi.
assert(Small:i<=192 /\i<>168)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];split;lia).
rewrite(frame_slot_offset frame i)in EQ by(change(dimword 64)with 18446744073709551616;lia).
destruct At as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
1:destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in EQ by(unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia.
1:destruct Inside;lia.
all:subst a;rewrite frame_slot_offset in EQ by(unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem authorization_fee_invocation_rd {F}{Ex:word 64->N->Prop}(x head t:state 64 F) f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab:
let bytes:=w2n packet_end-w2n packet in
let layout:=fun s=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex in
let call:=set_locals ls(dec_clock x)in
let live:=fun u=> (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg) /\
authorization_tables u written second /\forall a,wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->memory u a=memory head a in
mapped x ->active_child x frame ->frame_record frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->fee_entry f=true ->Qz1d0.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->layout call /\live call ->layout t /\live t.
Proof.
intros bytes layout call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run (Layout & Gr & Pair & Words).
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _).
pose proof(dispatch_fee_names x t _ _ _ _ _ _ (proj1 M) Fee Enter Run)as G.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i [64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(run_memory_cell body call a (proj1 M)(separated_fee_writes x _ _ _ _ _ frame a (proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qz256.checked_callee _ _ _ _ _ _ (proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns call t hp hp _ Layout (proj2 Gr) M Ptr Top A (conj(N.le_refl _)Cap) _ D B Low).
intros k InK;exact(G k(or_intror InK)).
- exact(registered_scan_message_field call t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48
ltac:(lia) ltac:(lia) ltac:(lia) M (proj1 Gr)(proj2 Gr) Own Ptr Top A (conj(N.le_refl _)Cap)
(fun k InK=>G k(or_intror InK)) D B (fun a Bound _=>Low a Bound)).
- split;[exact(authorization_tables_frame call t written second hp hp Pair Ptr Top A (conj(N.le_refl _)Cap)D B (fun a _ H=>Low a H)Order)|].
intros a At;rewrite <- (Words a At);apply Word;intros i;exact(authorization_fee_apart_rd _ _ _ _ _ _ _ Fr Pl Bo Msg Tab At).
Qed.
End Qz3652.

Module Qz3653.
Import Qz361a Qz3610 Qz30fc Qz360e Qzd6c Qz281 Qzd22.
Import Qz362c Qz2cbe Qz2cbf Qz1ef6.
Import Qz3652.
Import Qz3628 Qz192c.
Import Qz3629.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz483 Qz18d6 Qz1e3d Qz791 Qzde1 Qz85b Qz793 Qz30f Qz12dc Qz37d Qz255 Qz1e39 Qz1e3c Qzed2 Qz4f8 Qz36b Qz45f Qz196e Qz18ce Qz1773 Qz18cb Qze16 Qzd81 Qz176e Qz18bb Qz18c0 Qzf20 Qz1e32 Qz1e34 Qz18d5 Qzd80 Qzd7d Qzd77 Qz1839 Qz15af Qz819 Qz9f5 Qz9f4 Qze9e Qzdfe Qz1a0 Qz12c Qz96 Qz9b Qze92 Qzed1 Qz3bb Qze8f Qze91 Qzda3 Qzd9f Qz312 Qz1d1 Qz3ba Qz1e3 Qza0 Qza1 Qza14 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz2ef Qz2c4 Qz34c Qzb Qz26 Qz7ca Qze0d Qz209 Qz1e33 ProtectedGlobal Qz257 Qz258.
Import Qz18dd Qz18de Qz1e42 Qzde7.
Import Qz1e3b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1e41 Qz1e44 Qz987 Qz18dc Qz18ea Qz1847 Qz45e Qz1518 Qz9cc Qz1e45 Qza01 Qz18fd Qzd9f Qz1e46 Qzeb4 Qz1e47 Qz18e1 Qz876 Qz1e2 Qz79a Qz79d Qz79c Qz7a2 Qz7a3.
Import Qz1e48 Qz1e50 Qz1e5b Qz1dbd Qz1e51 Qz1e53 Qz1e4e Qzec5 Qz864 Qz489 Qz1e4b Qz1e4a Qz1e49 Qz1e4d Qz1e54 Qz7a1 Qz18df Qzd7d.
Import Qz136 Qz1de3 Qz1dab Qz1dc4 Qz1dc1 Qz85c Qz847 Qz186a Qze8f Qz487 Qz190.

Import Qz1e5c Qz1e60 Qz1dac Qz1de4.

Import Qz85e Qz256 Qz257.

Import Qz362b Qz35a9 Qz35a0 Qz35a8 Qz2044 Qz505 Qzfe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qzfe.global_env F (arithmetic_reader 12)).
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



Lemma cache_loop_fee (x head t:S) f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses (Ex:word 64->N->Prop):
let call:=set_locals ls(dec_clock x)in
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a) frame addresses Ex in
mapped x ->active_child x frame ->frame_record frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->fee_entry f=true ->Qz1d0.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->live call /\tx_rows_ready call tx ->(live t /\tx_rows_ready t tx) /\
(w2n log+journal_bytes<=w2n tx ->fee_links tx log call ->untouched_storage call tx fence ->
fee_links tx log t /\untouched_storage t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run ((Inv & Gr & (Cold & Cache) & Fields) & Rows0).
destruct Inv as(Lay & Scan & Tabs & Watch).
assert(Old:forall a,wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->memory call a=memory head a).
{ intros a [L|R];apply Watch;[left;now left|now right]. }
pose proof(authorization_fee_invocation_rd x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab
M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run (conj Lay(conj Scan(conj Tabs Old))))as After.

pose proof Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r (proj1 M) Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _ & Tx & Fm & Mf & End & _).
pose proof(dispatch_fee_names x t _ _ _ _ _ _ (proj1 M) Fee Enter Run)as G.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i [64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(run_memory_cell body call a (proj1 M)(separated_fee_writes x _ _ _ _ _ frame a (proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qz256.checked_callee _ _ _ _ _ _ (proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns (proj1(proj1 Gr)) Own Ptr Top
(N.le_refl _) _ _ D B (fun a Fit _=>Low a Fit) LogTx _ Fee0 St);now rewrite Globals. }
split;[|exact(tx_rows_ready_low call t tx hp hp Rows0 Ptr Top (N.le_refl _) D B ltac:(lia) Low)].
split.
{ destruct After as(A0 & S0 & T0 & K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA & _)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0 & _ & _ & _ & H0 & _ & _ & B0 & B1 & B2 & B3 & B4 & _).
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top A (conj(N.le_refl _)Cap) ltac:(lia) ltac:(lia) ltac:(lia) _ _ D B _ Cold Cache).
+ now rewrite Globals.
+ intros;now rewrite Globals.
+ intros;now apply Low.
- refine(transfer_fields_message_write call t bs tx msg fence first addresses hp hp 48 frame owns (proj1(proj1 Gr)) Own
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) D B _ _ _ Fields).
+ now rewrite Globals.
+ intros;now apply Low.
+ apply Word;exact(message_outside_fee_words frame Fr).
Qed.
End Qz3653.

Module Qz3654.
Import Qz361e Qz3620 Qz1e5c Qz1de3 Qz1dab Qz1dc4 Qz1dc1 Qz85c Qz847 Qz186a Qz487 Qz190 Qza0.
Import Qz1847 Qz45e.
Import Qz361f Qz1839 Qzf20 Qz30c Qz7ca Qz18d5 Qz1e47.
Import Qz1e4b Qz7a1.
Import Qz1e50 Qze9e Qz1e48 Qz35bd Qze0d.
Import Qz18dd Qz1e54.
Import Qz35af Qz1e3b.
Import Qz1e45 Qz35b1 Qz987 Qz81c.
Import Qz35b2 Qz18dc.
Import Qz35b3 Qzd80 Qzd77 Qza01.
Import Qz35aa.
Import Qz35b4 Qzed0 Qz9f5 Qz876 Qz45f Qz1e33 Qz96.
Import Qz12dc.
Import Qz35b0 Qz79d Qz85b Qzde1 Qz37d Qz1e2 Qz257.
Import Qz30f.
Import Qz35a9 Qz18ce Qz1773 Qz18cb Qz791 Qz1d0 Qz489 Qz4f8 Qze8f.
Import Qzea3 Qz79a.
Import Qz35b5 Qz192c.
Import Qz35a7.
Import Qz359e.
Import Qz35a6 Qz190f.

Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition cache_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached Qz15.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last /\forall a,authorization_header_address frame msg tab a ->memory last a=memory head a.

Theorem dispatch_from_cache_loop (after:S) frame:
mapped start ->reached Qz15.entry_call start process_child_tail after ->
frame_record frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->message_warm_handle after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
cache_authorization_loop after frame ->
initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient (tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack Pl Bo Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active Live.
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) To)as Md.
pose proof(eq_trans(delegation_entry_memory depth x site args (proj1 Md)Visit Here) Eq)as Copy.
assert(Same:memory_globals call=memory_globals after)by exact Copy.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof(entry_reached depth_prepare depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ Md Visit)) Fn Look)as Shape;subst body.
assert(Rd:eval call authorization_msg=Some(ValWord msg)).
{ apply(frame_slot_read call frame 112 msg Active (scalar_frame_access call frame 112 Mc Rec ltac:(lia) eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:ordinary_recipient_cells call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold gas_cell in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=preparation_outcome raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[finish_or_error]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(authorization_loop_cut call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet)msg fence first owns
Mc (proj1 Live) Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Nonempty:~exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)).
{ unfold gas_cell in Non;rewrite(f_equal fst Eq:memory depth=memory after)in Non;exact Non. }
destruct(Loop call tab written second upper head last te ben auths count r Global Same (ex_intro _ depth(conj To(conj Eq Inside))) Active Target Slot Nonempty H Base Order St New DataHead Fg Site Run Good ltac:(lia) Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(Final & Words).
split.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns last y Rec Region
(mapped_preserved _ head _ _ Run (path_mapped _ _ _ _ Mc Site)) (f_equal (@globals _ _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End) _ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal (@memory _ _) End:memory y=memory last)).
- intros other _ Ot _ _ a Hit.
pose proof(proj1 Ot)as T;rewrite Handle in T;injection T as <-.
destruct Fg as(_ & _ & _ & _ & Before).
destruct(proj1(proj1(proj1 Live)))as(hp & os & fs & wm & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds _ _ Pack)as Bound.
rewrite(f_equal (@memory _ _) End:memory y=memory last),(Words a Hit).
apply Before;exact(authorization_words_outside frame msg tab written pl bo a Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (or_intror Hit)).
Qed.
End Tail.
End Qz3654.

Module Qz3655.
Import Qz310.
Import Qzd7d Qzb Qz30f.
Import Qz364d Qz251b Qz1de9 Qz1cad Qz1cae Qz81c Qzf20.
Import Qza12.
Import Qz26 Qz1e Qz489 Qze0d.
Import Qz9b Qz12dc Qz136.
Import Qzf Qza1 Qzd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45f Qz257 Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3 Qz2ef Qz1a0 Qz483 Qz1efe Qz432 Qz45e Qz256 Qz1e1e Qz1cae Qz85c Qz487 Qz3ba Qz125c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7a5 Qz7a6 Qz130d Qz9c3 Qz248 Qzd44 Qz362b Qz35a9 Qz359c Qz3595 Qz35a7 Qz2db8 Qz130e Qz1cd5 Qz1f5c Qz1e5c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz362e Qz1f00 Qz1f01 Qz1efa Qz1de8 Qz1b7c Qzf20 Qz1773 Qz19cf Qz1dac Qz1e5f Qz18e1 Qz96 Qz18d5 Qz15af Qz1e50 Qz819 Qz12c Qz1ef6 Qz19cd Qzc42 Qza0c Qz30e8 Qz1314 Qzd78.

Import Qz1e01 Qz364e Qz176f Qz1efb Qz2c1 Qz17de Qz1265 Qz3632 Qzd80 Qzd77 Qz18dc Qz988 Qz987.

Import Qz2c95 Qz1e06 Qz1029 Qz342 Qzfc9 Qz1e07.
Local Definition check_site(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "validate_authorization_checks")
|panLang.Call _ f _=>bool_decide(f=strlit "validate_authorization_checks")
|_=>false end.
Local Example check_parent:collect_sites(immediate_mark check_site)capture_authority=[Seq recovery_warm check_after_warm].
Proof. vm_compute;reflexivity. Qed.

Theorem validate_from_capture {F}(sc u:state 64 F) q args:
lreach capture_authority sc q u ->calls_here q(strlit "validate_authorization_checks")args ->
args=[auth_arg;Var Local(strlit "rec")] /\
exists p ls rt rv z b loc sh v t,
Qz1d0.entry_call sc(strlit "recover_authority")[auth_arg]p ls rt /\
evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) /\rv<>ValWord(n2w 0) /\
let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
lreach capture_authority sc recovery_warm w /\
Qz1d0.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh /\
evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) /\u=set_locals(locals w)t.
Proof.
intros Path Here.
assert(Mark:check_site q=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(ProofBatch0087.Qz1e06.singleton_parent check_site capture_authority sc q u _ eq_refl check_parent Path Mark)as(w & Prefix & Edge).
inversion Edge;subst;clear Edge;[discriminate Mark|].
destruct Here as[_ <-];split;[reflexivity|].
assert(At:lreach capture_authority sc recovery_warm w)by(eapply lrs;[exact Prefix|apply l_seql]).
destruct(capture_warm_origin sc w recovery_warm [Var Local(strlit "rec")] At (conj eq_refl eq_refl))
as(ls & p & rt & rv & z & E & Run & W & _ & Nz).
match goal with H:evaluate(recovery_warm,_)=(None,_)|-_=>
destruct(call_none _ _ _ _ H)as(b & loc & sh & v & t & En & Eval & EndRun)end.
subst w.
exists p,ls,rt,rv,z,b,loc,sh,v,t;exact(conj E(conj Run(conj Nz(conj At(conj En(conj Eval EndRun)))))).
Qed.
End Qz3655.

Module Qz3656.
Import panProps.
Import Qz505 Qza2.
Import Qz1de3 Qz176f Qz1029 Qze0d Qz1974.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18fe Qz18bb Qzf20 Qz1901 Qz1903 Qz18c3 Qz81c Qzd80 Qzd7d Qzd77 Qz2ef Qz1e Qz987 Qz988 Qzd24 Qzc45 Qz848 Qz84d Qz89e Qz1d0 Qz1dd Qz1e3 Qz30f Qz96 Qzb Qzf Qzd Qz1a0 Qz819 Qz1bd Qza1 Qz95a Qz1e2 Qz49f Qz12dc.
Import Qz18df Qz18dc Qz7f2 Qz310 Qz248 Qz850.
Import Qz1904 Qz2ca4 Qz18eb.
Import Qz785.
Import Qz78f.
Open Scope N_scope.

Import Qz2ca5 Qz1475 Qz795 Qz1265 Qz125c Qz362d Qz2c93 Qz79a.
Local Opaque evaluate guest_table guestAst.

Import Qz364b Qz1265 Qz1038 Qz1e5c Qz2cb3 Qz18d2 Qz489.
Local Example loop_authority_arguments:
allcalls(strlit "account_exists")authorizations_loop=[[Var Local(strlit "authority")]] /\
allcalls(strlit "get_pre_state_account")authorizations_loop=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.

Lemma body_query_argument {F}(head u:state 64 F)q f xs b ls rt key:
(f=strlit "account_exists" \/f=strlit "get_pre_state_account") ->
mapped u ->lreach authorizations_loop head q u ->calls_here q f xs ->
Qz1d0.entry_call u f xs b ls rt ->has_word u(strlit "authority")key ->
has_word(set_locals ls(dec_clock u))(loop_key_name f)key.
Proof.
intros Which Mu Path Here Enter Auth.
pose proof(allcalls_reach f _ _ _ _ xs Path Here)as InA.
destruct loop_authority_arguments as(A1 & A2);destruct getter_lookups as(L1 & L2).
unfold has_word in Auth.
destruct Which as[->| ->].
+ rewrite A1 in InA;destruct InA as[<-|[]].
destruct(checked_scalar_call_argument u(strlit "account_exists")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L1 eq_refl eq_refl)as(w & _ & V & K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as <-;exact K.
+ rewrite A2 in InA;destruct InA as[<-|[]].
destruct(checked_scalar_call_argument u(strlit "get_pre_state_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L2 eq_refl eq_refl)as(w & _ & V & K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as <-;exact K.
Qed.

Import Qz2c96 Qz2c95 Qz1e86 Qz1e01 Qz3655 Qz1de9 Qza1 Qz2c93 Qz487 Qz483 Qz1e00 Qza14 Qz1974 Qz8a Qz1265.
Theorem capture_leaf_calls {F}(head s t:state 64 F) o lower(P:state 64 F->Prop):
mapped s ->lreach authorizations_loop head capture_authority s ->
evaluate(capture_authority,s)=(o,t) ->launch_flow o ->lower<=clock t ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q f xs u b ls rt o t,(f=strlit "recover_authority" \/f=strlit "validate_authorization_checks") ->lreach authorizations_loop head q u ->lreach capture_authority s q u ->
calls_here q f xs ->Qz1d0.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->P call ->P t) ->
(forall ls1 body1 rt1 rv z b ls rt o' t',
Qz1d0.entry_call s(strlit "recover_authority")[auth_arg]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals s)z) in
(exists q,lreach capture_authority s q u) ->Qz1d0.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->finish_or_error o' ->P s ->P(set_locals ls(dec_clock u)) ->P t') ->
P s ->P t.
Proof.
intros M Lc Run Flow Time Same Writer WarmStep Ps.
refine(mapped_lexical_check capture_authority s P pure_statement selector_writer M Same _ _ capture_selector_quote o t Ps Run Flow).
- intros q Pure x o0 z Path Live E Good;pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z Mx(arithmetic_read_only_sound no_reads no_reads_sound q Pure x z o0(proj1 Mx)E)D B Live).
- intros q f xs Write Here x body ls rt o0 z Path Live En E Good.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
assert(Pc:P(set_locals ls(dec_clock x)))by exact(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Live).
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Path)Here En)as Whole.
pose proof(reached_return_time _ _ _ _ Whole)as Later;rewrite Run,E in Later;cbn[snd]in Later.
pose proof(join_lexical_paths _ _ _ _ _ _ Lc Path)as Lq.
destruct(selector_writer_cases f Write)as[-> |[-> | ->]].
+ exact(Writer q(strlit "recover_authority") xs x body ls rt o0 z (or_introl eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
+ destruct(capture_warm_origin s x q xs Path Here)as(ls1 & body1 & rt1 & rv & z1 & Enr & Er & -> & -> & Nz).
exact(WarmStep ls1 body1 rt1 rv z1 body ls rt o0 z Enr Er Nz(ex_intro _ q Path)En E Good Ps Pc).
+ exact(Writer q(strlit "validate_authorization_checks") xs x body ls rt o0 z (or_intror eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
Qed.

Theorem validation_entry {F}(sc u:state 64 F) q args fn ll shape (owns:word 64->N->Prop) (P:word 64->state 64 F->Prop):
mapped u ->lreach capture_authority sc q u ->calls_here q(strlit "validate_authorization_checks")args ->
Qz1d0.entry_call u(strlit "validate_authorization_checks")args fn ll shape ->
(forall key x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P key x ->P key y) ->
(forall p ls rt rv z b loc sh v t,
Qz1d0.entry_call sc(strlit "recover_authority")[auth_arg]p ls rt ->
evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
lreach capture_authority sc recovery_warm w ->
Qz1d0.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh ->
evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) ->
exists key,rv=ValWord key /\P key t /\
owned_query 20(with_authority owns key)key) ->
let entry:=set_locals ll(dec_clock u) in
exists key,has_word u(strlit "rec")key /\has_word entry (strlit "authority")key /\
P key entry /\owned_query 20(with_authority owns key)key.
Proof.
intros Mu Path Here Enter Same Warm entry.
destruct(validate_from_capture sc u q args Path Here)as(-> & p & ls & rt & rv & z & b & loc & sh & v & t & Enr & Er & Nz & At & En & Run & EndRun).
destruct(Warm p ls rt rv z b loc sh v t Enr Er Nz At En Run)as(key & Erv & Pt & Q).
assert(Fv:FLOOKUP guest_table(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(function_body guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument u _ _ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mu)Enter Fv eq_refl eq_refl)as(arg & _ & A & K).
assert(Rec:has_word u(strlit "rec")key).
{ unfold has_word;rewrite EndRun;cbn[set_locals set_var locals];now rewrite FLOOKUP_UPDATE,Erv. }
cbn[eval lookup_kvar]in A;unfold has_word in Rec;rewrite Rec in A;injection A as <-.
subst u;exists key;exact(conj Rec(conj K(conj(Same key t entry Mu eq_refl eq_refl eq_refl Pt)Q))).
Qed.
End Qz3656.

Module Qz3657.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qzb Qz1033 Qz1283 Qz125c Qz953 Qz102a Qz1029 Qz1038 Qz1d0 Qz1dd.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1de3 Qz1d1 Qz10e2 Qz1dff Qz1e2 Qz30f Qz1974.

Import Qz1e00 Qz8a Qz22 Qz186a Qz4a3 Qz2fc Qz16f2 Qzd Qz1e Qz2ef Qzf Qz96 Qza0 Qz1cad Qz1cae Qz80b Qz819.
Import SourceSemantics Parameters.

Import Qz1e01 Qza1 Qz489 Qza14 Qz1265 Qz12c Qz30f.
Open Scope N_scope.

(* The assignment and local scope exits after an accepted check do not
   touch any data used by the caller's table reservation. *)
Theorem selected_validation {F}(s t:state 64 F)key0:
mapped s ->has_word s(strlit "authority")(n2w 0) ->evaluate(selection_test,s)=(None,t) ->
has_word t(strlit "authority")key0 ->key0<>n2w 0 ->
lreach selection_test s capture_authority s /\
exists check fn ll shape ok y,
lreach capture_authority s check_after_warm check /\
Qz1d0.entry_call check(strlit "validate_authorization_checks")[auth_arg;Var Local(strlit "rec")]fn ll shape /\
has_word check(strlit "rec")key0 /\
evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) /\
memory_globals t=memory_globals y /\memaddrs t=memaddrs y /\be t=be y /\clock t<=clock y.
Proof.
intros Ms Zero Run Chosen Nz.
destruct selection_ast as(A & B & C & Dd & E & G).
assert(Diff:s<>t)by(intros <-;unfold has_word in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
pose proof Run as Run0.
rewrite A in Run;destruct(changed_guard _ _ _ _ Run Diff)as(Edge1 & Next).
rewrite B in Next;destruct(changed_guard _ _ _ _ Next Diff)as(Edge2 & Capture).
assert(Path:lreach selection_test s capture_authority s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(normal_bind_clock _ _ _ _ _ s t Capture)as Tick.
pose proof Capture as Capture0.
destruct(normal_bind _ _ _ _ _ _ _ Capture)as(vs & body & ls & rt & val & z & endst & Args & Look & Recover & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "recover_authority")=Some([(strlit "auth",One)],(recovery_body,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as E1 _ E3;subst body rt|discriminate].
assert(Enr:Qz1d0.entry_call s(strlit "recover_authority")[auth_arg]recovery_body ls One)by(exists vs;auto).
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in *.
pose proof Tail as Tail0.
unfold has_word in Chosen;rewrite leave_local_other in Chosen by discriminate.
assert(MidZero:has_word mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros <-;unfold has_word in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite Dd in Tail;destruct(changed_guard _ _ _ _ Tail Diff2)as(Edge3 & Sequence).
destruct(sequence_normal_parts _ _ _ _ Sequence)as(check & Warm & Checked).
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(keeps_local_sound kk (recovery_warm,mid) eq_refl _ _ Warm (or_introl eq_refl)). }
pose proof Checked as Checked0.
rewrite E in Checked;pose proof(normal_bind_clock _ _ _ _ _ check _ Checked)as Tick2.
destruct(normal_bind _ _ _ _ _ _ _ Checked)as(vv & fn & ll & shape & ok & y & fin & Args2 & Look2 & RunV & Accept & ->).
rewrite leave_local_other in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in *.
assert(ZeroLast:has_word last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros <-;unfold has_word in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(changed_guard _ _ _ _ Accept Diff3)as(_ & Assign).
pose proof Assign as Assign0.
destruct(local_assignment _ _ _ _ Assign)as(w & Read & Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as <-;injection Chosen as ->.
split;[exact Path|].
exists check,fn,ll,shape,ok,y.
assert(At:lreach capture_authority s recovered_test mid).
{ eapply lrs;[apply lr0|rewrite C;exact(l_cont _ _ _ _ _ s _ _ _ _ _ Enr Recover eq_refl eq_refl)]. }
split.
- rewrite Dd in At;eapply lrs;[eapply lrs;[exact At|exact Edge3]|apply l_seqr;exact Warm].
- split;[exists vv;auto|].
split;[unfold has_word;rewrite Keep;exact Rec|].
split;[exact RunV|].
pose proof(path_mapped _ _ _ _ Ms(lreach_reached _ _ _ _ At))as Mm.
pose proof(mapped_preserved _ _ _ _ Warm Mm)as Mc.
assert(My:mapped y)by exact(mapped_preserved _ _ _ _ RunV Mc).
assert(Ml:mapped last)by exact My.
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Assign Local(strlit "authority")(Var Local(strlit "rec")))eq_refl last fin _(proj1 Ml)Assign0)as Df.
destruct(evaluate_invariants _ _ _ _ Assign0)as(Dfm & _ & Bfm & _).
pose proof(evaluate_clock _ _ _ _ Assign0)as Time.
exact(conj Df(conj Dfm(conj Bfm Time))).
Qed.
End Qz3657.

Module Qz3658.
Import Qz3657 Qz1de9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qzb Qz1033 Qz1283 Qz125c Qz953 Qz102a Qz1029 Qz1038 Qz1d0 Qz1dd.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1de3 Qz1d1 Qz10e2 Qz1dff Qz1e2 Qz30f Qz1974.

Import Qz1e00 Qz8a Qz22 Qz186a Qz4a3 Qz2fc Qz16f2 Qzd Qz1e Qz2ef Qzf Qz96 Qza0 Qz1cad Qz1cae Qz80b Qz819.
Import SourceSemantics Parameters.

Import Qz1e01 Qza1 Qz489 Qza14 Qz1265 Qz12c Qz30f.
Open Scope N_scope.


Import Qz2cac Qz2caa Qz2cab Qz487 Qz16c7 Qzf20 Qz18d2 Qz81c.
Lemma guard_or_same {F} g body(s t:state 64 F)o:
evaluate(If g body Skip,s)=(o,t) ->
s=t \/lchild(If g body Skip)s body s /\evaluate(body,s)=(o,t).
Proof.
intros Run;destruct(if_cases _ _ _ _ _ _ Run)as[(w & V & E)|(_ & ->)];[|now left].
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- right;exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as _ Eq;exact(or_introl Eq).
Qed.

(* Restrict the larger reservation to the selected body. Failed checks,
   skipped guards and exceptional exits need only the ordinary invariant. *)
Theorem run_reserved_selection {F}(head last:state 64 F)r(P:state 64 F->Prop)lower
(owns:word 64->N->Prop)(Ext:word 64->state 64 F->Prop):
mapped head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall s o t,lreach authorizations_loop head capture_authority s ->
evaluate(capture_authority,s)=(o,t) ->launch_flow o ->lower<=clock t ->P s ->P t) ->
(forall s check fn ll shape ok y key,
lreach authorizations_loop head capture_authority s ->P s ->
lreach capture_authority s check_after_warm check ->
Qz1d0.entry_call check(strlit "validate_authorization_checks")[auth_arg;Var Local(strlit "rec")]fn ll shape ->
has_word check(strlit "rec")key ->key<>n2w 0 ->
evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) ->lower<=clock y ->
Ext key y /\owned_query 20(with_authority owns key)key) ->
(forall key s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->mapped s ->Ext key s ->Ext key t) ->
(forall m key o y,lreach authorizations_loop head valid_authority_body m ->
has_word m(strlit "authority")key ->key<>n2w 0 ->
Ext key m ->owned_query 20(with_authority owns key)key ->
evaluate(valid_authority_body,m)=(o,y) ->launch_flow o ->lower<=clock y ->P m ->P y) ->
P head ->P last.
Proof.
intros Mh Run Flow Cut Same Capture Post Carry Body Init.
refine(run_authorization_site head last r P lower Mh Run Flow Cut Same _ Init).
intros s o t Lex Site Out Time Ps.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lex))as Ms.
destruct selection_shapes as(_ & _ & _ & _ & Shape & _).
pose proof Lex as L;rewrite Shape in L.
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Test.
assert(Keep:forall m z,evaluate(selection_test,s)=(z,m) ->launch_flow z ->lower<=clock m ->P m).
{ intros m z E Fin T;destruct selection_ast as(A & B & _).
rewrite A in E,Test;destruct(guard_or_same _ _ _ _ _ E)as[<-|(Edge & E1)];[exact Ps|].
pose proof(lrs _ _ _ _ _ _ Test Edge)as Next.
rewrite B in E1,Next;destruct(guard_or_same _ _ _ _ _ E1)as[<-|(Edge2 & E2)];[exact Ps|].
exact(Capture s z m (lrs _ _ _ _ _ _ Next Edge2)E2 Fin T Ps). }
refine(selection_site_step s t o P lower Ms Same _ _ _ Site Out Time Ps).
- intros z m E Fin T _;exact(Keep m _ E Fin T).
- intros m E T _;exact(Keep m None E Logic.I T).
- intros m key z y Sel K Nz Pm Ev Fin Lo.
pose proof(evaluate_clock _ _ _ _ Ev)as Cm;change(clock y<=clock m)in Cm.
pose proof(selection_site_zero head s(proj1 Mh)Lex)as Zero.
destruct(selected_validation s m key Ms Zero Sel K Nz)
as(At & check & fn & ll & shape & ok & v & Path & En & Rec & Eval & Eq & Dom & Byte & TimeV).
destruct(Post s check fn ll shape ok v key(join_lexical_paths _ _ _ _ _ _ Test At)Ps Path En Rec Nz Eval ltac:(lia))as(Hv & Q).
pose proof(path_mapped _ _ _ _ Ms(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ At Path)))as Mc.
pose proof(Carry key v m Eq Dom Byte(mapped_preserved _ _ _ _ Eval Mc)Hv)as Hm.
assert(Guard:eval m valid_authority_guard=Some(ValWord(n2w 1))).
{ rewrite(authority_guard_value m key K);destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Sel))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
exact(Body m key z y (lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard))K Nz Hm Q Ev Fin Lo Pm).
Qed.
End Qz3658.

Module Qz3659.
Import Qz362d Qz3610 Qz3622 Qz281.
Import Qz362c Qz2cbe Qz2cbf Qz1ef6.
Import Qz362a.
Import Qz12c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf43 Qz489 Qz785 Qza1 Qz2ef Qz1e Qz15 Qz1dd Qz1d0 Qz30f Qz1e3.
Open Scope N_scope.

Import Qz18d7 Qz78f Qz505 Qza2 Qzf Qzd Qza14 Qz487 Qz483 Qz12dc Qze0d Qz1e2.
Local Opaque evaluate guest_table guestAst.


Import Qz85c Qz1de3.

Import SourceSemantics Parameters.
Import Qz1dac Qz1de4 Qz1de5 Qz1de2 Qz1773 Qz18ce Qz18cb Qz186a Qz1dab Qz847 Qz96 Qz1a0 Qz9b Qze0d.

Import Qz1974 Qz1029 Qz1e5f Qz1daa.

Import Qz1e60 Qz35a9 Qz35a8 Qz35a0 Qz136 Qz4f8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3629 Qz1e00 Qz2cae Qz2c93 Qz1e01 Qz1038 Qz18d2.
Local Example accepted_calls:
allcalls(strlit "recover_authority")valid_authority_body=[] /\
allcalls(strlit "validate_authorization_checks")valid_authority_body=[].
Proof. vm_compute;split;reflexivity. Qed.

Section Accepted.
Context (start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a.

Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem accepted_body_run (m last:S) r:
mapped start ->reached Qz15.entry_call start authorizations_loop head ->
lreach authorizations_loop head valid_authority_body m ->
evaluate(valid_authority_body,m)=(r,last) ->launch_flow r ->lower<=clock last ->
(forall q f xs u b ls rt o t,writer_nowarm f=true ->
f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->
lreach valid_authority_body m q u ->
calls_here q f xs ->Qz1d0.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->live call ->live t /\(Track call ->Track t)) ->
live m ->live last /\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x /\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B ((Ls & Rs) & J0);split.
2:{ intros First;destruct(J0 First)as(A & C & L & Fee & St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t (proj1(proj1(proj1(proj2 Ls)))) owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(loop_rows_same s t tx Rs (f_equal fst Eq)(f_equal snd Eq) D B)). }
assert(Step:forall q f xs u b ls rt o t,writer_nowarm f=true ->
lreach valid_authority_body m q u ->
calls_here q f xs ->Qz1d0.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut (Old & J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post & J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,alloc_code_mark q=true ->lreach valid_authority_body m q s ->evaluate(q,s)=(o,t) ->
launch_flow o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut ((((Layout & Tables & Pair & Words) & _ & (Cold & Cache) & Fields) & Rows0) & J0);pose proof(lreach_reached _ _ _ _ Lex)as Visit.
pose proof(publisher_identified start s q (proj1 M)(reached_trans _ _ _ _ _ _ Global (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(registered_publisher_prefix s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)
as(hp & mid & fin & H & Site & Dst & Pub & End & Live & Top & Size & Cells & Names).
pose proof(lreach_reached _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(authorization_tables_floor s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout (proj2 Tables) Ms H Top (aligned_heap_next _ _) ltac:(lia) _ D (reached_byte_order _ _ _ _ PubReached) _).
+ intros k [<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+ intros c Fit;apply Cells;now left.
- apply(authorization_tables_frame s mid written second hp _ Pair H Top (aligned_heap_next _ _) ltac:(lia) D (reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite <- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns
(proj1(proj1 Tables)) owned H Top ltac:(lia) (Names (strlit "bs") ltac:(discriminate)) (Names (strlit "ts") ltac:(discriminate))
D (reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a (or_introl Bound)) L0
(Names journal_key ltac:(discriminate)) Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Lim & _).
pose proof(warm_heap_unique s h0 hp H0 H)as Eq0;subst h0.
refine(tx_rows_ready_low s mid tx hp _ Rows0 H Top ltac:(lia) D (reached_byte_order _ _ _ _ PubReached) ltac:(lia) _).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48
H Top (aligned_heap_next _ _) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (Names (strlit "ws") ltac:(discriminate)) _
D (reached_byte_order _ _ _ _ PubReached) _ Cold Cache).
+ intros k [->| ->];apply Names;discriminate.
+ intros a Low _;apply Cells;now left.
- refine(transfer_fields_message_write s mid bs tx msg fence first addresses hp _ 48 ev owns (proj1(proj1 Tables)) owned
H Top ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D (reached_byte_order _ _ _ _ PubReached)
(Names (strlit "ts") ltac:(discriminate)) _ _ Fields).
+ intros a Low _;apply Cells;now left.
+ unfold gas_cell;apply Cells;right.
destruct rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz & Cap);change(w2n(heap_next hp(n2w 24))<=scratchStart)in Cap.
rewrite frame_slot_offset by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach valid_authority_body m publish_code mid)by(exact(join_lexical_paths _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(mapped_lexical_check publish_code mid Joint (fun _=>false) outside_capture Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(join_lexical_paths _ _ _ _ _ _ At V)as Caller.
pose proof(lreach_reached _ _ _ _ Caller)as VC.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(reached_return_time _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(outside_capture_cases f Write)as(W & Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia)
(Same x (set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC) eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t (mapped_preserved _ _ _ _ Pub Mm) (f_equal (@memory_globals _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End)Fin). }
exact(run_valid_body_writers m last r Joint lower Mbody E Flow Time Same Buffer Step (conj Init(fun J=>J))).
Qed.
End Accepted.
End Qz3659.

Module Qz365a.
Import Qzd6c.
Import Qz3621 Qz362f Qz3622 Qz3611.
Import Qze0e.
Import Qz3635 Qz35ab.
Import Qz3625 Qz362c Qz3643 Qz2cbe.
Import Qz3646 Qz190f.
Import Qz95a.
Import Qz3648 Qz2cb4 Qz2ca5.
Import Qz3628 Qz192c.
Import Qz3626 Qz364a Qz45f.
Import Qz364c Qz2cb9.
Import Qz3629 Qz364b Qz125c Qz18d2.
Import Qz2c93 Qz1e01 Qz364f.
Import Qz3634 Qz257 Qz9af.
Import Qz3650 Qz18dc.
Import Qz362d Qz3651 Qz84f Qz1e45 Qzd80 Qzd77.
Import Qzd44.
Import Qz364d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz483 Qz18d6 Qz1e3d Qz791 Qzde1 Qz85b Qz793 Qz30f Qz12dc Qz37d Qz255 Qz1e39 Qz1e3c Qzed2 Qz4f8 Qz36b Qz45f Qz196e Qz18ce Qz1773 Qz18cb Qze16 Qzd81 Qz176e Qz18bb Qz18c0 Qzf20 Qz1e32 Qz1e34 Qz18d5 Qzd80 Qzd7d Qzd77 Qz1839 Qz15af Qz819 Qz9f5 Qz9f4 Qze9e Qzdfe Qz1a0 Qz12c Qz96 Qz9b Qze92 Qzed1 Qz3bb Qze8f Qze91 Qzda3 Qzd9f Qz312 Qz1d1 Qz3ba Qz1e3 Qza0 Qza1 Qza14 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz2ef Qz2c4 Qz34c Qzb Qz26 Qz7ca Qze0d Qz209 Qz1e33 ProtectedGlobal Qz257 Qz258.
Import Qz18dd Qz18de Qz1e42 Qzde7.
Import Qz1e3b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1e41 Qz1e44 Qz18ea Qz1518 Qz9cc Qz18fd Qzd9f Qz1e46 Qzeb4 Qz18e1 Qz79c Qz7a2 Qz7a3.
Import Qz1e5b Qz1dbd Qz1e51 Qz1e53 Qz1e4e Qzec5 Qz864 Qz1e4a Qz1e49 Qz1e4d Qz18df Qzd7d.
Import Qz136.

Import Qz1e60 Qz1dac Qz1de4.
Import Qz85e.
Import Qz1e87 Qz1deb Qz1dec Qza12 Qz819 Qz1cae Qz1e5d Qz1029 Qz1e5f Qz1e5e Qz19cf Qz197e.
Import Qz3653 Qz362b Qz3654.
Import Qz361e Qz3620 Qz1e5c Qz1de3 Qz1dab Qz1dc4 Qz1dc1 Qz85c Qz847 Qz186a Qz487 Qz190 Qza0.
Import Qz1847 Qz45e.
Import Qz361f Qz1839 Qzf20 Qz30c Qz7ca Qz18d5 Qz1e47.
Import Qz1e4b Qz7a1.
Import Qz1e50 Qze9e Qz1e48 Qz35bd Qze0d.
Import Qz18dd Qz1e54.
Import Qz35af Qz1e3b.
Import Qz1e45 Qz35b1 Qz987 Qz81c.
Import Qz35b2 Qz18dc.
Import Qz35b3 Qzd80 Qzd77 Qza01.
Import Qz35aa.
Import Qz35b4 Qzed0 Qz9f5 Qz876 Qz45f Qz1e33 Qz96.
Import Qz12dc.
Import Qz35b0 Qz79d Qz85b Qzde1 Qz37d Qz1e2 Qz257.
Import Qz30f.
Import Qz35a9 Qz18ce Qz1773 Qz18cb Qz791 Qz1d0 Qz489 Qz4f8 Qze8f.
Import Qzea3 Qz79a.
Import Qz35b5 Qz192c.
Import Qz35a7.
Import Qz359e.
Import Qz35a6 Qz190f.

Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.
Import Qz3655 Qz176f Qz1de9 Qz81c Qz1265 Qz2c95 Qz1e07 Qz1773.
Import Qz3656 Qz3658 Qz3659 Qz1e00 Qz2cb3 Qz1038 Qz1029 Qz1dac Qz1de3 Qz1974.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition joint_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached Qz15.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last /\(loop_rollback bs tx log fence head ->loop_rollback bs tx log fence last) /\forall a,authorization_header_address frame msg tab a ->memory last a=memory head a.

Theorem dispatch_loop_from_writers input ctxt s0 k (after:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->
owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->
w2n(block_key_address bs)+52<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
mapped start ->reached Qz15.entry_call start process_child_tail after ->
opened_child_layout after frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\
index_message_separation after msg) ->
process_cache_exit start after bs arr tx msg fence first packet ->
creation_journal_bounds bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p x,reached process_child_tail after p x ->creation_journal_names x log) ->
tx_rows_ready after tx ->
joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same (depth & ToDepth & EqDepth & ToCall) Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite (proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite (Qze0d.reached_byte_order _ _ _ _ Global),(Qze0d.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(registered_scan_same_data after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter
(f_equal fst Same)(f_equal snd Same) Dom Byte Own Scan)as(CallScan & CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr & Low & High & _);unfold sourceBase in Low;lia).
destruct(authorization_catalog_at_loop_head call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns
Mcall CallScan CallIndex BsFloor H Fg (proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory & _ & Lookup & IndexCover).
pose proof(authorization_layout_initial written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base
(authorization_tables_initial head written second upper Base Order St New)(proj1 New) Directory Lookup IndexCover)as InitialLayout.

pose proof(proj1(proj1 Scan))as(hp & os & fs & ws0 & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as <-.
destruct FreeHead as(w & (Field & Head) & BeforeTab & MsgB & TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as <-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n heap_limit<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA & _)];[|left;lia].
exact(authorization_words_outside frame msg tab hp pl bo a Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet process_child_tail after D Origin (reached_root _ _))as(bs0 & Bs0 & Key0).
rewrite Bs in Bs0;injection Bs0 as <-;exact Key0. }
assert(Link:gas_cell head msg 152=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept by(left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:gas_cell head tab 72=Word(n2w 0)).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept by(left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:gas_cell head frame 168=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo & Hi & _);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x /\tx_rows_ready x tx).
set(Extra:=fun (key p:word 64)(len:N)=>p=key /\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) x /\tx_rows_ready x tx).
set(P:=fun x=>P0 x /\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x /\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm ((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first (with_authority owns key) L0 x y
(proj1(proj1(proj1(proj2 Old)))) (or_introl Own) Eq Dm Bm Fee Store0). }
split;[|exact(loop_rows_same x y tx Ry (f_equal fst Eq)(f_equal snd Eq) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) (or_introl Own) Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',
lreach authorizations_loop head capture_authority sc ->
Qz1d0.entry_call sc(strlit "recover_authority")[auth_arg]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals sc)z) in
(exists q,lreach capture_authority sc q u) ->Qz1d0.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->finish_or_error o' ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in
P sc ->exists key,rv=ValWord key /\
Ext key t' /\owned_query 20(with_authority owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u (q & Path) En Run Fin live (Old & J0).
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ Lex))as Rc.
pose proof(reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Path))as Ru.
assert(Cur:active_child u frame).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite <-E in WarmStep.
destruct(WarmStep (reached_trans _ _ _ _ _ _ Global Rc) Enr Er Nz Rec Prefix ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)
Sub Order Link Free TabHead Cur En Run Fin Old)as(k0 & V0 & Live0 & RowsK & Query0 & J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }

pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm ((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y
(proj1(proj1(proj1(proj2 Old)))) Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(loop_rows_same x y tx Ry (f_equal fst Eq)(f_equal snd Eq) Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(loop_head_tx_rows after call head tx hp Rows0 Same Dom Byte ltac:(unfold heap_ptr_at;rewrite(f_equal snd Same:globals call=globals after);exact Ptr) ltac:(lia) Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj (proj1 DataHead)(conj(authorization_tables_initial head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y ((Result & Ry) & J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:runtime_tables_owning y bs tx msg fence first owns).
{ exact(runtime_table_restriction y bs tx msg fence first (with_authority owns key) owns (fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns (Extra key) y
(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) y owns Result Small)). }
assert(Sites:forall selected b entry (R:word 64->N->Prop),
(forall b0 len,owns b0 len ->R b0 len) ->
reached deleg_body call b entry ->mapped entry ->
(forall field x,reached b entry(dispatch_set_call field)x ->field<>transaction_code ->
exists key,has_word x(strlit "addr")key /\owned_query 20 R key) ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra selected) b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)
by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns (Extra selected)
lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia) ltac:(lia) PlBs BoTx KeyBo BeforeTab ltac:(lia) _).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_ & <-).
pose proof(reached_trans _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (proj1 Mcall)
(eq_refl:keeps_key sk_key after_init_name deleg_body=true) Inside));exact Key. }
assert(Child:active_child x frame).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning sub bs tx msg fence first Kx /\owned_query 20 Kx key
end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab (Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M (reached_trans _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab (Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M (reached_trans _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];
match type of Visit0 with
| reached _ _ (dispatch_set_call ?field) _ =>
destruct(Keys field x Visit0 ltac:(discriminate))as(key & Name & Query);
exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))
end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns (Extra selected) D)as StepW.
rewrite <-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth
(reached_trans _ _ _ _ _ _ ToCall(reached_trans _ _ _ _ _ _ At SiteW)) RunW FlowW TimeW (Inc _ _ Prefix)
ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia) Prior)as(PostW & NextW).
split;[exact PostW|].
intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT (NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }

assert(ReadStep:forall q f xs u b ls rt o y selected,
let R:=with_authority owns selected in writer_nowarm f=true ->List.In f loop_readers ->
lreach authorizations_loop head q u ->calls_here q f xs ->Qz1d0.entry_call u f xs b ls rt ->
let entry:=set_locals ls(dec_clock u) in
evaluate(b,entry)=(o,y) ->finish_or_error o ->lower<=clock y ->
(f=strlit "get_code" \/exists key,has_word entry(loop_key_name f)key /\owned_query 20 R key) ->
E0 selected entry ->E0 selected y /\(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(dispatch_set_call field)x ->field<>transaction_code ->
exists key,has_word x(strlit "addr")key /\owned_query 20 R key).
{ intros field x Vis Ne.
rewrite(Qz125c.entry_body _ _ _ _ _ _ (proj1 Mu) Enter)in Vis.
destruct(authorization_mark_key entry x f field Write Read (proj1 Mu) Vis Ne)as(Nc & Keep).
destruct Addr as[Bad|(key & Nm & Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra selected)
input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time
(reached_trans _ _ _ _ _ _ Global At) Rec (Inc _ _ Own) Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }

assert(Validate:forall sc q u xs b ls rt o y,
lreach authorizations_loop head capture_authority sc ->P sc ->
lreach capture_authority sc q u ->calls_here q(strlit "validate_authorization_checks")xs ->
Qz1d0.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,y) ->finish_or_error o ->lower<=clock y ->
exists key,has_word u(strlit "rec")key /\Ext key y /\owned_query 20(with_authority owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(join_lexical_paths _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lq))as Mu.
destruct(validation_entry sc u q xs b ls rt owns Ext Mu Path Here Enter Carry
(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>
Captured sc ls0 p rt0 rv z b0 loc sh (Some(panSem.Return v)) t Lex Enr Er Nz
(ex_intro _ recovery_warm Path0) En Run Logic.I Old))
as(key & Name & Arg & Live & Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q (strlit "validate_authorization_checks") xs u b ls rt o y key
ltac:(vm_compute;reflexivity) ltac:(right;left;reflexivity)
Lq Here Enter Eval Fin Time (or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok & J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_ & _ & _ & Words) & DataLast) & _) & J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(run_reserved_selection head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(capture_leaf_calls head sc y o lower P (path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lex)) Lex Run Fin Time SameP _ _ Old).
+ intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
* pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite <-E in StepR.
split.
1:exact(StepR (reached_trans _ _ _ _ _ _ Global Local) Here Enter Eval Flow Rec Prefix
ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite <-E in Ret.
exact(Ret (reached_trans _ _ _ _ _ _ Global Local) Here Enter Eval Flow Prefix
ltac:(apply Sub;left;left;apply active_key_region) Dig Sp PlBs
(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
* destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key & _ & Result & _).
exact(Drop key z Result).
+ intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key & _ & Res & _);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc check_after_warm check [auth_arg;Var Local(strlit "rec")] fn ll shape (Some(panSem.Return ok)) y
Lex Old Path (conj eq_refl eq_refl) En Eval Logic.I Time)as(key' & Name' & Result & Q).
unfold has_word in Name,Name';rewrite Name in Name';injection Name' as <-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=with_authority owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y /\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns (Extra key)
(Inc _ _ Own) Order Rec Outside m y o M (reached_trans _ _ _ _ _ _ Global Site) Lex Eval Flow Cut _ (proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(join_lexical_paths _ _ _ _ _ _ Lex Path)as Lq.
pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Local))as G.
assert(CurEv:active_child u frame)by(unfold active_child;rewrite G;exact Active).
destruct(fee_entry f)eqn:Fee.
+ destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns (Extra key)
Mu CurEv Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (Inc _ _ Own) Fee Enter Run Prior)as(PostF & KeepF).
split;[exact PostF|].
intros(A0 & B0 & L0 & F0 & S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+ destruct(classic(f=strlit "get_code"))as[->|Ncode].
* exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity) Lq Here Enter Run Fin Time (or_introl eq_refl) Prior).
* destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:has_word u(strlit "authority")key).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(body_query_argument head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time (or_intror(ex_intro _ key(conj Arg Q))) Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(writer_nowarm_cases f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];
try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall (R0:word 64->N->Prop) p x y0 v,
(forall a len,R a len ->R0 a len) ->
(p=function_body guestFn_get_account \/p=function_body guestFn_modify_state_commit) ->
reached deleg_body call p x ->has_word x(strlit "addr")key ->owned_query 20 R0 key ->
evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns (Extra key) in
live x ->tx_rows_ready x tx ->(live y0 /\tx_rows_ready y0 tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns (Extra key)
input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX
(reached_trans _ _ _ _ _ _ Global VisX) Rec (Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(getter_mark_key _ x x0 field key (or_intror(or_introl eq_refl)) (proj1 Mx) Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab (Extra key)
input ctxt s0 k lower x nextstate key rv D E U Pa (reached_trans _ _ _ _ _ _ Global VisX) ClockX
(JournalAt _ x (reached_trans _ _ _ _ _ _ ToDepth (reached_trans _ _ _ _ _ _ ToCall VisX)))
Mx Addr Q0 (fun a len O=>Inc0 _ _ (Sub a len O)) Room Rec Geo PlBs BeforeTab ltac:(lia) ltac:(lia) Link EvalX Px)as(FinalX & KeepX & TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qz45f.declaration_base _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns (Extra key) tab key q xs b ls rt out
M Base0 Global (reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ Lex)) Auth Q Path Here Enter Run Fin Time Rec
(fun a len O=>Inc _ _ (Sub a len O)) Geo ltac:(lia) Order Sp PlBs BeforeTab ltac:(lia) Link
(fun x AtX=>JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall AtX))) RunStep (proj1 Prior)(proj2 Prior)). }
pose proof(valid_body_mutation_addr m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qz125c.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=function_body guestFn_increment_nonce)in Id;subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(quiet_call_finishes_as_return u z (strlit "increment_nonce") xs _ ls rt out (proj1 Mu) ltac:(vm_compute;reflexivity) Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra key) entry z v Mu Order Outside Rec (Inc _ _ Own) Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(reached_return_time _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(reached_trans _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv (fun _ _ H0=>H0) _ VisX (Bind key Addr) Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold heap_ptr_at;rewrite(f_equal snd Same:globals call=globals after);exact Ptr) Fg
ltac:(lia) Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:has_word u(strlit "authority")key).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qz45f.declaration_base _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0 & _ & _ & _).
pose proof New as(_ & _ & (_ & Hi) & _).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
q xs b rt out upper key watch frame owns M Base0 (reached_trans _ _ _ _ _ _ Global Site) Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name
ltac:(lia) Outside Rec Prior Below)as(PostT & _ & KeepT).
exact(conj PostT KeepT).
Qed.

Theorem split_authorization_loop after frame:
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
joint_authorization_loop after frame ->
cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame /\
journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & _ & Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New (DataH & Rest) Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & J & _).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End Qz365a.

Module Qz365b.
Import Qz18b7 Qz34f4.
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
Import SourceSemantics Parameters.
Import panLang.
Import Qz80b Qz12c Qzd9f Qz2df Qz81c Qz3051 Qz3050 Qz3052 Qz2db5 Qz782 Qzf Qz819 Qz352.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qzf20 Qz1a70 Qz2d8e Qz2d8d.

Definition driver_target (s:state 64 HostMemory.HostMemory) bs tx msg fence first:=
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\gas_cell s msg 32=Word ptr) \/
(creation_placement s msg /\exists key extra,gas_cell s msg 32=Word key /\
runtime_tables_owning s bs tx msg fence first extra /\owned_query 20 extra key).




Lemma reserve_driver_target (s:state 64 HostMemory.HostMemory) bs tx msg fence first (owns:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->
driver_target s bs tx msg fence first ->
exists wider:word 64->N->Prop,
runtime_tables_owning s bs tx msg fence first wider /\
(forall b len,owns b len ->wider b len) /\
((exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\gas_cell s msg 32=Word ptr) \/
(exists key,gas_cell s msg 32=Word key /\aligned 3 key=true /\w2n msg+176<=w2n key /\owned_query 20 wider key)).
Proof.
intros R [Low|(Place & key & extra & Name & T & Q)].
- exists owns;auto.
- exists(fun b len=>owns b len \/extra b len).
split;[exact(join_reservations s bs tx msg fence first owns extra R T)|split;[auto|]].
destruct(Place key Name)as(A & L).
right;exists key;refine(conj Name(conj A(conj L(conj (proj1 Q) _)))).
intros a At;destruct(proj2 Q a At)as(b & len & Claim & Cell).
exists b,len;exact(conj(or_intror Claim)Cell).
Qed.
End Qz365b.

Module Qz365c.
Import Qz9e8 Qz1dd.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz6f Qzeb Qz1e4 Qz99 Qz1bd Qz12c Qzb4 Qz1e5 Qz1e8 Qz1e9 Qz1fe Qz1e7 Qz190.
Import Qz1ff Qzfa Qz1ae Qz1c4 Qzec.

Import Qz200 Qz201 Qz171.
Import Qzb1.
Import Qz203 Qz205 Qz22.
Import Qz206 Qzbf Qz70.
Import Qz207 Qz202 Qz204.

Import Qz274 Qzfc Qzf9.

Import Qz280 Qz12ce Qz26cd Qzf58 Qz2df Qz13d6 Qz2c4 Qz1e3 Qz15 Qz1d0 Qza0 Qz2ea5.

Lemma ordinary_iteration_strict {F}(s t:state 64 F) k:
code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->clock t<clock s.
Proof.
intros C E W.
destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & fin & b & [= <-] & Body & B & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body B) as (mid & j & h & Select & J & Finish & H & ->).
destruct (frame_step_selection _ _ _ Select J) as [(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- pose proof(evaluate_clock _ _ _ _ Select)as Pre;change(clock mid<=clock s)in Pre.
assert (On:eval mid (Cmp NotEqual (Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1))) by (cbn [eval];rewrite D;reflexivity).
destruct (take_true_grade _ _ _ _ _ _ On Finish H) as (q & Selected & Q & _).
destruct (normal_sequence_work _ _ _ _ _ Selected Q) as (u & a & rest & Skip & A & Remaining & R & _).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct (normal_sequence_work _ _ _ _ _ Remaining R) as (z & c & d & Epi & Cost & Branch & U & _).
pose proof(call_clock_nonzero _ _ _ _ _ Epi)as Pos.
destruct (discard_returned_grade _ _ _ _ _ Epi Cost) as (vs & p & ls & sh & rv & last & g & Args & L & Run & G & -> & _).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock mid-1)in Le.
pose proof(evaluate_clock _ _ _ _ Branch)as End;change(clock fin<=clock last)in End.
change(clock fin<clock s);lia.
- pose proof(evaluate_clock _ _ _ _ Finish)as End;change(clock fin<=clock u)in End.
pose proof(call_clock_nonzero _ _ _ _ _ Call)as Pos;change(clock s<>0)in Pos.
destruct(frame_fetch_byte _ _ Call)as(byte & Byte).
destruct(frame_call_execution (frame_call_state (before_selection s) pc) u _ n C Byte Call N)as(z & q & Q & [(rv & Run & -> & _)|(exn & l & Run & Handler & _)]).
+ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
change(clock fin<=clock z)in End;change(clock fin<clock s);lia.
+ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
pose proof(evaluate_clock _ _ _ _ Handler)as L;change(clock u<=clock z)in L.
change(clock fin<clock s);lia.
Qed.

Lemma returning_active_ticks {F}(s t x:state 64 F) rv:
code s=guest_table ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
Qzf58.driver_prefix s x ->enters_loop frame_guard x=true ->
clock t+2<=clock x.
Proof.
intros C E Prefix Guard.
destruct(source_work_total statement_steps driver s)as(k & K).
destruct(run_frames_trace _ _ _ _ E K)as(fin & j & Trace & _).
destruct(prefix_trace s fin x j Trace Prefix)as(n & T).
inversion T as[st Off|st y last h rest On Run Work More];subst.
- unfold enters_loop in Guard;rewrite Off in Guard;discriminate.
- pose proof(buffer_prefix_reached s x Prefix)as At.
destruct(frame_loop_enter x Guard)as(w & G & NZ & Tick).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G NZ Tick))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite E,Run in Clock;cbn[snd]in Clock.
pose proof(ordinary_iteration_strict _ _ _ (path_code _ _ C _ _ Inside) Run Work)as Lt.
change(clock y<clock x-1)in Lt;lia.
Qed.
End Qz365c.

Module Qz365d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz20b3 Qz20b7 Qz2119 Qz20b2 Qz20eb Qz1f71 Qz12c Qz206 Qz207 Qzd9f Qz26 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qzeb Qz1d0 Qz2ea5 Qz3043 Qz3038 Qzf Qz15 Qz6f Qz379 Qzaf Qzd Qz45f Qz32fa Qz30c Qz7cd Qz1e3 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35fb Qz360b Qz359e Qz3038 Qz352.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz334f Qz32ff Qz9b Qzd81.
Definition ordinary_range_debits (start:state 64 HostMemory.HostMemory) lower:=
forall head x y,reached Qz15.entry_call start driver head ->
Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->past_meter head (clock y) ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
funded_pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.

Definition ordinary_range_roots (start:state 64 HostMemory.HostMemory) lower:=
forall head,reached Qz15.entry_call start driver head ->lower<clock head ->
metered_head(Qz2df.initial_frames head).


(* The reserve at +72 is separate. The additional charge at +192
   records only regular gas spent on state, so the regular startup
   allowance works for both ordinary and system launches. *)
Import Qz365c Qz3310 Qz1dd.

(* On a fixed live prefix all earlier heads have the same execution
   history. The caller can therefore use a different invariant in
   payment_iteration_heads without replaying the gas argument. *)
Lemma ordinary_prefix_meter s (G:S->Prop) x cut:
live_history G s x ->cut<clock x ->payment_meter_origin s cut G ->
forall Inv,payment_meter_origin s (clock x-1) Inv.
Proof.
intros Hist T Fuel Inv z P On Time _.
exact(Fuel z P On ltac:(lia) (earlier_history G s x Hist z P ltac:(lia))).
Qed.

Section Driver.
Variables (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Variables (s0:S) (k:N).
Local Abbreviation start:=(set_clock k s0).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Entry s x:=(ordinary_storage_entry start s x bs pl rows n bo arr tx log buf dir msg fence first owns G).

Definition ordinary_entries (s:S) :=
forall x,live_history G s x ->enters_loop frame_guard x=true ->lower+1<clock x ->
(forall Inv,payment_meter_origin s (clock x-1) Inv) ->Entry s x.

Theorem ordinary_meter_heads input ctxt s finish out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
mapped start ->reached Qz15.entry_call start driver s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(driver,s)=(Some(panSem.Return out),finish) ->lower<=clock finish ->
G s ->ordinary_entries s ->ordinary_range_roots start (lower+1) ->ordinary_range_debits start (lower+1) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros D M Root U P RunDriver EndDriver Live Build Roots Due.
assert(Block:forall x:S,G x ->local_block x).
{ intros x (((hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _) & _) & _).
exists bs;split;[exact Bs|change(w2n heap_limit)with scratchStart in Hi;lia]. }
assert(Move:history_meter_edges start s (lower+1) G (banked_buffer_head start)).
{ intros x y Pfx On Run Next Time Hist A B Prev.
exact(Due s x y Root Pfx On Run Next Time Prev). }
enough(Fuel:payment_meter_origin s (lower+1) G).
{ split;[|exact Fuel].
intros x Hist Guard Time.
pose proof(returning_active_ticks s finish x out (path_code _ _ (proj1 M) _ _ Root)
RunDriver (history_linked G s x Hist) Guard)as Tick.
exact(Build x Hist Guard ltac:(lia) (ordinary_prefix_meter s G x (lower+1) Hist ltac:(lia) Fuel)). }
intros last Past On End History.
pose proof(path_clock_bound _ _ _ _ (buffer_prefix_reached s last Past))as Limit.
pose proof(Roots s Root ltac:(lia))as Seed.
assert(Prev:past_meter s (clock last-1)).
{ refine(history_meter_cut input ctxt s0 k s (lower+1) G (clock last-1) D M Root _ _ Seed ltac:(lia) _ _ Move).
- intros p w f args b ls sh C0 S0 A E B;exact(U p w f args b ls sh C0 S0 A E ltac:(lia)).
- intros tag w sp fp S0 B;exact(P tag w sp fp S0 ltac:(lia)).
- intros x Prefix Guard Time.
pose proof(earlier_history G s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E L Succ];subst x.
+ destruct(Block s Live)as(w & WordAt & Small);exists w;exact(conj WordAt Small).
+ exact(Block b (Succ Guard)).
- intros c Le Fuel x H Guard T.
exact(proj1(proj1(proj1(Build x H Guard ltac:(lia) (ordinary_prefix_meter s G x c H T Fuel))))). }
exact(history_meter_sites s _ G Prev last Past On ltac:(lia) History).
Qed.
End Driver.
End Qz365d.

Module Qz365e.
Import Qz2ef Qz1e3.
Import Qz26 Qz30c.
Import Qz32e1 Qz32e2 Qz30a1 Qz45f Qz13d6 Qzfc5 Qza0 Qz1c5b Qz2ec5 Qz2ec3 Qz309f Qzf58 Qz3067 Qz301e.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qzd77 Qzf1f Qz47c Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qza1 Qz3060 Qz31f3 Qz3043 Qz3217 Qz2eae Qz30e1 Qz31ec Qz3218 Qz3050 Qz3052 Qz2db5 Qz18bb Qz782 Qzf20 Qzf Qzd44 Qz15 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz32da.
Import Qz31a2.
Import Qz32e3 Qz208a Qz3067 Qz309f Qz1c5b Qz2ec2 Qz305f Qz1ae5 Qz30a1 Qz2ec7 Qz2ea5 Qz2ea4 Qzf58 Qz2dc Qz357 Qz1f71 Qz1b21 Qzeb Qz2ec5 Qz1b1f Qz13b8 Qz352 Qz1c01 Qz6f Qz274 Qz1e33.
Import Qz31a3 Qz31f0 Qz31f1 Qz3062 Qz30e2 Qz1ba7 Qz2064 Qzf5c Qz1d0 Qzf4f.
Import Qz32e0 Qz33de Qz2ea6 Qz3216 Qz3213 Qz33e4 Qz33df Qz3212 Qz3206 Qz1847 Qz3040 Qz2b8d Qz2ea1 Qzd7d Qz47d Qz33d Qz331c Qz36a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

(* The registered heap persists from the head to every enabled prefix. The
   remaining premises concern single opcode calls and child finishes that
   end by the cut. None of them asks the enclosing message to return. *)
Theorem ordinary_inflight_live input ctxt s0 k (s:state 64 HostMemory.HostMemory) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
payment_seeds start lower ->code start=guest_table ->reached Qz15.entry_call start driver s ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning s bs tx msg fence first owns ->receipt_root_query s msg owns ->
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) ->
(forall child,active_child s child ->child_message_links s child msg) ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
(lower+1<=clock s ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames s)) ->
payment_meter_origin s lower L ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
input_nibble_order start pl ->under_output start driver s ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
L s ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin L s a lower ->L a ->forall ep,evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->G ep ->
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) ->
history_finish_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower ->
forall x,Qzf58.driver_prefix s x ->enters_loop frame_guard x=true ->lower<=clock x ->live_history L s x /\L x.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch Nib Under SubR Init Inputs Restore.
pose proof Dispatch as Dispatch0;clear Dispatch.
assert(Dispatch:(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower))).
{ intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O.
exact(Dispatch0 a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(previous_payment_origin _ _ _ _ O)). }
assert(Map:mapped start)by exact(conj Code(declaration_domain _ _ _ D)).
pose proof(payment_pass bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
pose proof(history_creation_bindings bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s lower
D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch)as Step.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
assert(Earlier:receipt_creation_bindings start s (lower+1+1) bs tx msg fence first (payment_history L s)).
{ intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)). }
destruct(Seeds lower (N.le_refl _))as(Ready & Auth & Prologue & Seed & Light & LaunchReady & Layout & Clean).
assert(Heads:forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(proj2(history_payment_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s (lower+1) D Up Sp (fun h B=>Seeds h ltac:(lia)) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _ _ _ Earlier _)).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intro T;exact(Entry ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time (pre & Past & On & Cut & Same & Hist) Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(EarlierTime:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)
(ex_intro _ pre (conj Past(conj On(conj EarlierTime(conj Same Hist))))) Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
assert(Ext:forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x).
{ intros x0 Hist0 On0 Time0.
refine(protected_chains input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L
D At _ _ Entry (fun x Hist On Time=>proj1(proj2(Heads x Hist On Time)))
(memory_transitions input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L
D At Up Sp (N.le_trans _ _ _ Sponge Low) _ _
(remaining_from_writers start s lower bs pl rows n bo arr tx log buf msg fence first L Map Fuel _ _))
x0 Hist0 On0 Time0).
1,3:exact(proj1 Geo).
1,2:destruct Geo as(_ & A & B & C & _);lia.
- intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e & r & tail & root & stack & Exec & _ & _ & _ & _ & Buf & _).
change(placed_frame_buffer(state_frame a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold active_child in E,Active.
rewrite(f_equal (@globals 64 _) Same:globals a=globals x),E in Active;injection Active as <-;exact Buf.
- refine(dispatch_storage input ctxt s0 k s lower lower bs pl rows n bo arr tx log buf msg fence first floor owns _
D At (N.le_refl _) Up Sp Bound Geo (N.le_trans _ _ _ Sponge Low) Query0 Journal _ Heads Light LaunchReady _
(storage_from_cleanup input ctxt s0 k lower lower s bs pl rows n bo arr tx log buf msg fence first floor _
D Layout Up Sp Clean At (N.le_refl _) Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))).
+ intros z ((R & Link) & _).
exact(conj(proj1 R)(conj(runtime_subset z bs tx msg fence first _ owns (proj1 R) Sub)Link)).
+ intros x Past On Time X Hx a u op Same Path Fetch No W Call T.
exact(Pass x Past On ltac:(lia) X Hx a u op Same Path Fetch No W Call ltac:(lia)). }
assert(Chained:forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->exists ev rec tail,current_chain x ev rec tail).
{ intros x Hist On Time.
destruct(proj1(proj1(proj2(history_payment_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Step Dispatch)x Hist On Time)))
as(ev & rec & tail & root & stack & Exec & _ & Spill & _).
pose proof(proj1 Exec)as(E & Cur & _);exists ev,rec,tail;exact(conj E(conj Cur Spill)). }
assert(Stored:forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x & Past & On & Time & Same & Hist).
destruct(Chained x Hist On Time)as(ev & rec & tail & Chain).
exists((ev,rec)::tail);exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Same(Ext x Hist On Time ev rec tail Chain)). }
assert(Sites:payment_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower).
{ refine(history_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower M Own Room SubR Geo Stored Restore _ _).
- intros a Hit Names.
refine(payment_code_publications input ctxt s0 k lower frame_finish_select a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U P Nib Sponge Low Arr Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ At Hit) Room).
+ split;reflexivity.
+ destruct Under as(o & Reach & Dr);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Dr Hit)).
- refine(payment_balance_sites input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
driver s s D U P Digit Nib Sponge Low Floor Arr Under At _ Room SubR Bound Geo Empty Target _);[constructor|].
refine(payment_storage_sound bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance _
(conj Fuel(conj Step(conj Inputs Dispatch0)))).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
exact(payment_driver_history bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower M Own Room Init Sites).
Qed.
End Driver.
End Qz365e.

Module Qz365f.
Import Qz334e.
Import Qz3302 Qz32fb Qz2b8d Qz3300 Qz30e2 Qz3310.
Import BBCopy Qz30c.
Import Qz1e3 Qza0 Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Import Qz338d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

(* The writer induction of the history driver, for any head whose earlier
   prefixes are metered. *)
Lemma inflight_dispatch input ctxt s0 k (s:state 64 HostMemory.HostMemory) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
payment_seeds start lower ->code start=guest_table ->reached Qz15.entry_call start driver s ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning s bs tx msg fence first owns ->receipt_root_query s msg owns ->
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) ->
(forall child,active_child s child ->child_message_links s child msg) ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
(lower+1<=clock s ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames s)) ->
payment_meter_origin s lower L ->
(forall cut,lower<=cut ->payment_meter_origin s cut L ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,payment_origin L s a cut ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,cache_clear_of sel s ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin L s a cut ->cache_clear_of sel a) ->
forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
(writer_reads arr tx dir owns) x) ->
(writers_at_head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) start s lower ->
(writers_before bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) s lower lower /\
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) /\
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) /\
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) /\
(forall sel,cache_clear_of sel s ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin L s a lower ->cache_clear_of sel a).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel0 Limits Supply.
assert(Map:mapped start)by exact(conj Code(declaration_domain guestAst _ s0 D)).
assert(Block:forall x:state 64 HostMemory.HostMemory,runtime_tables_owning x bs tx msg fence first owns ->local_block x).
{ intros x(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
exists bs;split;[exact Bs|change(w2n heap_limit)with scratchStart in Hi;lia]. }
assert(After:w2n log+journal_bytes<=w2n tx)by(destruct Geo as(_ & JEnd & Gap & Rest);lia).
pose proof(N.le_trans _ _ _ Sponge Low)as Front.
assert(Facts:forall cut,lower<=cut ->payment_meter_origin s cut L ->
(writers_before bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) s lower (cut+1) ->(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) /\
(forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) /\
(forall a,payment_origin L s a cut ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) /\
(forall sel,cache_clear_of sel s ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin L s a cut ->cache_clear_of sel a)).
{ intros cut Le Fuel Dispatch.
assert(Uc:unpaired_releases_from Qz15.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:saved_pair_words Qz15.entry_call start cut)
by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(BalanceAt:payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s cut).
{ intros a u op Hit Fetch Eq T Run End;exact(Balance a u op Hit Fetch Eq T Run ltac:(lia)). }
assert(DispatchAt:(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->cut<=clock b ->payment_origin L s a (cut+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op cut))).
{ intros a b op Hit Fetch Price Read Byte Case Self Height Change Run End (pre & Prefix & Guard & Tick & Same & Hist) Live Writer
wide Choice More steps dest fn args ret Route Site res z Call Flow Z.
exact(Dispatch a b op Hit Fetch Price Read Byte Case Self Height Change Run ltac:(lia)
(ex_intro _ pre(conj Prefix(conj Guard(conj Tick(conj Same Hist))))) Live Writer wide Choice More
steps dest fn args ret Route Site res z Call Flow ltac:(lia)). }
pose proof(history_creation_bindings bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc (fun h H=>Seeds h ltac:(lia)) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt (fun T=>Entry ltac:(lia)) Fuel DispatchAt)as Step.
destruct(history_payment_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k s cut D Uc Pc (fun h H=>Seeds h ltac:(lia)) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0
Initial Links0 Empty M Own Room Target BalanceAt (fun T=>Entry ltac:(lia)) Fuel Step DispatchAt)as(Regions & Heads).
destruct(Seeds cut Le)as(_ & _ & _ & _ & Light & LaunchReady & Layout & Clean).
assert(Uc1:unpaired_releases_from Qz15.entry_call start (cut+1))
by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc1:saved_pair_words Qz15.entry_call start (cut+1))
by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(Tables:forall y,L y ->runtime_tables_owning y bs tx msg fence first owns /\
runtime_message_tables y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links y).
{ intros y ((R & Link) & _);exact(conj(proj1 R)(conj(runtime_subset y bs tx msg fence first _ owns (proj1 R) Sub)Link)). }
destruct(history_storage_motion input ctxt s0 k cut s bs pl rows n bo arr tx log buf msg fence first floor owns L
D At Uc1 Pc1 Front (proj1 Geo) After Bound Geo (fun z Pr G Time=>Fuel z Pr G ltac:(lia)) Query0 Journal Tables
Heads Light LaunchReady Regions Layout Clean)as(Packets & Buff & Writers & Motion & Steps).
assert(Every:forall x,live_history L s x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x).
{ intros x Hist On T;exact(protected_chains input ctxt s0 k s (cut+1) bs pl rows n bo arr tx log buf msg fence first L
D At (proj1 Geo) After (fun B=>Entry ltac:(lia)) Packets Steps x Hist On T). }
assert(Storage:forall a,payment_origin L s a cut ->exists frames,
storage_head bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a (x & Pr & On & T & Same & Hist).
destruct(proj1(proj1(Heads x Hist On T)))as(ev & rec & tail & root & stack & Exec & _ & Spill & _).
pose proof(proj1 Exec)as(E & Cur & _).
exists (cons (ev,rec) tail).
exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Same
(Every x Hist On T ev rec tail (conj E(conj Cur Spill)))). }
assert(Moves:forall last,live_history L s last ->cut<clock last ->history_relocations s (clock last-1)).
{ refine(inclusive_prefix_relocations input ctxt s0 k s cut bs pl rows n bo arr tx log buf msg fence first L
D Map At Uc Pc Front (proj1 Geo) After Fuel Buff Motion _).
intros x Pr On Time Hist.
destruct(proj1(proj2(Heads x Hist On ltac:(lia))))as(Full & Stack & Own0 & Order).
exact(conj Full(conj Stack(conj Own0(conj Order(Every x Hist On ltac:(lia)))))). }
refine(conj Heads(conj Every(conj Storage _))).
exact(fun sel=>origin_cache_clear s cut bs pl rows n bo arr tx log buf msg fence first L sel M Storage Moves). }
assert(Build:forall cut,lower<=cut ->payment_meter_origin s cut L ->
(writers_before bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) s lower (cut+1) ->(prior_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns) start s cut).
{ intros cut Le Fuel Dispatch.
destruct(Facts cut Le Fuel Dispatch)as(Heads & Every & Storage & Clear).
intros x Hist On T;split;[exact(Heads x Hist On T)|split;[exact(Every x Hist On T)|]].
exact(Limits cut Le Fuel Heads Every Storage Clear x Hist On T). }
pose proof(writer_induction bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Supply Build)as Derive.
split;[exact(Derive lower (N.le_refl _) Fuel0)|].
refine(Facts lower (N.le_refl _) Fuel0 (Derive (lower+1) ltac:(lia) _)).
intros x Past On Time;exact(Fuel0 x Past On ltac:(lia)).
Qed.
End Driver.
End Qz365f.

Module Qz3660.
Import Qz3555.
Import Qz3310.
Import Qz334a.
Import Qz3390 Qz334d.
Import Qz3212 Qz2ea4.
Import Qz3349.
Import Qz3348 Qza14.
Import Qz332e.
Import Qz32e3.
Import Qzf0f.
Import Qz3391.
Import Qz2b8e Qz3350.
Import Qz118b.
Import Qz3392 Qz317b Qz21cc Qz145a Qz33c7.
Import Qz316f.
Import Qz33d8.
Import Qz33d7 Qz33d6 Qz33c9 Qz33ca.
Import Qz3169.
Import Qz2bae.
Import Qz30e3 Qz3351.
Import Qz33db Qz32da.
Import Qz33da.
Import Qz33d5.
Import Qz33d4 Qz432.
Import Qz33d2.
Import Qz33d1.
Import Qz33d0.
Import Qz33ce Qz33cf.
Import Qz33cd.
Import Qz31d1 Qz33dc Qz1966.
Import Qz3353.
Import Qz3307 Qz2bb0.
Import Qz3354.
Import Qz3357.
Import Qz33dd Qz13fa.
Import Qz2bb2.
Import Qz2ba5.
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
Import SourceSemantics Parameters.
Import Qzd80 Qz1a70 Qz1f73 Qz2be Qzd77 Qzf1f Qzd Qzb Qz190f Qz150d Qz13e8 Qz45e Qz207 Qzd9f Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qzda3 Qz1d0 Qz2e75 Qz30f0 Qz33de Qz335e Qz3361 Qz2ea6 Qz2ea5 Qz3040 Qz32e0 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz312 Qz34c Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz7b0 Qz18b3.
Import Qz270b Qz3206 Qz33df Qz3215 Qz3216 Qzd7d Qz1847.
Import Qz3043 Qzd81.
Import Qz30e2.
Import Qz33e4 Qz206.
Import Qz315a Qz3306 Qz2b8d Qz9b.
Import Qz33e8 Qz33e5 Qz33e6 Qz33e7.
Import Qz14fd Qza12 Qz3302 Qz3301 Qz19b9 Qz81c.
Import Qz33eb Qz3403.
Import Qz3300.
Import Qz3303.
Import Qz331f.
Import Qz2ea1.
Import Qz340a Qz334d Qz31a3.
Import Qz3405 Qz3327 Qz819 Qz33d.
Import Qz340b.
Import Qz3423 Qz3422.
Import Qz342d.
Import Qz3436.
Import Qz3447.
Import Qz2bb1 Qz3358 Qz3310 Qz32fb.
Import Qz3360 Qzc46 Qz1a0.
Import Qz3305.
Import Qz2bc3 Qz2bc2 Qz3158 Qz2b8e Qz335c.
Import Qz338a Qz3362 Qz3217 Qz334f Qz338d Qz3448.
Import Qz338e.
Import Qz3173 Qz1cd5.
Import Qz2ef Qz1e3.
Import Qz26 Qz30c.
Import Qz32e1 Qz32e2 Qz30a1 Qz45f Qz13d6 Qzfc5 Qza0 Qz1c5b Qz2ec5 Qz2ec3 Qz309f Qzf58 Qz3067 Qz301e.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qzd77 Qzf1f Qz47c Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qza1 Qz3060 Qz31f3 Qz3043 Qz3217 Qz2eae Qz30e1 Qz31ec Qz3218 Qz3050 Qz3052 Qz2db5 Qz18bb Qz782 Qzf20 Qzf Qzd44 Qz15 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz32da.
Import Qz31a2.
Import Qz32e3 Qz208a Qz3067 Qz309f Qz1c5b Qz2ec2 Qz305f Qz1ae5 Qz30a1 Qz2ec7 Qz2ea5 Qz2dc Qz357 Qz1f71 Qz1b21 Qzeb Qz2ec5 Qz1b1f Qz13b8 Qz352 Qz1c01 Qz6f Qz274 Qz1e33.
Import Qz31a3 Qz31f0 Qz31f1 Qz3062 Qz1ba7 Qz2064 Qzf5c Qz1d0 Qzf4f.
Import Qz32e0 Qz33de Qz2ea6 Qz3216 Qz3213 Qz33e4 Qz33df Qz3212 Qz3206 Qz1847 Qz3040 Qz2ea1 Qzd7d Qz47d Qz33d Qz331c Qz36a.
Import Qz334e.
Import Qz3302 Qz32fb Qz2b8d Qz3300 Qz30e2 Qz3310.
Import BBCopy Qz30c.
Import Qz1e3 Qza0 Qz2faa.
Import Qz3348.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Import Qz338d Qz365f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Head.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes /\caller_table_links x) /\driver_stack_placed x.

(* Every step obligation of a head, from facts at the head alone. The meter
   above the cut comes from the descending induction, so the message may
   still be in flight. *)
Theorem ordinary_live_writers input ctxt s0 k (head:state 64 HostMemory.HostMemory) high:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start high ->saved_pair_words Qz15.entry_call start high ->
payment_seeds start high ->code start=guest_table ->reached Qz15.entry_call start driver head ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning head bs tx msg fence first owns ->receipt_root_query head msg owns ->
(root_structure (initial_frames head) ->target_stack head bs msg (initial_frames head)) ->
(forall child,active_child head child ->child_message_links head child msg) ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->balance_target_owned owns head ->
(high+1<=clock head ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)) ->
payment_meter_origin head high Live ->
input_nibble_order start pl ->under_output start driver head ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) reservation stop b len ->owns b len) ->
Live head ->covered_reads dir (w2n arr+128) (w2n tx) sel head ->cache_clear_of sel head ->
(forall p len,sel p len ->owns p len) ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
writers_at_head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high ->
(prior_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high) /\
(writers_before bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high high) /\
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
high<clock b ->payment_origin Live head a high ->Live a ->forall ep,evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->
(registered_heap ep bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes /\caller_table_links ep) ->
payment_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns ep high) /\
history_finish_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high.
Proof.
intros D start U0 P0 Seeds HeadCode Site Digit Sponge Low Floor PL Sub Bound Geo Journal Reg Query Initial Links Empty Mhead Own Room Target Entry HeadFuel
Nib Origin SubR Init Selected ClearHead Incl Sizes SupplyAt.
assert(M:mapped start)by exact(conj HeadCode(declaration_domain _ _ _ D)).
pose proof(proj1 Geo)as Before.
assert(After:w2n log+journal_bytes<=w2n tx)by(destruct Geo as(_ & A & B & C & _);lia).
assert(Arr:w2n arr+128<=w2n tx)by(destruct Geo as(_ & _ & _ & C & _);exact C).
assert(CatalogFloor:w2n arr+128<=floor)by(destruct Geo as(_ & _ & _ & _ & C);exact C).
assert(Balance:payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(payment_balance_key_frame input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head Qz33d.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY (Rx & Lx).
refine(history_publication_heap input ctxt s0 k high Qz33d.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qz33d.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
history_setter_cells).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY (Rx & Lx).
refine(history_publication_high input ctxt s0 k high Qz33d.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qz33d.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:under_output start Qz33d.finish_body en).
{ destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
exact(proj2(payment_code_publications input ctxt s0 k high Qz33d.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity) LocalOrigin
(reached_trans _ _ _ _ _ _ Site Here) Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
(* The read proof works at any earlier cutoff. Its callbacks require
    the post-state to be strictly above that cutoff. This lets a writer
    consume the incoming directory bound without using its own result. *)
assert(ReadParts:forall cut,high<=cut ->payment_meter_origin head cut Live ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,payment_origin Live head a cut ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,cache_clear_of sel head ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin Live head a (cut+1) ->cache_clear_of sel a) ->
(forall a,reached driver head frame_finish_select a ->creation_journal_names a log ->
payment_publications a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns frame_finish_select) /\
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel /\
history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:unpaired_releases_from Qz15.entry_call start cut)
by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:saved_pair_words Qz15.entry_call start cut)
by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(raised_transaction_cut _ _ _ Uc Pc)as(Uplus & Pplus).
assert(Sc:payment_seeds start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qz33d.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qz33d.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
history_setter_cells).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qz33d.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head frame_finish_select a ->creation_journal_names a log ->
payment_publications a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns frame_finish_select).
{ intros a Here Names.
refine(payment_code_publications input ctxt s0 k cut frame_finish_select a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl (fun p len S=>proj2(Sizes p len S))
Every (ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
start head cut Site (proj1(proj2(proj2(proj2(proj2(Sc cut (N.le_refl _)))))))
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qz33d.finish_body en ->creation_journal_names en log ->
forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->contained_word b len p ->
history_code_accounts Qz33d.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qz33d.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site Here) Room
b len p (Incl b len Pick) Cell0 L).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M (Qz45f.declaration_base _ _ _ D) Site ltac:(lia) ltac:(lia) ltac:(lia) Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre & Past & On & Tick & Same & Hist).
destruct(Heads pre Hist On Tick)as((Bank & Keys) & _).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank
(payment_active_key bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:covered_reads dir (w2n arr+128) (w2n tx) owns a).
{ exact(covered_incl a dir (w2n arr+128) (w2n tx) sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut (N.le_refl _))as(_ & _ & _ & _ & _ & _ & Layout0 & Clean0).
refine(light_inputs_sound bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind
_).
exact(timed_rows_at_cleanup bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm
(prepare_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a b ep cut stop sel OwnedReads ltac:(lia) Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords
(fun en z result child0 rec parent prev EntryE =>
history_replay_event bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev
OriginA LiveA Heads Every Epi Kind EntryE)
(creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites
(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S)))) Incl
Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind
(actual_child_path a ep Done Epi Kind) Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites (fun p len S=>proj1(proj2(Sizes p len S))) Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Incl Site Bound Geo Heads
(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo (N.le_trans _ _ _ Sponge Low) Query Empty Heads
(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub (proj1 M) Fuel (proj1(proj2(proj2(proj2(proj2(Sc cut (N.le_refl _))))))) Heads Incl (fun p len S=>proj2(Sizes p len S)) Stored (ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Uc Pc Site (N.le_trans _ _ _ Sponge PL) CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
exact(conj PublishSites(conj LocalFinish Reads)). }

assert(ReadAt:forall cut,high<=cut ->payment_meter_origin head cut Live ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,payment_origin Live head a cut ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,cache_clear_of sel head ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,payment_origin Live head a cut ->cache_clear_of sel a) ->
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel /\
forall x,live_history Live head x ->enters_loop frame_guard x=true ->cut+1<=clock x ->
covered_reads dir (w2n arr+128) (w2n tx) sel x).
{ intros cut Le Fuel0 Heads0 Every Stored ClearCache.
destruct(ReadParts cut Le Fuel0 Heads0 Every Stored
(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a (previous_payment_origin _ _ _ _ O)))as(_ & Finish & Reads).
split;[exact Finish|].
intros x Hist On T.
exact(history_live_limit Live head dir (w2n tx) cut (w2n arr+128) sel Mhead Selected
(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads) x Hist On ltac:(lia)). }
pose proof(inflight_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high
D U0 P0 Seeds HeadCode Site Digit Sponge Low Floor PL Sub Bound Geo Journal Reg Query Initial Links Empty Mhead Own Room Target Balance Entry HeadFuel)as Build.
destruct Build as(Dispatch & Heads & Every & Stored & ClearCache);[|exact SupplyAt|].
{ intros cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T.
destruct(ReadAt cut Le Fuel0 Heads0 Every Stored ClearCache)as(_ & Reads).
pose proof(Reads x Hist On T)as Read.
split;[exact(covered_incl x dir (w2n arr+128) (w2n tx) sel owns Incl Read)|].
exists sel;split;[exact Read|split;[|exact Incl]].
exact(ClearCache sel ClearHead Sizes x
(ex_intro _ x(conj(history_linked _ _ _ Hist)(conj On(conj T(conj eq_refl Hist)))))). }
destruct(ReadAt high (N.le_refl _) HeadFuel Heads Every Stored ClearCache)as(LocalFinish & Reads).
split.
{ intros x H O T;refine(conj(Heads x H O T)(conj(Every x H O T)_)).
pose proof(Reads x H O T)as Read.
split;[exact(covered_incl x dir (w2n arr+128) (w2n tx) sel owns Incl Read)|].
exists sel;split;[exact Read|split;[|exact Incl]].
exact(ClearCache sel ClearHead Sizes x
(ex_intro _ x(conj(history_linked _ _ _ H)(conj O(conj T(conj eq_refl H)))))). }
split;[exact Dispatch|split].
- intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
refine(proj2(LocalFinish a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre & Past & On & Tick & Same & Hist).
exact(covered_same _ _ _ _ pre a Same (Reads pre Hist On Tick)).
- intros a b AtFinish Done E Cost (pre & Prefix & On & Time & Frame & Past) _ ep Epi TimeEp frames Storage.
exact(history_limit_same pre a dir _ Frame (covered_limit _ _ _ _ _ (Reads pre Past On Time))).
Qed.
End Head.
End Qz3660.

Module Qz3661.
Import Qz3215 Qz3302 Qz3300 Qz3310 Qz30e2.
Import Qz35bd.
Import Qzd7d Qzd80.
Import Qz3539 Qz338d Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz365d Qz35fb Qz359e Qz338d.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz365e Qz3660 Qz3541 Qz353f Qz353b Qz353c Qz3206 Qz1847.
Section Head.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes /\caller_table_links x) /\driver_stack_placed x.

Theorem ordinary_live_entry input ctxt s0 k (head:state 64 HostMemory.HostMemory) high:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start high ->saved_pair_words Qz15.entry_call start high ->
payment_seeds start high ->code start=guest_table ->reached Qz15.entry_call start driver head ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning head bs tx msg fence first owns ->receipt_root_query head msg owns ->
(root_structure (initial_frames head) ->target_stack head bs msg (initial_frames head)) ->
(forall child,active_child head child ->child_message_links head child msg) ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->balance_target_owned owns head ->
(protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)) ->
payment_meter_origin head high Live ->
input_nibble_order start pl ->under_output start driver head ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) reservation stop b len ->owns b len) ->
Live head ->covered_reads dir (w2n arr+128) (w2n tx) sel head ->cache_clear_of sel head ->
(forall p len,sel p len ->owns p len) ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->high<clock x ->
forall Inv,ordinary_storage_entry start head x bs pl rows n bo arr tx log buf dir msg fence first owns Inv.
Proof.
intros D start U P Seeds Cstart At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 Fuel Nib Under SubR Init Cover ClearSel Incl Sizes last Prefix On Tick Inv.
assert(Uy:unpaired_releases_from Qz15.entry_call start(high))
by(intros p0 s1 f args b ls sh A B C E T G;exact(U p0 s1 f args b ls sh A B C E ltac:(lia)G)).
assert(Py:saved_pair_words Qz15.entry_call start(high))
by(intros tag s1 sc fr A T B C;exact(P tag s1 sc fr A ltac:(lia)B C)).
assert(Balance:payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns head(high)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(payment_balance_key_frame input ctxt s0 k(high)bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a u op D Uy Py H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _ (conj Code(declaration_domain _ _ _ D):mapped start) At)as Mapped0.
assert(Handlers:writers_at_head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)).
{ refine(history_handler_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)Mapped0
(history_tstore_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D
(conj Code(declaration_domain _ _ _ D)) At eq_refl SubR H17 H8 H9
(history_log_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)D
(conj Code(declaration_domain _ _ _ D)) At Uy Py
(history_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D
Under Uy Py Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(ordinary_live_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns sel input ctxt s0 k head(high)
D Uy Py (fun h B=>Seeds h ltac:(lia)) Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 (fun _=>H19)
Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Prior & Dispatch & Inputs & Restore).
(* The heap is needed only strictly above the popping step, so the finish
    steps used for it all end strictly above this cut. *)
destruct(raised_transaction_cut _ _ _ Uy Py)as(Uz & Pz).
assert(Keep:forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->high+1<=clock x ->
live_history Live head x /\ (registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation(w2n stop-w2n reservation) /\caller_table_links x) /\driver_stack_placed x).
{ intros x0 Px Ox Tx.
refine((ordinary_inflight_live bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns input ctxt s0 k head(high+1)
D Uz Pz (fun h B=>Seeds h ltac:(lia)) Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _ (fun _=>H19)
_ _ Nib Under SubR Init _ _ x0 Px Ox Tx)).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(previous_payment_origin _ _ _ _ O)
Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(previous_payment_origin _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr & St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(previous_payment_origin _ _ _ _ O)La ep Epi ltac:(lia)). }
destruct(Keep last Prefix On ltac:(lia))as(H & L).
destruct(Prior last H On ltac:(lia))as((Bank & Pack & Target & Journal) & Store & _ & Read).
exact(conj(conj Bank(conj Pack(conj Target(fun Pr _=>Journal Pr L))))(conj Store(conj H11 Read))).
Qed.
End Head.
End Qz3661.

Module Qz3662.
Import Qz18b7 Qz34f4.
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
Import SourceSemantics Parameters.
Import panLang.
Import Qz80b Qz12c Qzd9f Qz2df Qz81c Qz3051 Qz3050 Qz3052 Qz2db5 Qz782 Qzf Qz819 Qz352.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz365b.
Lemma ordinary_target_seed {F}(s:state 64 F) bs msg (owns:word 64->N->Prop):
(forall ev,active_child s ev ->gas_cell s ev 112=Word msg) ->
((exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\gas_cell s msg 32=Word ptr) \/
(exists key,gas_cell s msg 32=Word key /\aligned 3 key=true /\w2n msg+176<=w2n key /\owned_query 20 owns key)) ->
w2n msg+40<=scratchStart ->
owns (n2w 88:word 64)(w2n bs+80-88) ->
receipt_root_query s msg owns /\
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) /\
balance_target_owned owns s.
Proof.
intros Ptr [(key & Low & High & Name)|(key & Name & A & Beyond & Query)] Fit Area.
2:{ split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intro Root;exact(target_stack_seed (initial_frames s) bs msg Root Ptr (ex_intro _ key(conj Name(conj A Beyond)))).
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))). }
assert(Query:owned_query 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a (j & J & ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold contained_word;rewrite(query_cell_address key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intros(e & r & E & R & Tag) ev rec tail (X & Y & Ch).
rewrite E in X;injection X as <-;rewrite R in Y;injection Y as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root (initial_frames s) e r Tag))as Eq.
injection Eq as ->.
apply target_frames_cons;split.
+ left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+ intros [|i pre] p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
Import Qz35bd.
Import Qzd7d Qzd80.
Import Qz3539 Qz338d Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz365d Qz35fb Qz359e Qz338d.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3541 Qz353f Qz353b Qz353c Qz3206 Qz1847.
Import Qz35c1 Qz3301 Qz19b9 Qz14fd Qza12 Qz3595 Qz2b8d Qz35be Qz360b Qz19b5 Qz19b1 Qz3302.
Import Qz3661 Qz3310 Qz3303 Qz2ba5 Qz3552.
Section Driver.
Variables (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Definition ordinary_reservation_inputs (start s:S) :=
history_read_limit s dir (w2n tx) /\message_warm_order s msg /\
caller_table_links (initial_frames s) /\cache_read_layout s dir /\
(forall ev,active_child s ev ->gas_cell s ev 112=Word msg /\child_message_links s ev msg /\cell_nat s ev 16=0) /\
driver_target s bs tx msg fence first /\
protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames s) /\
ordinary_range_roots start (lower+1) /\ordinary_range_debits start (lower+1).

Theorem reserved_active_heads input ctxt s0 k (s t:S) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start driver s ->under_output start driver s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->w2n(block_key_address bs)+64<=w2n arr+128 ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_reservation_inputs start s ->
exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) /\
GW start wide s /\
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct Init as(Limit & Warm & Links & Cache & Fields & Dest & Entry & Roots & Due).
destruct(history_reservation_seed s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(proj1 Live) Limit Warm (proj2(proj2(proj2(proj2 Bounds)))))as(hp & parts & records & zones & index & Hptr & Max & Frozen & Group & Span).
set(base:=fun b len=>owns b len \/ (directory_read_piece s hp dir parts records zones b len \/instance_segments index b len)).
destruct(reserve_driver_target s bs tx msg fence first base Group Dest)as(wide & Wide & Incl & TargetSeed).
assert(Cover:covered_reads dir (w2n arr+128) (w2n tx) wide s).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(Incl b len (or_intror Q))(Span b len Q)). }
assert(W:GW start wide s)by exact(conj(conj Wide(proj2(proj1 Live)))(proj2 Live)).
assert(Base:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len)
by(intros b len R;apply Incl;left;exact(Protect b len R)).
pose proof Wide as(h & _ & _ & _ & _ & _ & Hi & BT & _ & _ & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bds).
change(w2n heap_limit)with scratchStart in Hi.
assert(Area:wide (n2w 88:word 64)(w2n bs+80-88)).
{ apply Base;left;left;left;right;right;right;right;right;split;reflexivity. }
destruct(ordinary_target_seed s bs msg wide (fun e E=>proj1(Fields e E)) TargetSeed ltac:(lia) Area)
as(QueryW & Initial & Target).
assert(Stack:driver_stack_placed (initial_frames s)).
{ destruct(proj1(proj1 Entry))as(ev & rec & tail & root & stack & (Start & _ & e & r & Act & C & Fr & Lo & Hi0 & _) & _).
pose proof Start as(A' & C' & _).
unfold active_child in Act,A';rewrite Act in A';injection A' as <-.
rewrite C in C';injection C' as <-.
exists e,r;exact(conj Fr(conj Lo(conj Hi0 Start))). }
set(sel:=selected_cache_reads s (w2n tx) wide).
pose proof(select_cache_reads s dir (w2n arr+128) (w2n tx) wide Cover Cache)as Selected.
assert(Sizes:forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx).
{ intros p len Z;destruct(Bds p len (proj1 Z))as(Lp & Sz & _).
exact(conj Lp(conj Sz(proj1(proj2 Z)))). }
exists wide;refine(conj (fun b len Own=>Incl b len (or_introl Own))(conj Base(conj W _))).
refine(ordinary_meter_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s0 k input ctxt s t rv
D M At U P Run Cut W _ Roots Due).
intros x H O T Fuel.
pose proof Bounds as(BL & LB & BA & AT & AF).
set(cut:=clock x-1).
assert(Le:lower<=cut)by(unfold cut;lia).
assert(Up:unpaired_releases_from Qz15.entry_call start cut)
by(intros p y f args b ls sh C0 S0 A0 E B0;exact(U p y f args b ls sh C0 S0 A0 E ltac:(lia))).
assert(Sp:saved_pair_words Qz15.entry_call start cut)
by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
refine(ordinary_live_entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide sel
input ctxt s0 k s cut D Up Sp (fun high Le0=>Seeds high ltac:(lia)) (proj1 M) At Digit Sponge Low ltac:(lia) ltac:(lia)
(fun b len R=>Base b len(or_introl R)) Bound Bounds Journal Wide QueryW Initial
(fun e E=>proj1(proj2(Fields e E))) (fun e E=>proj2(proj2(Fields e E))) Map
(Base _ _ (or_intror(conj eq_refl eq_refl))) Room Target Entry (Fuel _) Nib Out Base
(conj(conj(proj1 W)(caller_table_links_frame (initial_frames s) s eq_refl Links))
(registered_stack_frame (initial_frames s) s eq_refl Stack)) Selected
(selected_cache_clear s (w2n tx) wide) (fun b len R=>proj1 R) Sizes
x (history_linked _ _ _ H) O ltac:(unfold cut;lia) _).
Qed.

Theorem ordinary_reserved_return input ctxt s0 k (s t:S) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start driver s ->under_output start driver s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->w2n(block_key_address bs)+64<=w2n arr+128 ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~settled_root_entry s ->~matched_empty_root s ->ordinary_reservation_inputs start s) ->
(forall wide:word 64->N->Prop,
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(~settled_root_entry s /\~matched_empty_root s))as[(A & B)|Skip].
2:{ refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Room s t rv Map Live _ Run Cut).
intros A B;exact(False_rect _ (Skip(conj A B))). }
destruct(reserved_active_heads input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut (Init A B))
as(wide & _ & Base & W & Heads).
refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Base _ _ (or_intror(conj eq_refl eq_refl))) Room s t rv Map W _ Run Cut).
intros _ _;exact(Sites wide Base Heads).
Qed.
End Driver.
End Qz3662.

Module Qz3663.
Import Qz2d8e.
Import Qzd44 Qz1bef Qz192c.
Import Qz2d8c Qzdde.
Import Qzf20 Qz81c.
Import Qz2d99 Qz2da4 Qz2d9b Qza0 Qz190f Qz1e8d Qzd6c Qz2d95 Qz2d98 Qz2d94.
Import Qz2da5 Qz190a Qz1905 Qz18c6 Qz2041 Qza1.
Import panLang.
Import Qz2da6 Qz2dc5.
Import Qz2d8d Qz96 Qz12c.
Import string.
Import mlstring.
Import Qzb.
Import Qz18c4 Qz2d97.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d96 Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz190e Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18c8 Qz18e7 Qz26 Qz18d2.
Import Qz2004 Qz2d8b Qz2dc6.
Import Qz2dc7.
(* Isolate the deployment half of creation_updates_sound. The cache proof
   consumes this seed before any process_create_message updates. *)
Theorem deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first (base:word 64->N->Prop) (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len /\contained_word b len a) ->
forall en mid val packet stop,let owns:=add_interval base packet stop in
creation_deploy_operand en bs tx msg fence first owns ->creation_cold_rows en tx fence ->
creation_journal_names en log ->empty_creation en msg fence ->gas_cell en msg 24=Word(n2w 0) ->
creation_placement en msg ->message_sender_region en bs tx msg fence first ->
wrapper_packet_origin start lower (function_body guestFn_account_deployable) en msg packet ->
reached Qz15.entry_call start (function_body guestFn_account_deployable) en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
creation_journal_seed mid bs tx log msg fence first owns /\
(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Low Included Covered en mid val packet stop owns (KeyRegion & Target) InitialStorage InitialNames Env Zero Loc SenderSeed Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct KeyRegion as(key & previous & Addr & Gr0 & Q0).
destruct(sender_and_operand en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)
as(extra & sender & Gr & Operand & SenderCell & SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [->|[->|[Field|[->| ->]]]];[lia|lia|exact(environment_word_bounds en msg fence a (proj1 Env) Field)|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:creation_cold_rows mid tx fence /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _ (ex_intro _ key(conj Addr Operand)) _ (conj Gr (proj2 Init)) InitialStorage).
{ intros b len [B|B];left;[left;now apply Included|now right]. }
split.
{ apply(deployable_read_setters en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen (path_mapped _ _ _ _ M Root)).
- intros b len [B|B];left;[left;now apply Included|now right].
- intros a [W|Fields].
+ destruct(Covered a W)as(b & len & R & C);exists b,len;split;[left;now left|exact C].
+ exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet (w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
destruct Broad as(AfterStorage & (Final & Cat) & Keep);split;[|intros a W;exact(Keep a(or_introl W))];split.
2:{ split;[|split;[apply(empty_creation_frame en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(creation_placement_keep en mid msg (Keep _ (or_intror(or_introl eq_refl))) Loc)|];exists sender,wide;split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(creation_journal_run (function_body guestFn_account_deployable) en mid _ log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold gas_cell;rewrite(Keep _ (or_intror(or_introl eq_refl)));exact(Target key Addr).
Qed.
End Qz3663.

Module Qz3664.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cd5 Qz1f0b Qz1cdf Qz30f0 Qzd81 Qzf20.

Import Qz20f7 Qz257 Qz258 Qzb Qz345 ProtectedGlobal Qz1570 Qz1e Qz12c Qz1210 Qz45e.
Import pan_commonProps.


Import Qz3591 Qz1574 Qz1575.
Import list.


Import Qz3592 Qz3594 Qzdff Qz1d0 Qza0 Qz2ef.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3595 Qz30e8 Qz3126 Qz3124 Qzd80 Qzd77 Qzd8c Qzd7d Qzdfe Qz2e75 Qzd6c.


Import Qz1ac2.
Import Qz35a4 Qz30f Qza1 Qz9b.
Section Cache.
Variables (start:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Lemma exit_heap (s:S):P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & h & _ & _ & _ & H & A & L & _).
exists h;auto.
Qed.

Lemma exit_transfer (s t:S) hp: mapped s ->table_heap_frame s t hp hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Proof.
intros _ Frame W (w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Tables as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(live_placed_at_open s t bs hp hp w q Frame ltac:(lia) W L Placed)as(NewQ & PQ).
exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(owning_heap_frame s t bs tx msg fence first _ hp hp Tables Frame)))))))).
Qed.

Lemma exit_move (s t:S):mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Proof.
intros M E D B Live;destruct(exit_heap s Live)as(h & H & A & L).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
refine(exit_transfer s t h M _ _ Live);[constructor|now rewrite Gl].
all:try assumption;try now rewrite Gl.
- unfold heap_ptr_at;now rewrite Gl.
- exact(conj(N.le_refl _)L).
- intros;now rewrite Mem.
Qed.

Lemma exit_ev (s:S) val:mapped s ->P s ->P(set_global(strlit "ev")val s).
Proof.
intros M Live;destruct(exit_heap s Live)as(h & H & A & L).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")val s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(exit_transfer s _ h M);[|apply Names;discriminate|exact Live].
constructor;[exact H|unfold heap_ptr_at;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)L)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
End Cache.
End Qz3664.

Module Qz3665.
Import Qz12c Qz186a.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2d90 Qz18c4 Qz2041 Qz2d8f Qz1758 Qz1d1 Qzdaa Qz34d Qz350 Qz86f Qz34c Qzc58 Qz7ce Qz18d7 Qz785 Qz489 Qza1 Qza0 Qz505 Qz1e Qz15 Qz2ef Qz1e3 Qz1d0 Qz1dd Qz30f Qz487 Qz488 Qz483 Qz136 Qz377 Qz1a0 Qz9b Qzdfe Qzf Qzd Qzb Qz1e2 Qza14 Qz1d6 Qzd2 Qz344 Qz348 Qzb0 Qz2c4.
Open Scope N_scope.

Import HostMemory.
Import Qz3664 Qz3595 Qzd9f Qz2044 Qz2043 Qz257 Qz1cd1 Qz170b Qz1a84 Qz96.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_create_finish).
Local Opaque evaluate guest_table guestAst.
Section Deposit.
Variables (start s:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun x=>process_cache_exit start x bs arr tx msg fence first packet).
Local Abbreviation ws:=(fun x:S=>FLOOKUP(globals x)(strlit "ws")).

(* During fee charging the table frames expose only the block and
   transaction pointers. Remember the state with the original witness
   pointer and recover that pointer at the two control-flow boundaries. *)
















End Deposit.
End Qz3665.

Module Qz3666.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz159f Qzd9f Qz136 Qz96 Qz18e1 Qz18bb Qzf20 Qzdfe Qz1a0 Qz1d0 Qz1dd Qz2ef Qz1e3 Qz1e Qz15 Qzd Qzf Qz2e9 Qz49f Qz95a Qz1e2 Qz483 Qz362 Qz258 Qz257 ProtectedGlobal Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import HostMemory.
Import Qz203f Qz30e8 Qz3595 Qz35a4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma cleanup_keeps_workspace {F}(s t:state 64 F) f args p ls rt r:
mapped s ->creation_cleanup f ->Qz1d0.entry_call s f args p ls rt ->
let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Names Enter en Run.
refine(full_globals_sound _ _ (preserves_key_sound _ 4) p _ en t _ (proj1 M) Run).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s (strlit "refill_frame_state_gas") vs [] _ One p ls rt (proj1 M) Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s (strlit "frame_halt") vs [(strlit "err",One)] _ One p ls rt (proj1 M) Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
Qed.
End Qz3666.

Module Qz3667.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz203f Qz34d Qz1d0 Qz1dd Qzd Qzf Qz12dc Qz258 Qz3bb Qzde3 Qzd9f Qzc4 Qz9c Qz1e Qz15 Qz1e3 Qz2ef Qzdfe Qz1a0 Qz136 Qz9b Qz159f Qz487 Qz483 Qz96 Qz377 Qz16f2 Qz3ba ProtectedGlobal Qzb.
Open Scope N_scope.

Import Qz18d7 Qz489 Qz17cf Qz785 Qza1 Qza0 Qz30f Qz488.
Import Qz2041 Qz3666.
Import Qz2040.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s /\active_child s child.
Hypotheses (M:mapped start)(Fr:frame_record child)(Empty:global_word start(strlit "evm_empty")).
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->
calls_here q f args ->forall s p ls rt r z,reached root start q s ->P s ->active_child s child ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\has_word s(strlit "msg")message) ->
Qz1d0.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->
finish_or_error r ->P z.

Lemma workspace_deposit_invocation q f args:List.In f deposit_calls ->calls_here q f args ->
forall s p ls rt r z,reached root start q s ->live s ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\has_word s(strlit "msg")message) ->
Qz1d0.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->live z.
Proof.
intros Member Here s p ls rt r z At (Ps & Act) Named Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[|exact(active_after_deposit_call s z f args p ls rt child r (proj1 Ms)Member Enter Act Run)].
destruct(decide(f=strlit "create_finish" \/f=strlit "state_restore"))as[Exp|Other].
- exact(calls q f args Exp Here s p ls rt r z At Ps Act Named Enter Run Flow).
- assert(Helper:creation_cleanup f).
{ unfold creation_cleanup;cbn in Member;intuition congruence. }
destruct(heap s Ps)as(h & Hp & Al & Max).
destruct(creation_cleanup_frame s z f args p ls rt child r Ms Helper Enter Fr Act Run Flow h Hp Max Al)as(H & A & I).
exact(transfer (set_locals ls(dec_clock s)) z h Ms H (cleanup_keeps_workspace s z f args p ls rt r Ms Helper Enter Run) (same s (set_locals ls(dec_clock s)) eq_refl Ps)).
Qed.
Lemma workspace_deposit_plain f args:f<>strlit "create_finish" ->List.In f deposit_calls ->preserves_phrase root start live(discard_call f args).
Proof.
intros NotFinish Member;refine(mapped_invariant_check root start live (fun _=>false)(fun g=>bool_decide(g=f)) _ M _ _ _ _).
- intros s t Ms E D B (Ps & A);split;[exact(move s t Ms E D B Ps)|unfold active_child;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(workspace_deposit_invocation q f es Member Here s p ls rt r z At Live ltac:(contradiction) Enter E Flow).
- cbn [discard_call invariant_check local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma workspace_deposit_store q:(q=empty_result_store \/q=zero_result_store) ->preserves_phrase root start live q.
Proof.
intros Kind s r t At (Ps & Ev) E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h & H & A & Max).
destruct(placed_result_store s t q child h r Ms Ev Fr (reached_global_word _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm & G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|exact Ps]|unfold active_child;now rewrite G].
Qed.
Theorem workspace_placed_deposit_catch:forall s r t,reached root start deposit_catch_call s ->live s ->has_word s(strlit "msg")message ->
evaluate(deposit_catch_call,s)=(r,t) ->launch_flow r ->live t.
Proof.
assert(SameLive:forall s t,state_frame t=state_frame s ->live s ->live t).
{ intros s t E (Ps & A);split;[exact(same s t E Ps)|].
change(active_child(state_frame t)child);rewrite E;exact A. }
unfold deposit_catch_call;apply(scoped_handled_call root start live SameLive (fun s=>has_word s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(workspace_deposit_invocation deposit_catch_call (strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl) s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply preserves_seq.
+ apply workspace_deposit_plain;[discriminate|cbn;tauto].
+ apply workspace_deposit_plain;[discriminate|cbn;tauto].
+ apply workspace_deposit_plain;[discriminate|cbn;tauto].
+ apply workspace_deposit_store;now left.
+ apply workspace_deposit_store;now right.
Qed.
End Catch.
End Qz3667.

Module Qz3668.
Import Qz12c Qz186a.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2d90 Qz18c4 Qz2041 Qz2d8f Qz1758 Qz1d1 Qzdaa Qz34d Qz350 Qz86f Qz34c Qzc58 Qz7ce Qz18d7 Qz785 Qz489 Qza1 Qza0 Qz505 Qz1e Qz15 Qz2ef Qz1e3 Qz1d0 Qz1dd Qz30f Qz487 Qz488 Qz483 Qz136 Qz377 Qz1a0 Qz9b Qzdfe Qzf Qzd Qzb Qz1e2 Qza14 Qz1d6 Qzd2 Qz344 Qz348 Qzb0 Qz2c4.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(child_binding(strlit "process_message"))[strlit "msg"]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]creation_child_tail).
Proof. reflexivity. Qed.

Import HostMemory.
Import SourceSemantics.
Import Qz3664 Qz3595 Qz3667 Qz2d92 Qz7ca Qzd9f Qz12dc Qz26.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guestAst evaluate guest_table creation_child_tail deposit_catch_call.
Section Return.
Variables (start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.

(* The handler and the deposit run after this particular child returned.
   Calls from descendants inside process_message need their own journal. *)
Definition returned_creation_site (q:prog 64)(x:S):=
exists s ls rt fr mid,
caller_path(child_binding(strlit "process_message"))create_route s root entry /\
reached root entry create_route s /\
Qz1d0.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt /\
let call:=set_locals ls(dec_clock s)in
has_word call(strlit "msg")msg /\
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) /\
lower<=clock mid /\P mid /\
reached creation_child_tail (set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid)) q x.

Definition creation_exit_steps:=
(forall s ls rt fr mid,caller_path(child_binding(strlit "process_message"))create_route s root entry ->
reached root entry create_route s ->Qz1d0.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s) in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) ->
lower<=clock mid ->P mid) /\
(forall q args s p ls rt r z,calls_here q(strlit "state_restore")args ->
reached root entry q s ->returned_creation_site q s ->P s ->Qz1d0.entry_call s(strlit "state_restore")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->lower<=clock z ->P z) /\
(forall q args s p ls rt r z child,has_word(set_locals ls(dec_clock s))(strlit "msg")msg ->
calls_here q(strlit "create_finish")args ->reached root entry q s ->returned_creation_site q s ->P s ->
active_child s child ->frame_record child ->
Qz1d0.entry_call s(strlit "create_finish")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->lower<=clock z ->P z).

End Return.
Local Abbreviation root:=creation_body.
Import Parameters.
Theorem creation_packet_exit (start:S) lower entry last v bs arr tx msg fence first packet:
mapped start ->base_addr start=n2w sourceBase ->global_word entry(strlit "evm_empty") ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start root entry ->
evaluate(root,entry)=(Some(panSem.Return v),last) ->lower<=clock last ->
has_word entry(strlit "msg")msg ->creation_exit_steps start entry lower bs arr tx msg fence first packet ->process_cache_exit start last bs arr tx msg fence first packet.
Proof.
intros Map Base Empty U Saved Root Run Cut Msg (Process & Restore & Finish).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(same:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t;exact(process_exit_frame start s t bs arr tx msg fence first packet). }
pose proof(exit_move start bs arr tx msg fence first packet)as Move.
assert(Timed:forall p a r z,reached root entry p a ->evaluate(p,a)=(r,z) ->lower<=clock z).
{ intros p a r z V E;pose proof(reached_return_time _ _ _ _ V)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
destruct(checked_prefix_path _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s & end_ & Path & At & Slots & Eval).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Eval)as(u & FinalEval & Close);rewrite Run in FinalEval;injection FinalEval as <-.
destruct(returning_binding_state _ _ _ _ _ root entry s end_ v At Eval)as(vs & p & ls & rt & val & mid & last_ & Args & Look & Inside & Child & InTail & Tail & End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)process_decl Look)as ->.
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr & ->).
pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:Qz1d0.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:has_word(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:has_word s(strlit "msg")msg)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look];reflexivity. }
pose proof(Timed _ _ _ _ Inside Child)as Time.
pose proof(Process s ls rt fr mid Path At Enter MsgCall Child Time)as B.
assert(Fr:frame_record fr).
{ refine(Qz9eb.wrapper_frame_record start _ mid _ fr lower Map _
_ _ (or_introl eq_refl) (reached_trans _ _ _ _ _ _ Root Inside) Child Time).
- exact Base.
- intros a x f args b lm sh Ok Hit Here Ent High Arena;exact(U a x f args b lm sh Ok Hit Here Ent ltac:(lia) Arena).
- intros tag x scratch frame Hit High Sx A;exact(Saved tag x scratch frame Hit ltac:(lia) Sx A). }
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Name:has_word en(strlit "child")fr)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:has_word en(strlit "msg")msg).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots (strlit "msg") (or_introl eq_refl));exact Msg. }
assert(TailSite:forall q x,reached creation_child_tail en q x ->
returned_creation_site start entry lower bs arr tx msg fence first packet q x).
{ intros q x Hit;exists s,ls,rt,fr,mid.
exact(conj Path(conj At(conj Enter(conj MsgCall(conj Child(conj Time(conj B Hit))))))). }
pose proof(path_mapped _ _ _ _ M InTail)as Me.
assert(RestoreAt:forall q args,calls_here q(strlit "state_restore")args ->
preserves_invocation creation_child_tail en P q(strlit "state_restore")args).
{ intros q args Here x p0 ls0 rt0 r z Hit Ps Ent E Flow.
pose proof(reached_trans _ _ _ _ _ _ InTail Hit)as V.
exact(Restore q args x p0 ls0 rt0 r z Here V (TailSite q x Hit) Ps Ent E Flow
(Timed _ _ _ _ (entry_reached _ _ _ _ _ _ _ _ _ V Here Ent) E)). }
assert(Discard:preserves_phrase creation_child_tail en P restore_snapshot).
{ unfold restore_snapshot.
refine(mapped_invariant_check creation_child_tail en P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore")) _ Me Move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(RestoreAt q es Here).
- cbn[discard_call invariant_check local_destination];apply bool_decide_spec;reflexivity. }
assert(Catch:forall x r out,reached creation_child_tail en deposit_catch_call x ->
P x /\Qzd9f.active_child x fr ->has_word x(strlit "msg")msg ->
evaluate(deposit_catch_call,x)=(r,out) ->launch_flow r ->P out /\Qzd9f.active_child out fr).
{ apply workspace_placed_deposit_catch;[exact Me|exact Fr|exact(reached_global_word _ _ _ _ _ InTail Empty)|exact same|exact Move|
exact(exit_heap start bs arr tx msg fence first packet)|exact(exit_transfer start bs arr tx msg fence first packet)|].
intros q f es [->| ->] Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- pose proof(reached_trans _ _ _ _ _ _ InTail Visit)as V.
destruct(Origin eq_refl)as(-> & Bound).
exact(Finish q _ u p ls0 rt0 r outstate fr (finish_message_entry u p ls0 rt0 msg (path_code _ _ (proj1 M)_ _ V) Bound Enter0)
Here V (TailSite q u Visit) Previous Active Fr Enter0 Exec Flow (Timed _ _ _ _ (entry_reached _ _ _ _ _ _ _ _ _ V Here Enter0) Exec)).
- exact(RestoreAt q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(placed_creation_tail creation_child_tail en P fr msg Me same (exit_ev start bs arr tx msg fence first packet) Catch
Discard
en _ last_ (reached_root _ _) (conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Qz3668.

Module Qz3669.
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
Import panLang.
Import Qzd80 Qz18b7 Qz1a7b Qzd77 Qz12c Qzd Qzb Qzd7d Qz1e Qz7b2 Qz2ef Qz81c Qz1d0 Qza14 Qza0 Qzf0f Qz1a83 Qz1a8b Qz1a91 Qz18bb Qz18c0 Qz2d9e Qz1a7c Qz18d2 Qz165c Qze18 Qz7f8 Qzf20 Qz848 Qz1a0 Qz89e Qz18b3.
Open Scope N_scope.

Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Abbreviation insert:=(function_body guestFn_htab_set).
Local Abbreviation del:=(function_body guestFn_htab_del).
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64)
(owns:word64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).






End Replay.
End Qz3669.

Module Qz366a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz18b7 Qzd77 Qzd Qzd7d Qz17d2 Qz483 Qz1e Qz34d Qz2ef Qz95a Qz30f Qz1d0 Qz3669 Qz18bb Qz18c0 Qzf Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qz3599 Qz3595 Qz1935 Qz190f Qza0 Qz1e3 Qz489.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Opaque evaluate guest_table guestAst.

Definition creation_undo_rows (s:S) bs arr tx msg fence first:=
caller_table_links s /\exists log0,cache_journal_clear s bs arr tx log0 /\
exists pl rows n bo buf address floor,creation_journal_bounds bs tx log0 bo arr floor /\
floored_live s bs pl rows n bo arr tx first log0(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).

Theorem creation_undo_cache (start s z:S) bs arr tx msg fence first packet args body ls rt r:
mapped s ->Qz1d0.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
process_cache_exit start s bs arr tx msg fence first packet ->
(forall rv,body=undo ->evaluate(undo,call)=(Some(panSem.Return rv),z) ->
FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
creation_undo_rows call bs arr tx msg fence first) ->
process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Ms Enter call Ev Flow Cache Rows.
pose proof(process_exit_frame start s call bs arr tx msg fence first packet eq_refl Cache)as Live.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
exact(process_exit_frame start call (empty_locals call) bs arr tx msg fence first packet eq_refl Live).
- destruct(Rows rv eq_refl Ev Ne)as(Links & log0 & Clear & pl & rows & n & bo & buf & address & floor & Bounds & prior & Roll & Low).
exact(restore_process_cache start call z bs pl rows n bo arr tx log0 buf address msg fence first floor packet rv prior
Ms Links Bounds Roll Low Clear Ev Live).
Qed.
End Qz366a.

Module Qz366b.
Import Qz12c Qz186a.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2d90 Qz18c4 Qz2041 Qz2d8f Qz1758 Qz1d1 Qzdaa Qz34d Qz350 Qz86f Qz34c Qzc58 Qz7ce Qz18d7 Qz785 Qz489 Qza1 Qza0 Qz505 Qz1e Qz15 Qz2ef Qz1e3 Qz1d0 Qz1dd Qz30f Qz487 Qz488 Qz483 Qz136 Qz377 Qz1a0 Qz9b Qzdfe Qzf Qzd Qzb Qz1e2 Qza14 Qz1d6 Qzd2 Qz344 Qz348 Qzb0 Qz2c4.
Open Scope N_scope.

Import HostMemory.
Import Qz3664 Qz3595 Qz3665 Qz3668 Qz366a Qzd9f Qz12dc Qz1a89 Qz1a84 Qz257 Qz1cd1 Qz35a4 Qzf20 Qz1ac2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Local Example finish_body:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.

Section Writers.
Variables (start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.









End Writers.
End Qz366b.

Module Qz366c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz18b7 Qzd77 Qzd Qzd7d Qz17d2 Qz483 Qz1e Qz34d Qz2ef Qz95a Qz30f Qz1d0 Qz3669 Qz18bb Qz18c0 Qzf Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qz3599 Qz3595 Qz1935 Qz190f Qza0 Qz1e3 Qz489.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Opaque evaluate guest_table guestAst.


Import Qz30e7 Qz366a Qz2ee3 Qz21cc Qz1cd5 Qz30e6 Qz21ad Qz1a9c.

(* Use the same inner tables for the restore log and cache separation. *)
Lemma creation_undo_bag (s:S) bs pl rows n bo arr tx log buf msg fence first floor:
creation_journal_bounds bs tx log bo arr floor ->
caller_table_links s ->payment_bag s bs pl rows n bo arr tx log buf msg fence first ->
creation_undo_rows s bs arr tx msg fence first.
Proof.
intros Bounds Links (ws & kb & X & _ & item & address & inner & Placed & _ & _ & _ & Rows & Sep).
split;[exact Links|exists log;split].
- intros w q Live _ b len Seg _ _.
destruct(live_cache_unique s ws item w q (proj1(proj2 Placed)) Live)as(-> & ->).
refine(rows_protect_journal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _).
intros r I c k R;exact(Sep r I b len c k (or_intror(or_intror Seg)) R).
- exists pl,rows,n,bo,buf,address,floor;split;[exact Bounds|].
destruct Rows as(prior & (rn & State) & Floor).
exists prior;split;[exists rn,inner;exact State|exact Floor].
Qed.
End Qz366c.

Module Qz366d.
Import Qz12c Qz186a.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2d90 Qz18c4 Qz2041 Qz2d8f Qz1758 Qz1d1 Qzdaa Qz34d Qz350 Qz86f Qz34c Qzc58 Qz7ce Qz18d7 Qz785 Qz489 Qza1 Qza0 Qz505 Qz1e Qz15 Qz2ef Qz1e3 Qz1d0 Qz1dd Qz30f Qz487 Qz488 Qz483 Qz136 Qz377 Qz1a0 Qz9b Qzdfe Qzf Qzd Qzb Qz1e2 Qza14 Qz1d6 Qzd2 Qz344 Qz348 Qzb0 Qz2c4.
Open Scope N_scope.

Import HostMemory.
Import Qz3664 Qz3595 Qz3665 Qz3668 Qz366a Qzd9f Qz12dc Qz1a89 Qz1a84 Qz257 Qz1cd1 Qz35a4 Qzf20 Qz1ac2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics.
Import Qzd7d Qz366b Qz3600 Qz2ea1 Qz30e8 Qz18bb Qzd80 Qzd77 Qz18b3 Qz190f Qz1847 Qz3206 Qz18d5 Qza01 Qz45e Qz7ca Qz26.
Import Qz366c Qz30e7 Qz18b7.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first (s:S):=
caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first.
Section Inputs.
Variables (start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.



End Inputs.

(* Only the table and cache inputs at publication remain. *)
End Qz366d.

Module Qz366e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz18b7 Qzd77 Qzd Qzd7d Qz17d2 Qz483 Qz1e Qz34d Qz2ef Qz95a Qz30f Qz1d0 Qz3669 Qz18bb Qz18c0 Qzf Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qz3599 Qz3595 Qz1935 Qz190f Qza0 Qz1e3 Qz489.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Opaque evaluate guest_table guestAst.


Import Qz30e7 Qz366a Qz2ee3 Qz21cc Qz1cd5 Qz30e6 Qz21ad Qz1a9c.


Import Qz31ea Qz1a8b Qz366d Qz35c8 Qz247c Qzd9f Qz136 Qzdfe Qz1a0 Qz281 Qz31cf.
Section Transfer.
Variables (bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).

Lemma restore_input_frame (s t:S):state_frame t=state_frame s ->Pre s ->Pre t.
Proof.
intros Eq (L & w & kb & X & B).
split;[exact(caller_table_links_frame s t Eq L)|exists w,kb,X].
destruct Bounds as(BL & LB & BA & AT & _).
exact(store_bundle_frame s t bs pl rows n bo arr tx log buf msg fence first w kb X BL ltac:(lia) Eq B).
Qed.

Lemma restore_input_heap (s t:S) h top:
table_heap_frame s t h top ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
Pre s ->Pre t.
Proof.
intros Step Names (Links & w & kb & X & B).
split;[exact(payment_runtime_frame s t bs tx msg fence first X h top (proj1 B) Step Links)|exists w,kb,X].
destruct Bounds as(BL & LB & BA & AT & _).
destruct Step as[H T A Cap Bs Ts Dom Byte Keep].
refine(ordinary_world_bundle s t h top bs pl rows n bo arr tx log buf msg fence first w kb X
H T A Cap Dom Byte _ BL ltac:(lia) (fun a _=>Keep a) B).
intros k [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try assumption;apply Names;cbn;tauto.
Qed.

Lemma restore_input_ev (s:S) v:Pre s ->Pre(set_global(strlit "ev")v s).
Proof.
intros Live;pose proof Live as(_ & w & kb & X & (h & old & fresh & warm & Ptr & A & Cap & _) & _).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(restore_input_heap s _ h h);[|intros k [<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate|exact Live].
constructor;[exact Ptr|unfold heap_ptr_at;rewrite Names by discriminate;exact Ptr|exact A|exact(conj(N.le_refl _)Cap)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.

Lemma restore_input_caught (s t:S) child err:
mapped s ->active_child s child ->frame_record child ->
evaluate(function_body guestFn_create_finish,s)=(Some(Exception(strlit "EvmErr")err),t) ->
Pre s ->Pre t.
Proof.
intros M A Fr Run Live.
pose proof Live as(_ & w & kb & X & (h & old & fresh & warm & Ptr & Al & Cap & _) & _).
destruct(caught_deposit_heap s t child h err M A Fr Ptr Al Cap Run)as(Frame & _).
destruct(caught_fee_frame s child t err M A Run)as(G & _).
apply(restore_input_heap s t h h Frame);[intros;now rewrite G|exact Live].
Qed.
End Transfer.
End Qz366e.

Module Qz366f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz18b7 Qzd77 Qzd Qzd7d Qz17d2 Qz483 Qz1e Qz34d Qz2ef Qz95a Qz30f Qz1d0 Qz3669 Qz18bb Qz18c0 Qzf Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qz3599 Qz3595 Qz1935 Qz190f Qza0 Qz1e3 Qz489.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Opaque evaluate guest_table guestAst.


Import Qz30e7 Qz366a Qz2ee3 Qz21cc Qz1cd5 Qz30e6 Qz21ad Qz1a9c.


Import Qz31ea Qz1a8b Qz366d Qz35c8 Qz247c Qzd9f Qz136 Qzdfe Qz1a0 Qz281 Qz31cf.

Import Qz248 Qz459 Qz1dd Qzf Qzd Qz2041 Qz2d8f Qz13be Qz366e Qz12dc.
Definition restore_mark (p:prog 64):=match p with
|Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "state_restore")|_=>false end.
Definition restore_free f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"finish_child";"frame_epilogue";"main";"process_checked_system_transaction";
"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";
"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";
"verify_stateless_new_payload"])).
Lemma restore_free_ok:forallb(excluded_entry restore_mark restore_free)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Section Locate.
Variable P:S->Prop.
Definition guarded_restores (p:prog 64)(s:S):=forall q x,reached p s q x ->restore_mark q=true ->P x.
Local Abbreviation G:=guarded_restores.
Lemma no_restores p (s:S):mapped s ->excludes_site restore_mark restore_free p=true ->G p s.
Proof.
intros M E q x At Mk.
pose proof(excluded_reach _ _ restore_free_ok p s q x(proj1 M)E At);congruence.
Qed.
Lemma no_inner_restores s f args p ls rt:
mapped s ->Qz1d0.entry_call s f args p ls rt ->restore_free f=true ->G p(set_locals ls(dec_clock s)).
Proof.
intros M E Ok;apply no_restores;[exact M|exact(excluded_body _ _ restore_free_ok _ _ _ _ _ _ (proj1 M) E Ok)].
Qed.
Lemma restores_seq a b (s:S):G a s ->(forall t,evaluate(a,s)=(None,t) ->G b t) ->G(Seq a b)s.
Proof.
intros L R q x At Mk;destruct(reach_first _ _ _ _ At)as[(<- & _)|(u & z & Step & Tail)];[discriminate Mk|].
inversion Step;subst;[eapply L|eapply R];eassumption.
Qed.
Lemma restores_decl k sh e p (s:S):
(forall v,eval s e=Some v ->G p(set_var k v s)) ->G(Dec k sh e p)s.
Proof.
intros IH q x At Mk;destruct(reach_first _ _ _ _ At)as[(<- & _)|(u & z & Step & Tail)];[discriminate Mk|].
inversion Step;subst;eapply IH;eassumption.
Qed.
Lemma restores_if g a b (s:S):G a s ->G b s ->G(If g a b)s.
Proof.
intros L R q x At Mk;destruct(reach_first _ _ _ _ At)as[(<- & _)|(u & z & Step & Tail)];[discriminate Mk|].
inversion Step;subst;destruct(negb _)in Tail;[eapply L|eapply R];eassumption.
Qed.
Lemma restores_call (s:S):mapped s ->P s ->G restore_snapshot s.
Proof.
intros M Init q x At Mk;destruct(reach_first _ _ _ _ At)as[(_ & <-)|(u & z & Step & Tail)];[exact Init|].
unfold restore_snapshot,discard_call in Step;inversion Step;subst.
eapply no_inner_restores;[exact M|eassumption|reflexivity|exact Tail|exact Mk].
Qed.
End Locate.
End Qz366f.

Module Qz3670.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz18b7 Qzd77 Qzd Qzd7d Qz17d2 Qz483 Qz1e Qz34d Qz2ef Qz95a Qz30f Qz1d0 Qz3669 Qz18bb Qz18c0 Qzf Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qz3599 Qz3595 Qz1935 Qz190f Qza0 Qz1e3 Qz489.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Opaque evaluate guest_table guestAst.


Import Qz30e7 Qz366a Qz2ee3 Qz21cc Qz1cd5 Qz30e6 Qz21ad Qz1a9c.


Import Qz31ea Qz1a8b Qz366d Qz35c8 Qz247c Qzd9f Qz136 Qzdfe Qz1a0 Qz281 Qz31cf.

Import Qz248 Qz459 Qz1dd Qzf Qzd Qz2041 Qz2d8f Qz13be Qz366e Qz12dc.

Import Qz366f Qz3668 Qz377 Qza1 Qzb.
Local Example finish_fn:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.

Section Locate.
Variables (bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation G:=(guarded_restores Pre).

Lemma handler_restores (s:S):mapped s ->Pre s ->G deposit_handler s.
Proof.
intros M Live;rewrite deposit_handler_shape;apply restores_seq.
- exact(restores_call _ s M Live).
- intros t E;apply no_restores;[exact(mapped_preserved _ _ _ _ E M)|reflexivity].
Qed.

Lemma deposit_restores (s:S) child:mapped s ->active_child s child ->frame_record child ->
Pre s ->G deposit_catch_call s.
Proof.
intros M A Fr Live q x At Mk.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(u & z & Step & Tail)];[discriminate Mk|].
unfold deposit_catch_call in Step;inversion Step;subst.
- eapply no_inner_restores;[exact M|eassumption|reflexivity|exact Tail|exact Mk].
- lazymatch goal with
|Ent:Qz1d0.entry_call s _ _ ?p ?ls ?rt,
E:evaluate(?p,_)=(Some(Exception _ ?err),?t)|-_=>
assert(Fn:p=function_body guestFn_create_finish)by
(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 M)Ent);exact finish_fn);
subst p;
pose proof(restore_input_caught bs pl rows n bo arr tx log buf msg fence first floor Bounds
(set_locals ls(dec_clock s)) t child err M A Fr E
(restore_input_frame bs pl rows n bo arr tx log buf msg fence first floor Bounds s (set_locals ls(dec_clock s)) eq_refl Live))as Rest;
pose proof(mapped_preserved _ _ _ _ E M)as Mt;
refine(handler_restores _ _ _ q x Tail Mk);[exact Mt|eapply(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds t);[reflexivity|exact Rest]]
end.
Qed.

Lemma tail_restores (s:S) child:mapped s ->has_word s(strlit "child")child ->frame_record child ->
Pre s ->G creation_child_tail s.
Proof.
intros M Name Fr Live;rewrite deposit_tail_shape;apply restores_seq.
- apply restores_if;[|apply no_restores;[exact M|reflexivity]].
apply restores_decl;intros v _.
set(a:=set_var(strlit "parent")v s).
apply restores_seq;[apply no_restores;[exact M|reflexivity]|].
intros t E.
assert(Child:eval a child_value=Some(ValWord child)).
{ change(FLOOKUP(locals a)(strlit "child")=Some(ValWord child)).
unfold a;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Name. }
pose proof(mapped_preserved _ _ _ _ E M)as Mt.
change(evaluate(set_ev child_value,a)=(None,t))in E.
unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Child in E.
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
apply restores_decl;intros err _;apply restores_seq.
+ apply(deposit_restores _ child);[exact Mt| |exact Fr|].
* unfold active_child;cbn[set_var set_locals set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
* eapply(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds (set_global(strlit "ev")(ValWord child)a));[reflexivity|].
apply(restore_input_ev _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds).
exact(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds s a eq_refl Live).
+ intros u Ex;apply no_restores;[exact(mapped_preserved _ _ _ _ Ex Mt)|reflexivity].
- intros t E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval _ _)as[[[w]| |]|]eqn:C in E;try discriminate E.
destruct(negb _)in E.
+ exfalso;refine(never_normal_sound _ _ _ _ E);reflexivity.
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-.
apply restores_seq;[exact(restores_call _ s M Live)|].
intros u Ex;apply no_restores;[exact(mapped_preserved _ _ _ _ Ex M)|reflexivity].
Qed.
End Locate.
End Qz3670.

Module Qz3671.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz18b7 Qzd77 Qzd Qzd7d Qz17d2 Qz483 Qz1e Qz34d Qz2ef Qz95a Qz30f Qz1d0 Qz3669 Qz18bb Qz18c0 Qzf Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qz3599 Qz3595 Qz1935 Qz190f Qza0 Qz1e3 Qz489.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Opaque evaluate guest_table guestAst.


Import Qz30e7 Qz366a Qz2ee3 Qz21cc Qz1cd5 Qz30e6 Qz21ad Qz1a9c.


Import Qz31ea Qz1a8b Qz366d Qz35c8 Qz247c Qzd9f Qz136 Qzdfe Qz1a0 Qz281 Qz31cf.

Import Qz248 Qz459 Qz1dd Qzf Qzd Qz2041 Qz2d8f Qz13be Qz366e Qz12dc.

Import Qz366f Qz3668 Qz377 Qza1 Qzb.
Local Example finish_fn:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.


Definition finish_mark (p:prog 64):=match p with
|Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "create_finish")|_=>false end.
Lemma no_nested_finish:forallb(excluded_entry finish_mark restore_free)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Section Locate.
Variable (s:S)(child:word 64).
Local Abbreviation args:=([Var Local(strlit "msg");Var Local(strlit "child")]:list(exp 64)).
Definition finish_location (p:prog 64)(u:S):=forall q x es,reached p u q x ->
calls_here q(strlit "create_finish")es ->
es=args /\has_word x(strlit "child")child /\
state_frame x=state_frame(set_global(strlit "ev")(ValWord child)s).
Local Abbreviation G:=finish_location.

Lemma excludes_finish p u:mapped u ->excludes_site finish_mark restore_free p=true ->G p u.
Proof.
intros M E q x es At Call.
pose proof(excluded_reach _ _ no_nested_finish p u q x(proj1 M)E At)as No.
destruct q;cbn[calls_here]in Call;try contradiction;destruct Call as(-> & _);discriminate No.
Qed.

Lemma finish_seq a b u:G a u ->(forall t,evaluate(a,u)=(None,t) ->G b t) ->G(Seq a b)u.
Proof.
intros L R q x es At Call;destruct(reach_first _ _ _ _ At)as[(<- & _)|(v & z & Step & Tail)];[contradiction|].
inversion Step;subst;[eapply L|eapply R];eassumption.
Qed.
Lemma finish_decl k sh e p u:
(forall v,eval u e=Some v ->G p(set_var k v u)) ->G(Dec k sh e p)u.
Proof.
intros IH q x es At Call;destruct(reach_first _ _ _ _ At)as[(<- & _)|(v & z & Step & Tail)];[contradiction|].
inversion Step;subst;eapply IH;eassumption.
Qed.
Lemma finish_if g a b u:G a u ->G b u ->G(If g a b)u.
Proof.
intros L R q x es At Call;destruct(reach_first _ _ _ _ At)as[(<- & _)|(v & z & Step & Tail)];[contradiction|].
inversion Step;subst;destruct(negb _)in Tail;[eapply L|eapply R];eassumption.
Qed.
Lemma finish_catch u:mapped u ->has_word u(strlit "child")child ->
state_frame u=state_frame(set_global(strlit "ev")(ValWord child)s) ->G deposit_catch_call u.
Proof.
intros M Name Eq q x es At Call;destruct(reach_first _ _ _ _ At)as[(<- & <-)|(v & z & Step & Tail)].
- destruct Call as(_ & <-);exact(conj eq_refl(conj Name Eq)).
-
assert(Mz:mapped z)by exact(path_mapped _ _ _ _ M (reached_child _ _ _ _ _ _ (reached_root _ _) Step)).
refine(excludes_finish v z Mz _ q x es Tail Call).
unfold deposit_catch_call in Step;inversion Step;subst.
+ eapply excluded_body;[exact no_nested_finish|exact(proj1 M)|eassumption|reflexivity].
+ reflexivity.
Qed.

Lemma finish_tail:mapped s ->has_word s(strlit "child")child ->G creation_child_tail s.
Proof.
intros M Name;rewrite deposit_tail_shape;apply finish_seq.
- apply finish_if;[|apply excludes_finish;[exact M|reflexivity]].
apply finish_decl;intros v _.
set(a:=set_var(strlit "parent")v s).
apply finish_seq;[apply excludes_finish;[exact M|reflexivity]|].
intros t E.
assert(Child:eval a child_value=Some(ValWord child)).
{ change(FLOOKUP(locals a)(strlit "child")=Some(ValWord child)).
unfold a;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Name. }
pose proof(mapped_preserved _ _ _ _ E M)as Mt.
change(evaluate(set_ev child_value,a)=(None,t))in E.
unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Child in E.
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
apply finish_decl;intros err _;apply finish_seq.
+ apply finish_catch;[exact Mt| |reflexivity].
unfold has_word,a;cbn[set_var set_locals set_global globals set_globals locals];rewrite !FLOOKUP_UPDATE;exact Name.
+ intros u Ex;apply excludes_finish;[exact(mapped_preserved _ _ _ _ Ex Mt)|reflexivity].
- intros t E;apply excludes_finish;[exact(mapped_preserved _ _ _ _ E M)|reflexivity].
Qed.
End Locate.
End Qz3671.

Module Qz3672.
Import Qz1a8b Qz18b3.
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
Import Qz80b Qz251f Qz251e Qz2520 Qz2044 Qz12c Qzd Qzb Qz96 Qz136 Qze0d Qzd9f Qz483 Qz1e Qz17aa Qz2ef Qz81c Qz1d0 Qza14 Qza1 Qz1a8b Qz18bb Qz1e3 Qzf20 Qz819 Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import Qz35c8 Qz2ea1 Qz35c9 Qz359e Qz35a4 Qz257 Qz1cd1.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35ca Qz3664 Qz3595 Qz366d Qz30e7 Qz30e8 Qz1f0b Qza0 Qzd77 Qz30e6 Qz21ad Qz366e.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

(* The root message is in the heap below the frame, unlike a nested
   creation whose message is stored above that frame in scratch. *)
Definition install_key (s:S):=exists key wide,gas_cell s msg 32=Word key /\
runtime_tables_owning s bs tx msg fence first wide /\owned_query 20 wide key.

Lemma install_cache (s:S):creation_restore_input bs pl rows n bo arr tx log buf msg fence first s ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(_ & w & kb & X & _ & item & addr & inner & (Place & Prefix) & Gap & Sep & _).
exists w,item;exact(conj Gap(conj Place(conj(proj1 Prefix)(conj Sep
(cache_owns s w item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix))))).
Qed.

Theorem root_deposit (entry last:S) child r:
mapped entry ->owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
active_child entry child ->frame_record child ->
has_word entry(strlit "child")child ->has_word entry(strlit "msg")msg ->
install_key entry ->caller_table_links entry ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns entry ->
evaluate(function_body guestFn_create_finish,entry)=(r,last) ->
finish_or_error r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Ch Ms (key & wide & Cell & Tables & Query) Links Publish Run Flow Time (Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Cap & _).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(normal_install_prefix entry last child msg ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 Fee);exact H).
destruct(install_target c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(fee_then_install entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
pose proof Tables as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Gap & Fits & _).
unfold heap_ptr_at in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
unfold gas_cell in Read,Cell;rewrite Older in Read.
- rewrite Cell in Read;now injection Read.
- rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
subst addr.
assert(OwnedKey:payment_code_target bs tx msg fence first x).
{
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
{ refine(registered_table_heap_frame entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(payment_runtime_frame entry x bs tx msg fence first owns _ _ (proj1 Reg) Step Links)
(conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
assert(Eq:memory_globals last=memory_globals y)by(rewrite <-Back;exact(f_equal (@memory_globals _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top & _ & _ & _ & Top & _).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room y last top (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M Hit)) Top _ _ _ _ Py).
+ rewrite D,<-(f_equal (@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+ rewrite B,<-(f_equal (@be _ _)Close:be done_=be y),Bi,(Qze0d.reached_byte_order _ _ _ _ Visit);reflexivity.
+ now rewrite Globals.
+ split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_deposit_heap entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step & A & I & W).
split.
+ exact(registered_table_heap_frame entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+ exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.
End Qz3672.

Module Qz3673.
Import Qz1a8b Qz18b3.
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
Import Qz80b Qz251f Qz251e Qz2520 Qz2044 Qz12c Qzd Qzb Qz96 Qz136 Qze0d Qzd9f Qz483 Qz1e Qz17aa Qz2ef Qz81c Qz1d0 Qza14 Qza1 Qz1a8b Qz18bb Qz1e3 Qzf20 Qz819 Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import Qz35c8 Qz2ea1 Qz35c9 Qz359e Qz35a4 Qz257 Qz1cd1.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35ca Qz3664 Qz3595 Qz366d Qz30e7 Qz30e8 Qz1f0b Qza0 Qzd77 Qz30e6 Qz21ad Qz366e.

Import Qzf Qz3671 Qz3672 Qz3668 Qz366f Qz3670 Qz190f Qz366a Qz366c Qz18b7 Qz34d Qz30f Qz12dc Qz2d8f Qz483 Qz3600 Qz2e77.
Import extra.

Lemma finish_bound_child (s:S) p ls rt child:
code s=guest_table ->has_word s(strlit "child")child ->
Qz1d0.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "child")child.
Proof.
intros C Ch (vs & V & L & _).
cbn[extra.OPT_MMAP eval]in V;rewrite Ch in V;destruct(FLOOKUP(locals s)(strlit "msg"))as[m|]in V;[injection V as <-|discriminate V].
assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(function_body guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as <- <- <-;reflexivity|discriminate L].
Qed.

Section Transfer.
Variables (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Local Abbreviation Pre:=(creation_restore_input bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
Definition root_return_data (s:S):=
Pre s /\Reg s /\install_key bs msg tx fence first s.

Lemma finish_return_data (s t:S) child:
mapped s ->creation_journal_bounds bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
state_frame t=state_frame(set_global(strlit "ev")(ValWord child)s) ->
root_return_data s ->root_return_data t.
Proof.
intros M Geo Owned Room Eq (Pre0 & R & key & wide & Cell & Tables & Query).
pose proof Tables as(h & _ & _ & _ & H & A & Cap & _).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;rewrite(f_equal (@globals 64 HostMemory.HostMemory)Eq:globals t=globals(set_global(strlit "ev")(ValWord child)s)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
pose proof(f_equal (@memory 64 HostMemory.HostMemory)Eq:memory t=memory s)as Mem.
assert(Frame:table_heap_frame s t h h).
{ constructor;[exact H|unfold heap_ptr_at;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)Cap)|
apply Names;discriminate|apply Names;discriminate|exact(f_equal (@memaddrs 64 _)Eq)|exact(f_equal (@be 64 _)Eq)|intros;now rewrite Mem]. }
split.
- exact(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo _ t Eq
(restore_input_ev _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s (ValWord child) Pre0)).
- split.
+ refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M R Owned Room Frame _ _);apply Names;discriminate.
+ exists key,wide;split;[unfold gas_cell;now rewrite Mem|split;[|exact Query]].
destruct Frame as[Ptr Top Align Size BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame s t bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older).
Qed.
End Transfer.
End Qz3673.

Module Qz3674.
Import Qz12c Qz186a.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2d90 Qz18c4 Qz2041 Qz2d8f Qz1758 Qz1d1 Qzdaa Qz34d Qz350 Qz86f Qz34c Qzc58 Qz7ce Qz18d7 Qz785 Qz489 Qza1 Qza0 Qz505 Qz1e Qz15 Qz2ef Qz1e3 Qz1d0 Qz1dd Qz30f Qz487 Qz488 Qz483 Qz136 Qz377 Qz1a0 Qz9b Qzdfe Qzf Qzd Qzb Qz1e2 Qza14 Qz1d6 Qzd2 Qz344 Qz348 Qzb0 Qz2c4.
Open Scope N_scope.

Import HostMemory.
Import Qz3664 Qz3595 Qz3665 Qz3668 Qz366a Qzd9f Qz12dc Qz1a89 Qz1a84 Qz257 Qz1cd1 Qz35a4 Qzf20 Qz1ac2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qzd7d Qz366b Qz3600 Qz2ea1 Qz30e8 Qz18bb Qzd80 Qzd77 Qz18b3 Qz190f Qz1847 Qz3206 Qz18d5 Qza01 Qz45e Qz7ca Qz26.
Import Qz366c Qz30e7 Qz18b7.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first (s:S):=
caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first.
Import Qz366d Qz366f Qz3670 Qz366e Qz7ca Qz26.

Import Qz3673 Qz3671 Qz3672 Qz35ca Qz359e Qz45f.
Local Example root_finish_fn:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Inputs.
Variables (start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
Variables (pl rows n bo log buf ws dir:word 64)(floor:N)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation Data:=(root_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Definition root_child_result (process_input:S->word 64->S->Prop):=
(forall s ls rt fr mid,caller_path(child_binding(strlit "process_message"))create_route s root entry ->
reached root entry create_route s ->Qz1d0.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s) in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) ->
lower<=clock mid ->process_input call fr mid /\Data mid).

Theorem root_exit_steps:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start root entry ->
creation_journal_bounds bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
(forall call,reached root entry (function_body guestFn_create_finish)call ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->
root_child_result (fun _ _ mid=>P mid) ->
creation_exit_steps start entry lower bs arr tx msg fence first packet.
Proof.
intros M Base U Saved Root Geo Owned Room Publish Proc.
assert(Origin:forall q x,returned_creation_site start entry lower bs arr tx msg fence first packet q x ->
exists mid en fr,mapped mid /\Data mid /\frame_record fr /\state_frame en=state_frame mid /\
has_word en(strlit "child")fr /\reached creation_child_tail en q x).
{ intros q x Origin.
destruct Origin as(s & ls & rt & fr & mid & Path & At & Enter & Name & Run & Cut & _ & Tail).
pose proof(proj2(Proc s ls rt fr mid Path At Enter Name Run Cut))as Live.
pose proof(entry_reached root entry create_route s _ _ process_body ls rt At
ltac:(split;reflexivity) Enter)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
assert(Fr:frame_record fr).
{ refine(Qz9eb.wrapper_frame_record start _ mid _ fr lower M Base
_ _ (or_introl eq_refl) Hit Run Cut).
- intros a y f es b lm sh Ok V Loc Ent High Arena;exact(U a y f es b lm sh Ok V Loc Ent ltac:(lia) Arena).
- intros tag y scratch frame V High Sy A;exact(Saved tag y scratch frame V ltac:(lia) Sy A). }
pose proof(mapped_preserved _ _ _ _ Run (path_mapped _ _ _ _ M Hit))as Mm.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Named:has_word en(strlit "child")fr)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists mid,en,fr;exact(conj Mm(conj Live(conj Fr(conj eq_refl(conj Named Tail))))). }
split;[|split].
- intros s ls rt fr mid Path At Enter call Name Run Cut.
exact(proj1(Proc s ls rt fr mid Path At Enter Name Run Cut)).
- intros q args x body ls rt r z Here At Site Cache Enter E Flow Cut.
refine(creation_undo_cache start x z bs arr tx msg fence first packet args body ls rt r
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At)) Enter E Flow Cache _).
intros rv -> Exec Diff.
destruct(Origin q x Site)as(mid & en & fr & Mm & (Live & _) & Fr & Eq & Named & Tail).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact Mm).
assert(Mk:restore_mark q=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as(-> & _);reflexivity. }
pose proof(tail_restores bs pl rows n bo arr tx log buf msg fence first floor Geo en fr Me Named Fr
(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo mid en Eq Live) q x Tail Mk)as Init.
destruct(restore_input_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x (set_locals ls(dec_clock x)) eq_refl Init)as(L & Bag).
exact(creation_undo_bag _ bs pl rows n bo arr tx log buf msg fence first floor Geo L Bag).
- intros q args x body ls rt r z child Nm Here At Site Cache Active Fr Enter E Flow Cut.
destruct(Origin q x Site)as(mid & en & fr & Mm & Data0 & Frame & Eq & Named & Tail).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact Mm).
destruct(finish_tail en fr Me Named q x args Tail Here)as(-> & Ch & Ex).
assert(Act:active_child x fr).
{ change(active_child(state_frame x)fr);rewrite Ex;unfold active_child.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord fr)en))(strlit "ev")=Some(ValWord fr)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(ChildEq:fr=child)by(change(Qzd9f.active_child x child)in Active;unfold Qzd9f.active_child in Act,Active;rewrite Act in Active;now injection Active);subst child.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Mx.
assert(Fn:body=function_body guestFn_create_finish).
{ rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);exact root_finish_fn. }
subst body;set(call:=set_locals ls(dec_clock x))in *.
assert(Fc:state_frame call=state_frame(set_global(strlit "ev")(ValWord fr)mid)).
{ unfold call;change(state_frame x=state_frame(set_global(strlit "ev")(ValWord fr)mid));rewrite Ex.
change(state_frame(set_global(strlit "ev")(ValWord fr)(state_frame en))=
state_frame(set_global(strlit "ev")(ValWord fr)(state_frame mid)));now rewrite Eq. }
destruct(finish_return_data bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
mid call fr Mm Geo Owned Room Fc Data0)as(Pre & Reg & Key).
pose proof(entry_reached root entry q x _ _ _ ls rt At Here Enter)as Visit.
exact(proj2(proj2(root_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
call z fr r Mx Owned Room Act Frame (finish_bound_child x _ ls rt fr (proj1 Mx) Ch Enter) Nm Key (proj1 Pre)
(Publish call Visit) E Flow Cut
(conj Reg(conj(install_cache bo arr pl rows n bs msg tx log buf fence first call Pre)
(process_exit_frame start x call _ _ _ _ _ _ _ eq_refl Cache)))))).
Qed.
End Inputs.
End Qz3674.

Module Qz3675.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cd5 Qz1f0b Qz1cdf Qz30f0 Qzd81 Qzf20.

Import Qz20f7 Qz257 Qz258 Qzb Qz345 ProtectedGlobal Qz1570 Qz1e Qz12c Qz1210 Qz45e.
Import pan_commonProps.


Import Qz3591 Qz1574 Qz1575.
Import list.


Import Qz3592 Qz3594 Qzdff Qz1d0 Qza0 Qz2ef.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3595 Qz190c Qz34a Qz2d0 Qz18ba.

Local Example collision_ws:
call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)collision_stores=true.
Proof. vm_compute;reflexivity. Qed.

Theorem packet_cache_writes (start s t:S) bs arr tx msg fence first packet p rv:
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
(p=frame_results \/ (p=collision_stores /\empty_word s)) ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Out AfterMsg Kind Run
(world & item & owns & bytes & Guard & MsgGap & Owned & End & Work & Place & Live & Gap & Apart & Tables).
pose proof Tables as(hp & os & fs & warm & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;refine(full_globals_sound k _ (preserves_key_sound k 5) p _ s t _ (proj1 M) Run).
destruct Kind as[->|[-> _]];[pose proof result_catalog_keys as Check|pose proof collision_catalog_keys as Check];
rewrite forallb_forall in Check;exact(Check k K). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 5) p _ s t _ (proj1 M) Run).
destruct Kind as[->|[-> _]];[apply results_cache_keys;auto|exact collision_ws]. }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ destruct Kind as[->|[-> Empty]].
{ intros a Bound;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia. }
rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)collision_rows ->scalar_field [] e).
{ intros d e I;cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;reflexivity. }
destruct(output_scalar_writes collision_rows s t packet rv Out Empty Fields Run)as(_ & Away).
intros a Dist;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;auto. }
rewrite frame_slot_offset in Dist by(pose proof(w2n_lt hp);lia);lia. }
assert(New:runtime_tables_owning t bs tx msg fence first owns).
{ refine(reserved_tables_across_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align
(conj(N.le_refl _)High) AfterMsg Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros;apply Keep;lia. }
exists world,item,owns,bytes.
refine(conj Guard(conj MsgGap(conj Owned(conj End(conj Work(conj _(conj _(conj Gap(conj Apart New))))))))).
all:destruct Live as(h & H & A & Cap & Low & Cache).
all:(pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready); destruct Place as(lo & hi & Min & Forest); pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _); unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->).
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists h;split;[unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|].
refine(conj A(conj Cap(conj Low(cache_regions_frame s t h h world item Cache (N.le_refl _) Ws Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold contained_word in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold segment_apart in Sep;lia.
Qed.
End Qz3675.

Module Qz3676.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2c1 Qzd Qzb Qz96 Qz1d1 Qzc58 Qz1e Qzb0 Qz2ef Qza8 Qza0 Qz1dd Qz1d0 Qz822 Qz1e3 Qz1a0 Qzdfe Qz1e2 Qz1194 Qzc7 Qz255 Qz9b.

Import Qzf.

Open Scope N_scope.

Local Abbreviation nonce_body:=(function_body guestFn_increment_nonce).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example nonce_shape:
nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.

Local Example nonce_callee_bindings:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:
has_word s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn [eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base [Word(x+y)%w](memaddrs s)(memory s) with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base [Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Below].
apply(misses_words_sound a base [Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.

Import Qz258 Qz2e9 Qz8e.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key (preserves_key key 5) nonce_copy)
[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_increment_nonce_keys {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u v,state_frame v=state_frame u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,heap_ptr_at pre hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite nonce_shape in Run.
destruct(returning_binding_state _ _ _ _ _ nonce_body s s t ret ltac:(rewrite <-nonce_shape;apply reached_root)Run)
as(vs & body & ls & rt & value & loaded & finish & Args & Lookup & ReadAt & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Arg:forall key,has_word s(strlit "addr")key ->has_word(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in LocalKey;rewrite LocalKey in Args;injection Args as <-.
destruct(Qz2e9.unary_entry_value _ _ _ _ _ _ _ _ (proj1 nonce_callee_bindings) Lookup)as(w & E & Name & _).
injection E as <-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl
(Read _ _ _ ReadAt Arg (Same s (set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp & Heap & Align & Cap).
destruct(returning_sequence nonce_copy (Seq nonce_store nonce_finish) before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_frame before copied (strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)
Heap Align Cap Copy)as(Ptr & Fit & Frame).
destruct(returning_sequence nonce_store nonce_finish copied finish ret eq_refl Suffix)
as(updated & Store & Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Store))as AtFinish.
destruct(returning_sequence nonce_commit (panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)
as(saved & CommitRun & End).
apply return_zero_state in End;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)
as(pc & ls' & rt' & v & last & Entry & Body & Exit & Bind).
pose proof Entry as(vs' & Args' & Lookup' & Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,has_word s(strlit "addr")key ->
has_word(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:has_word updated(strlit "addr")key).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I),
(framed_sound (strlit "addr") nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:has_word updated(strlit "a")hp).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn [nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names & Stable).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & B & _).
assert(Updated:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold heap_ptr_at;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(full_globals_sound key _ (preserves_key_sound key 5) nonce_copy (Check key In)
before copied None (path_code _ _ (proj1 Map) _ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(state_frame saved=state_frame last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg
(Same updated (set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys))Body).
Qed.


Import Qz18c8 Qz18c0 Qz18bb Qz3610 Qz30fc Qz360e Qzf20 Qzd6c Qz2d93 Qz2d92.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition nonce_fee (tx log fence:word 64)(u:S):=fee_links tx log u /\untouched_storage u tx fence.
Import Qz3109 Qz18b7.
Lemma nonce_fee_frame tx log fence (s t:S):
state_frame t=state_frame s ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof. intros E ((Links & J) & St);split.
- exact(conj(caller_table_links_frame s t E Links)(admission_journal_frame s t tx log E J)).
- change(untouched_storage (state_frame t) tx fence);now rewrite E. Qed.

Section Fee.
Variables (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation pre s:=(creation_cold_rows s tx fence /\reg s /\nonce_fee tx log fence s).
Theorem nonce_fee_run (entry last:S) ret:
mapped entry ->evaluate(nonce_body,entry)=(Some(panSem.Return ret),last) ->pre entry ->
owns packet bytes ->w2n msg+176<=w2n packet ->owns fence(w2n first-w2n fence) ->w2n log+journal_bytes<=w2n tx ->
(forall en z v,reached nonce_body entry getter en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->pre en ->
evaluate(getter,en)=(Some(panSem.Return v),z) ->pre z) ->
(forall en z v,reached nonce_body entry commit en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->pre en ->
evaluate(commit,en)=(Some(panSem.Return v),z) ->nonce_fee tx log fence z) ->
nonce_fee tx log fence last.
Proof.
intros M Run Init Owned Room Fence Below Read Commit.
refine(returning_increment_nonce_keys entry last ret (fun s=>pre s) (nonce_fee tx log fence) M Init _
(nonce_fee_frame tx log fence) Read _ _ Commit Run).
- intros s t E (C & R & W);split;[change(creation_cold_rows(state_frame t)tx fence);now rewrite E|].
exact(conj(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)(nonce_fee_frame _ _ _ s t E W)).
- intros u _ (_ & (Gr & _) & _);destruct Gr as(h & os & fs & ws0 & Ptr & A & Max & _);exists h;auto.
- intros u v h top At (C & R & Fee & St) Frame Names.
split;[exact(creation_cold_heap u v bs tx msg fence first owns h top (proj1 R) C Frame)|].
split;[refine(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top
(path_mapped _ _ _ _ M At) R Owned Room Frame _ _);apply Names;cbn;tauto|].
destruct Frame as[H E A Span B U D By W].
exact(fee_links_outside_message u v bs tx log msg fence first h top owns (proj1 R) Fence H E (proj1 Span)
B U D By (fun a Bound _=>W a Bound) Below (Names _ (or_intror(or_intror(or_introl eq_refl)))) Fee St).
Qed.
End Fee.
End Qz3676.

Module Qz3677.
Import Qz1cd5 Qza1.
Import Qzd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qzd80 Qzd77 Qz12c Qzb Qz190f Qzd7d Qz186a Qz2d81 Qz26 Qz1e Qz34b Qz2004 Qzdde Qz2d83 Qz348 Qz1757 Qz1e3a Qz2de5 Qz2de4 Qz2ef Qz7ca Qz1d0 Qz3487 Qz3489 Qz3499 Qz3488 Qz2ded Qz1839 Qz18d5 Qzd8c Qz1db Qzf Qz15 Qza01 Qz1a0 Qz1755 Qz1869 Qz18c4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz349a Qz18d2 Qz257 Qz9af Qzff3 Qzd6e Qz19c3 Qzf20.

Import alignment.

Import HostMemory.
Import Qz349d Qz30f0 Qz348a Qz3119 Qz30e8 Qz30ea Qz45e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz15 Qz1dd Qz1e3 Qza0 Qzb Qz348 Qz250 Qz1757 Qz18cf Qz18d2 Qz18d3 Qzd80 Qzf20 Qzd8c Qzd7d Qz34b Qz4b2 Qzd77 Qz1583 Qz1567 Qz176e Qz1568 Qz15af Qzd71 Qzd78 Qzd69 Qzd79 Qz3c6 Qzdfe Qz1a0 Qz1d0 Qza01 Qzd6c Qz12c Qz1865 Qz1755 Qzd04 Qz2c4 Qz150d.
Import Qz1839 Qz96 Qz84f Qza14 Qz26 Qz1db.
Import Qz1e Qz2ef Qz1e2 Qz9b Qz7ce.
Import Qz18d4 Qz18c0.
Import Qz819 Qz13fc.
Open Scope N_scope.


Import Qz349e Qz3595 Qz3594 Qz313f Qz2629 Qz3596.
Import Qzd Qz18d5 Qz190c Qz190d Qz50d Qz34a Qz18ba Qz377 Qz2d0 Qz345 Qz344 Qz86e Qz351 Qz156f Qzd9d.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.


Import Qz3597 Qz3675 Qz3591 Qz366b Qz366d Qz30e8 Qz1d0 Qza0 Qz2ef.
Import Qz30e7 Qz31cf Qz18b7 Qz18b3 Qzd6c.
Import Qz2dc7.
Import Qz3676.
Definition creation_watch (msg log packet:word 64)(owns:word 64->N->Prop)(a:word 64):=
contained_word msg 176 a \/
(w2n log+journal_bytes<=w2n a /\w2n a+8<=w2n packet /\
exists b len,owns b len /\contained_word b len a).
Theorem creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall route last packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached Qz15.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->

table_heap_frame entry route packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
(forall key,List.In key storage_globals ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached message_wrapper entry route_site route ->registered route ->
creation_cache route bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start route bs arr tx msg fence first packet ->
(let cold:=fun s=>creation_cache s bs pl rows n bo arr tx log buf msg fence first in
let exit:=fun s=>process_cache_exit start s bs arr tx msg fence first packet in
(forall ls rt mid val,let en:=set_locals ls(dec_clock route) in
Qz1d0.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->
reached create_branch route (function_body guestFn_account_deployable)en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
clock last<=clock mid ->registered en ->cold en ->exit en ->
(nonce_fee tx log fence mid /\creation_journal_seed mid bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory mid a=memory route a)) /\registered mid /\caller_table_links mid /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first /\cold mid /\exit mid /\(forall w q,live_cache mid w q ->live_cache route w q)) /\
(forall en mid val,reached create_branch route (function_body guestFn_process_create_message)en ->
evaluate(function_body guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->
clock last<=clock mid ->has_word en(strlit "msg")msg ->
registered en ->cold en ->exit en ->(forall w q,live_cache en w q ->live_cache route w q) ->(nonce_fee tx log fence en /\creation_journal_seed en bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory en a=memory route a)) ->caller_table_links en ->payment_bag en bs pl rows n bo arr tx log buf msg fence first ->exit mid)) ->
entry_cache start last bs arr.
Proof.
intros D start M BL LX route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Heap Keys Globals Path Reg Cold Init (Deploy & Create).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
set(Q0:=fun s=>registered s /\creation_cache s bs pl rows n bo arr tx log buf msg fence first).
assert(Fr:forall u v,state_frame v=state_frame u ->P u ->P v)
by(intros u v;exact(process_exit_frame start u v bs arr tx msg fence first packet)).
assert(F0:forall u v,state_frame v=state_frame u ->Q0 u ->Q0 v).
{ intros u v E (T & C);split.
- exact(registered_message_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T).
- exact(creation_cache_frame u v bs pl rows n bo arr tx log buf msg fence first E C). }
set(Q:=fun s=>(forall w q,live_cache s w q ->live_cache route w q) /\Q0 s /\(nonce_fee tx log fence s /\creation_journal_seed s bs tx log msg fence first owns /\(forall a,creation_watch msg log packet owns a ->memory s a=memory route a)) /\caller_table_links s /\payment_bag s bs pl rows n bo arr tx log buf msg fence first).
assert(Fq:forall u v,state_frame v=state_frame u ->Q u ->Q v).
{ intros u v E (Back & T & (Fees & J & Same) & Ln & w & kb & X & Pack).
split.
{ intros a q Z;exact(Back a q (live_cache_same v u a q Z (f_equal memory_globals (eq_sym E))
(f_equal memaddrs (eq_sym E))(f_equal be (eq_sym E)))). }
assert(SameV:forall a,creation_watch msg log packet owns a ->memory v a=memory route a).
{ intros a W;rewrite(f_equal (@memory _ _)E:memory v=memory u);exact(Same a W). }
refine(conj (F0 u v E T)(conj (conj (nonce_fee_frame _ _ _ u v E Fees)(conj (creation_journal_seed_frame u v bs tx log msg fence first owns E J) SameV))(conj (caller_table_links_frame u v E Ln) _))).
exists w,kb,X;exact(store_bundle_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Pack). }
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached route_site route create_branch route).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ (creation_selection route last msg _ Msg Zero Run)). }
assert(Outer:reached Qz15.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
enough(Final:P last).
{ destruct Final as(world & item & kept & bytes & _ & _ & _ & _ & W & A & L & G & B & T).
exact(runtime_entry_cache start last bs arr tx msg fence first world item kept W A L G T
(fun b len Seg Late=>proj2(B b len Seg Late))). }
refine(creation_route_layout route last _ msg packet P Mr Out Msg Zero Run Init _ _).
- intros r mid Ev Good Time.
refine(creation_branch_layout_between_calls route packet P Fr Mr Out Q mid r Fq Ev Good Init _ _ _).
+ intros ls rt z v en Enter To Ex T Live.
destruct(Deploy ls rt z v Enter To Ex ltac:(lia)
(proj1(F0 route en eq_refl (conj Reg Cold))) (proj2(F0 route en eq_refl (conj Reg Cold))) Live)as(J & R & Ln & Bag & C & L & Back).
refine(conj L(conj (conj Back(conj (conj R C)(conj J(conj Ln Bag)))) _)).
refine(global_word_after _ en z _ (strlit "evm_empty") _ Ex).
exact(installed_frame_words input ctxt s0 k _ _ en(strlit "evm_empty") D
(reached_trans _ _ _ _ _ _ Outer To) (or_introl eq_refl)).
+ intros en z v To Ex T Name (Back & (R & C) & J & Ln & Bag) Live.
exact(Create en z v To Ex ltac:(lia) (Name msg Msg) R C Live Back J Ln Bag).
+ intros en z v To Output E Ex Live.
exact(packet_cache_writes start en z bs arr tx msg fence first packet _ _
(path_mapped _ _ _ _ Mr To) Output Room (or_intror(conj eq_refl E)) Ex Live).
- intros post To Ex Output Live.
exact(packet_cache_writes start post last bs arr tx msg fence first packet _ _
(path_mapped _ _ _ _ Mr To) Output Room (or_introl eq_refl) Ex Live).
Qed.
End Qz3677.

Module Qz3678.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import Qz469 Qz1cd1 Qzd77 Qzd Qz257 Qz2d8e Qz190f Qz2d8d Qz45f Qz248 Qz45e Qz26 Qz9af Qzeba Qz8a6 Qz462 Qz1e Qz9f8 Qz348 Qz7ca Qz7cd Qz464 Qz1dd Qz1d0 Qz130e Qz31d9 Qz31e8 Qz307e Qz304f Qz10c6 Qz30e6 Qz18d5 Qz1e3 Qz8a5 Qzf Qz15 Qz45c Qz18b3 Qzaff.
Import Qz31ea.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition deploy_getter_obs(p:prog 64):bool:=match p with DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "get_account") |_=>false end.
Example deploy_getter_obs_tables:
forallb(excluded_entry deploy_getter_obs arena_family)(functions guestAst)=true /\
forallb(excluded_entry deploy_getter_obs init_only)(functions guestAst)=true /\
deploy_getter_obs Qz15.entry_call=false /\deploy_getter_obs(Seq first_initializer after_mem_init)=false /\
excludes_site deploy_getter_obs init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem root_deploy_bundle input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower (function_body guestFn_account_deployable)s msg packet ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->caller_table_links s ->creation_journal_names s log ->
creation_deploy_operand s bs tx msg fence first owns ->creation_placement s msg ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start (site & ls & ret0 & At & Enter & _ & _ & _ & _ & Later) U P Run Time Sponge Links (J & _)
((key & extra & Name & Group & Query) & Cell) Placement Seed.
pose proof Seed as(_ & item & address & L & Place & Gaps & JGap & Empty & Rows & Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached Qz15.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(wrapper_after_attempt_init start _ (proj1 M) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
assert(Origin:forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Init). }
pose proof Place as(_ & (hp & _ & _ & _ & _ & (Ws & _)) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ s C (proj2 ws_pointer_after_init) Path))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(attempt_table_bounds input ctxt s0 k st _ s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Init Path RM J)as(High & Order & _ & Before & After & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key (Cell key Name))as(Al & Low).
pose proof(owned_created_key s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1 & T2 & T3 & T4 & T5).
assert(Ob:deploy_getter_obs(function_body guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(paired_source_arena deploy_getter_obs start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)
M (Qz45f.declaration_base _ _ _ D) U P Ob (reached_trans _ _ _ _ _ _ Wrapper Later) ltac:(lia))
as(top & fp & sp & (_ & Fp & Sp) & (_ & _ & B1 & B2 & _)).
exact(ordinary_deploy_bundle X ws kb initialized_attempt_tail st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Init Path Work Before After U P Run Time Sp ltac:(lia) Sponge Order Name Key Ix Seed).
Qed.
End Qz3678.

Module Qz3679.
Import Qz1cd5 Qz21cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import Qz469 Qz1cd1 Qzd77 Qzd Qz257 Qz2d8e Qz190f Qz2d8d Qz45f Qz248 Qz45e Qz26 Qz9af Qzeba Qz8a6 Qz462 Qz1e Qz9f8 Qz348 Qz7ca Qz7cd Qz464 Qz1dd Qz1d0 Qz130e Qz31d9 Qz31e8 Qz307e Qz304f Qz10c6 Qz30e6 Qz18d5 Qz1e3 Qz8a5 Qzf Qz15 Qz45c Qz18b3 Qzaff.
Import Qz31ea.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz21dd Qz1cd5 Qz1f5c Qz21cc Qzd77 Qz1a9c Qz1f6e Qza0 Qz2e75 Qz30e3 Qz30e2 Qz31cb Qz1ba7 Qz1a0.
Open Scope N_scope.


Import Qz31cc Qz30e8 Qz3595 Qz3591 Qz1f0b Qz1a70 Qzf20 Qza12 Qz819 Qza01 Qzd6c Qz18d2.

Import Qz3678 Qz31cd Qz1cdf Qz21ad Qzd80 Qz30e7.

Theorem root_deploy_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower (function_body guestFn_account_deployable)s msg packet ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->caller_table_links s ->creation_journal_names s log ->
creation_deploy_operand s bs tx msg fence first owns ->creation_placement s msg ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall stop:word 64,
runtime_tables_owning t bs tx msg fence first owns ->
owns packet (w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
process_cache_exit start s bs arr tx msg fence first packet ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X /\
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet /\
(forall v q,live_cache t v q ->live_cache s v q).
Proof.
intros D start (site & ls & ret0 & At & Enter & _ & _ & _ & _ & Later) U P Run Time Sponge Links (J & _)
((key & extra & Name & Group & Query) & Cell) Placement Seed.
pose proof Seed as(_ & item & address & L & Place & Gaps & JGap & Empty & Rows & Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached Qz15.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(wrapper_after_attempt_init start _ (proj1 M) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
assert(Origin:forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Init). }
pose proof Place as(_ & (hp & _ & _ & _ & _ & (Ws & _)) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ s C (proj2 ws_pointer_after_init) Path))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(attempt_table_bounds input ctxt s0 k st _ s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Init Path RM J)as(High & Order & _ & Before & After & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key (Cell key Name))as(Al & Low).
pose proof(owned_created_key s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1 & T2 & T3 & T4 & T5).
assert(Ob:deploy_getter_obs(function_body guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(paired_source_arena deploy_getter_obs start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)
M (Qz45f.declaration_base _ _ _ D) U P Ob (reached_trans _ _ _ _ _ _ Wrapper Later) ltac:(lia))
as(top & fp & sp & (_ & Fp & Sp) & (_ & _ & B1 & B2 & _)).
intros stop Tables PacketOwned Span
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X s Seed)as(stamp & Pin).
pose proof(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp s Pin))as AtStart.
destruct(live_cache_unique s ws (fst stamp) world old AtStart Prior)as(Ew & Ei).
subst world old.
pose proof(deploy_bundle stamp X ws kb initialized_attempt_tail st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Init Path Work Before After U P Run Time Sp ltac:(lia) Sponge Order Name Key Ix Pin)
as Post.
split;[exact(proj1(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp t Post))|].
destruct Post as(_ & newer & ptr & group & (Placed & Prefix) & Loc & JGap' & _ & _ & _ & Eq & _).
subst newer.
pose proof(cache_owns t ws (fst stamp) kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj (proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique t v q ws (fst stamp) Z (proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/cache_ownership ws (fst stamp) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len),(w2n stop-w2n packet).
refine(conj _ (conj MsgGap(conj (or_introl PacketOwned)(conj _ (conj Work(conj Placed
(conj (proj1 Prefix)(conj Gap(conj _ (join_reservations t bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End Qz3679.

Module Qz367a.
Import Qz1cd5 Qz21cc.
Import Qz3206.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd80 Qzd77 Qzd Qzb Qz2d8d Qzd7d Qz45e Qz176e Qz7ca Qz81c Qz1d0 Qz30e7 Qz3208 Qz18d5 Qzf20 Qzf Qz15 Qz1847 Qz18b3.
Import Qz3209 Qz1e Qz26 Qz2ef.
Import Qz18ea Qz18e8 Qzd22 Qzd2e Qz18e7 Qz1e3 Qz30f Qz1dd Qz96 Qz12c Qz1904 Qz18bb Qz819 Qz1a0.
Import Qz3678 Qz2d8e Qz190f Qz30e6.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.

Import Qz3679 Qz30e8 Qz3595 Qz265b.
Theorem deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first (base:word 64->N->Prop) en mid val packet stop:
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
creation_deploy_operand en bs tx msg fence first owns ->
creation_journal_names en log ->creation_placement en msg ->
wrapper_packet_origin start lower (function_body guestFn_account_deployable) en msg packet ->
reached Qz15.entry_call start (function_body guestFn_account_deployable) en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
registered en ->caller_table_links en ->payment_bag en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
registered mid /\caller_table_links mid /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first /\
creation_cache mid bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start mid bs arr tx msg fence first packet /\
(forall v q,live_cache mid v q ->live_cache en v q).
Proof.
intros owns registered D start U P Nib Sponge Pl Floor Arr Included OperandSeed Journal Placement Origin Root Run Time Room Fit Init Links Bag Prior.
pose proof OperandSeed as((key & extra & Addr & Gr & Operand) & _).
set(wide:=fun b len=>owns b len \/extra b len).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Protect:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)
by(intros b len R;left;left;exact(Included _ _ R)).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
set(a:=(msg+n2w 16)%w).
assert(Offset:w2n a=w2n msg+16)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt packet);lia).
assert(Sub:forall x len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop x len ->wide x len)
by(intros x len [R|R];left;[left;now apply Included|now right]).
assert(Out:caller_table_links mid /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall q,q=a ->memory mid q=memory en q).
{ refine(payment_observed_links _ (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val
(fun q=>q=a) D U P Nib Sponge Pl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin) Root Run Time Room Sub ltac:(intros q ->;lia) _
(payment_deploy_setters _ (or_introl eq_refl) en lower bs tx msg fence first wide key (path_mapped _ _ _ _ M Root)
ltac:(apply Protect;left;left;left;auto) ltac:(apply Protect;left;right;auto) Addr Operand) (conj Gr (proj2 Init)) Links).
split.
- refine(creation_read_setters _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun q=>q=a) (or_introl eq_refl) (path_mapped _ _ _ _ M Root) Sub _ (ex_intro _ key(conj Addr Operand))).
intros q ->;exists fence,(w2n first-w2n fence);split;[apply Protect;right;auto|unfold contained_word;lia].
- intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Align & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros q ->;pose proof(Fits packet (w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
destruct Out as(Ln & (Wide & Reg) & _).
pose proof(runtime_subset mid bs tx msg fence first owns wide Wide (fun b len Own=>or_introl Own))as Tables.
split;[exact(conj Tables Reg)|]. split;[exact Ln|].
destruct Bag as(world & kb & X & Old).
destruct(root_deploy_cache input ctxt s0 k lower en mid val bs pl rows n bo arr tx log buf msg fence first world kb packet owns X
D Origin U P Run Time ltac:(lia) Links Journal OperandSeed Placement Old stop Tables
(or_intror(conj eq_refl eq_refl)) Fit Prior)as(Bundle & Result).
split;[exists world,kb,X;exact Bundle|exact Result].
Qed.
End Qz367a.

Module Qz367b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qzd Qzb Qz18c8 Qz1e Qz1ca2 Qz2ef Qz1d0 Qza0 Qz1a8b Qz18bb Qz18c0 Qz18b3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Definition payment_nonce_sites :=
(forall en z v,reached body entry (function_body guestFn_get_account) en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),z) ->caller_table_links en ->
creation_cold_rows z tx fence /\ reg z /\ caller_table_links z) /\
(forall en z v,reached body entry (function_body guestFn_modify_state_commit) en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return v),z) ->caller_table_links en ->
reg z /\caller_table_links z).
Theorem payment_nonce_return:
mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->creation_cold_rows entry tx fence ->
owns packet bytes ->w2n msg+176<=w2n packet ->caller_table_links entry ->
payment_nonce_sites ->reg last /\caller_table_links last.
Proof.
intros M Run Init Cold Owned Room Links (Read & Commit).
set(P:=fun s:state 64 F=>reg s /\caller_table_links s).
assert(SameP:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame s t E W). }
refine(returning_increment_nonce_to entry last ret (fun s=>creation_cold_rows s tx fence /\P s) P M
(conj Cold(conj Init Links)) _ _ _ _ _ _ Run).
- intros s t E (C & R);split;[change(creation_cold_rows(state_frame t)tx fence);now rewrite E|exact(SameP s t E R)].
- exact SameP.
- intros en z v At Arg (C & R & W) Ev;exact(Read en z v At Arg R C Ev W).
- intros pre _ (_ & (Gr & _) & _);destruct Gr as(h & os & fs & ws0 & Ptr & A & Max & _);exists h;auto.
- intros pre updated h top At (C & R & W) Frame Names.
split;[exact(creation_cold_heap pre updated bs tx msg fence first owns h top (proj1 R) C Frame)|].
split;[refine(registered_table_heap_frame pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top
(path_mapped _ _ _ _ M At) R Owned Room Frame _ _);apply Names;cbn;tauto|].
exact(payment_runtime_frame pre updated bs tx msg fence first owns h top (proj1 R) Frame W).
- intros en z v At Arg (C & R & W) Ev;exact(Commit en z v At Arg R C Ev W).
Qed.
End Nonce.
End Qz367b.

Module Qz367c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import Qz18b7 Qz2e9 Qzd Qzb Qz18c8 Qz1e Qz2d95 Qz34d Qz2041 Qz169d Qz81c Qz1d0 Qz367b Qz18bb Qz18c0 Qz18d2 Qzf Qz18b3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s o:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition payment_nonce_children:=forall en fin v key (extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached Qz34d.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
has_word en(strlit "addr")key ->owned_query 20 wide key ->reg en wide ->creation_cold_rows en tx fence ->
payment_nonce_sites en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide.
Theorem payment_nonce_call (s t:state 64 F):
let call:=discard_call(strlit "increment_nonce")[Var Local(strlit "target")] in
mapped s ->reached Qz34d.creation_body entry call s ->lower<=clock t ->
marked_creation_target s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->caller_table_links s ->
payment_nonce_children ->evaluate(call,s)=(None,t) ->
reg t owns /\caller_table_links t.
Proof.
intros call M At Time ((arg & LocalKey & Cell) & (key & extra & Target & Gr & Operand) & Cold) R Owned Room Links Children Ev.
rewrite Target in Cell;injection Cell as <-.
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & Enter & Execute & Shape & ->).
pose proof Enter as(args & Actual & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock s))in *;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Gr (proj2 R)))).
assert(Visit:reached Qz34d.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(payment_nonce_return en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide
M Execute Ren Cold (or_introl Owned) Room (caller_table_links_frame s en eq_refl Links)
(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold))as(Final & L).
pose proof(registered_message_frame fin (set_locals(locals s)fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G & C).
split;[exact(conj(runtime_table_restriction _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|
exact(caller_table_links_frame fin (set_locals(locals s)fin) eq_refl L)].
Qed.
End Nonce.
End Qz367c.

Module Qz367d.
Import Qz3206.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd80 Qzd77 Qzd Qz190f Qz2d98 Qzd7d Qz45e Qz26 Qz1e Qz2ef Qz7ca Qz1d0 Qza14 Qz3208 Qz3209 Qz367c Qz34ca Qz190a Qz18d5 Qz1905 Qz1e3 Qz15 Qz1847.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guestAst.
Theorem payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first en packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->protected b len) ->
creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->
wrapper_packet_origin start lower (function_body guestFn_process_create_message) en msg packet ->
reached Qz15.entry_call start (function_body guestFn_process_create_message) en ->w2n msg+176<=w2n packet ->
payment_nonce_children en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold.
assert(Sub:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len)
by(intros b len B;left;exact(Protect b len B)).
split.
2:{ intros u z value Visit Arg R C Ev Links.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(creation_journal_reached (function_body guestFn_process_create_message) en _ u log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Path Names)as(J & Cap).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(proj1 R)as(h & os & fs & warmRows & Ptr & _).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(account_row_at_heap u bs tx msg fence first wide fence h (proj1 R) Ptr (proj2 C)))]. }
exact(proj2(payment_nonce_commit u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key value
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Path))(Arg key Key) Query Sub Room
Lo ltac:(lia) ltac:(lia) ltac:(lia) J Cap R Ready Ev Links)). }
intros getter z value GAt Arg R ColdG Ev Links.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(reached_return_time _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
assert(FromPacket:wrapper_packet_origin start lower (function_body guestFn_get_account) getter msg packet).
{ destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))). }
destruct(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun _=>False) getter z value key D U P Nib Sponge Bl Arr Floor FromPacket To Ev ltac:(lia) Room
(fun _ E=>False_rect _ E) Sub (fun _ E=>False_rect _ E) (Arg key Key) Query R ColdG)as(After & Final & _).
split;[exact After|split;[exact Final|]].
exact(proj2(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide getter z value
D U P Nib Sponge Bl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D FromPacket) To Ev ltac:(lia) Room Sub (ex_intro _ key(conj (Arg key Key) Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) getter lower bs tx msg fence first wide key (path_mapped _ _ _ _ M To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) (Arg key Key) Query) R Links)).
Qed.
End Qz367d.

Module Qz367e.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3075 Qz2e9 Qz22cc Qz2431 Qzd77 Qz12c Qzd Qzb Qz2f12 Qz190f Qz2d8d Qz2d90 Qz18d8 Qz186a Qz45e Qz26 Qzd6c Qz1d1 Qz1e Qz34d Qz350 Qz348 Qz2ef Qz7ca Qz2041 Qz169d Qz1d0 Qz31da Qz31e9 Qz31cf Qz307e Qz304f Qz10c6 Qz30e6 Qz31ca Qz2dc7 Qz18d5 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz18b3.
Import Qz31ea.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import Qz31ce Qz31cd.
Import Qzd80 Qz18d2 Qz34d7 Qz2da6 Qz2d8d Qz819 Qzd77.
Import Qz367c Qz367d Qz1847 Qz45e Qz190f.
Import Qz18bb Qzf20 Qz176e Qzd7d Qz1a0 Qz18c0 Qza0 Qz18b7.
Theorem creation_prefix_registered input ctxt s0 k lower (entry s call:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->owns b size) ->
creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower creation_body entry msg packet ->
reached Qz15.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->state_frame call=state_frame s ->
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
reg entry ->reg call /\caller_table_links call.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Protect Bounds Origin Root Room Msg
((Storage & Key) & Names & _) Links Path Cut Frame reg Init.
pose proof(path_mapped _ _ _ _ Map Root)as M.
destruct(cleared_creation_prefix entry s msg tx fence M Msg (proj1 Storage) Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz186a.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qz186a.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz18d8.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
assert(Packet:owns packet (w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:reg z).
{ pose proof(proj1 Init)as(h & a & b & c & Ptr & Al & Max & _).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(registered_table_heap_frame entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Packet Room _ _ _).
- constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(mark_creation_target_keeps_query entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Protect Mz Rz Key Data Dom Byte Named Execute)as(Cold & NamedKey & KeptKey & Rt & Keep).
pose proof(payment_mark_call entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Protect Mz Rz Key Data Dom Byte Named Execute (caller_table_links_data entry z Data Dom Byte Links))as Lt.
destruct(payment_nonce_call entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns marked s
(path_mapped _ _ _ _ M AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _)) Cut
(conj NamedKey(conj KeptKey(Cold Storage))) Rt Packet Room Lt
(payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first entry packet stop owns
D U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room) Inc)as(Rs & Ls).
exact(conj(registered_message_frame s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Rs)
(caller_table_links_frame s call Frame Ls)).
Qed.
End Qz367e.

Module Qz367f.
Import Qz1cd5 Qz21cc.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3075 Qz2e9 Qz22cc Qz2431 Qzd77 Qz12c Qzd Qzb Qz2f12 Qz190f Qz2d8d Qz2d90 Qz18d8 Qz186a Qz45e Qz26 Qzd6c Qz1d1 Qz1e Qz34d Qz350 Qz348 Qz2ef Qz7ca Qz2041 Qz169d Qz1d0 Qz31da Qz31e9 Qz31cf Qz307e Qz304f Qz10c6 Qz30e6 Qz31ca Qz2dc7 Qz18d5 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz18b3.
Import Qz31ea.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import Qz31ce Qz31cd.
Theorem pinned_creation_prefix stamp input ctxt initial k lower (entry s:S) msg packet bs pl rows n bo arr tx log buf fence first owns world kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+59<=w2n tx ->w2n sponge_frontier<=w2n bs ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->
pinned_bundle stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->
pinned_bundle stamp s bs pl rows n bo arr tx log buf msg fence first world kb X.
Proof.
intros D start U P (site & l & v & Seen & Bound & _ & _ & _ & _ & Later) Msg
(((Storage & _) & Key) & Names & _ & _ & Place & _) Links BL LX Gap Sponge Path Cut Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached Qz15.entry_call start message_wrapper(set_locals l(dec_clock site))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(wrapper_after_attempt_init start _ (proj1 Map) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Map Wrapper) Later)as M.
destruct(cleared_creation_prefix entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz186a.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qz186a.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz18d8.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(creation_key_data entry z bs tx msg fence first owns Data Dom Byte Key)as(key & extra & Field & Gr & Operand).
assert(Target:gas_cell entry msg 32=Word key)by(unfold gas_cell in *;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al & Low).
pose proof(owned_created_key z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:pinned_bundle stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(pinned_operand stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_ & item & address & L & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & RM & _) & _) & _).
pose proof(caller_table_links_data entry z Data Dom Byte Links)as W.
pose proof(receipt_lookup_indexes z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
destruct(W bs tx B T)as(Order & Fields & _).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(plain_call_none z marked _ _ Execute)as(pc & ls & sh & rv & fin & (args & Actual & Lookup & Tick) & Body & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock z))in *.
destruct(prelude_frame_tables z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te & Ke).
pose proof(creation_mark_bundle stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body
(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(resident_mark_created en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf & Keep & _).
pose proof(created_key_keep en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in *.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(plain_call_none m s _ _ Inc)as(b & ll & rt & value & last & Enter & Call & _ & ->).
pose proof Enter as(vs & Act & Look & _).
assert(Decl:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl Look)as(w & -> & Arg & ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as <-.
set(u:=set_locals ll(dec_clock m))in *.
assert(V:reached creation_body entry (function_body guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(prelude_frame_tables fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu & Ku).
pose proof(proj1(creation_journal_reached creation_body entry _ u log (proj1 M) ltac:(split;reflexivity) V Names))as J.
apply(pinned_frame stamp last (set_locals(locals m)last) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl).
exact(attempt_nonce_bundle stamp X world kb input ctxt initial k st u last key lower bs pl rows n bo arr tx log buf msg fence first value
D Init (reached_trans _ _ _ _ _ _ Route V) U P Mm Tu Arg (or_intror Ku) J Sponge Call Cut
(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
Import Qza0 Qz21cc Qz31cc Qz30e8 Qz3595 Qz3591 Qz1f0b Qz1a70 Qzf20 Qza12 Qz819 Qza01 Qzd6c Qz18d2.

Import Qz3678 Qz31cd Qz1cdf Qz21ad Qzd80 Qz30e7.


(* At the actual process_message binding the prefix has kept the same
   cache instance, even though its account rows may have changed. *)
Theorem creation_prefix_caches input ctxt initial k lower (entry s call:S) msg packet bs pl rows n bo arr tx log buf fence first owns (stop:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+59<=w2n tx ->w2n sponge_frontier<=w2n bs ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->
state_frame call=state_frame s ->
payment_bag entry bs pl rows n bo arr tx log buf msg fence first ->
runtime_tables_owning call bs tx msg fence first owns ->
owns packet (w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
process_cache_exit start entry bs arr tx msg fence first packet ->
payment_bag call bs pl rows n bo arr tx log buf msg fence first /\
creation_cache call bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start call bs arr tx msg fence first packet /\
(forall v q,live_cache call v q ->live_cache entry v q).
Proof.
intros D start U P Origin Name Seed Links BL LX Limit Sponge Path Time E
(ws & kb & X & Old) Tables PacketOwned Span
(world & old & kept & bytes & Guard & MsgGap & Owned & Size & OldWork & _ & Prior & Gap & Apart & _).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X entry Old)as(stamp & Pin).
pose proof(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp entry Pin))as AtStart.
destruct(live_cache_unique entry ws (fst stamp) world old AtStart Prior)as(Ew & Ei).
subst world old.
pose proof(pinned_creation_prefix stamp input ctxt initial k lower entry s msg packet bs pl rows n bo arr tx log buf fence first owns ws kb X
D U P Origin Name Seed Links BL LX Limit Sponge Path Time Pin)as Moved.
pose proof(pinned_frame stamp s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Moved)as Post.
split;[exists ws,kb,X;exact(proj1(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp call Post))|].
destruct Post as(_ & newer & ptr & group & (Placed & Prefix) & Loc & JGap' & _ & _ & _ & Eq & _).
subst newer.
pose proof(cache_owns call ws (fst stamp) kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj (proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique call v q ws (fst stamp) Z (proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/cache_ownership ws (fst stamp) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len),(w2n stop-w2n packet).
refine(conj _ (conj MsgGap(conj (or_introl PacketOwned)(conj _ (conj OldWork(conj Placed
(conj (proj1 Prefix)(conj Gap(conj _ (join_reservations call bs tx msg fence first _ _ Tables Current)))))))))).
+ right;left;right;auto.
+ lia.
+ intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End Qz367f.
